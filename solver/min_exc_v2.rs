
use std::collections::HashMap;
use std::time::Instant;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
struct BB([u64; 4]);

impl BB {
    const ZERO: BB = BB([0; 4]);
    #[inline] fn set(&mut self, i: usize) { self.0[i >> 6] |= 1u64 << (i & 63); }
    #[inline] fn clear(&mut self, i: usize) { self.0[i >> 6] &= !(1u64 << (i & 63)); }
    #[inline] fn has(&self, i: usize) -> bool { (self.0[i >> 6] & (1u64 << (i & 63))) != 0 }
    #[inline] fn or(&self, o: BB) -> BB { BB([self.0[0]|o.0[0], self.0[1]|o.0[1], self.0[2]|o.0[2], self.0[3]|o.0[3]]) }
    #[inline] fn andnot(&self, o: BB) -> BB { BB([self.0[0]&!o.0[0], self.0[1]&!o.0[1], self.0[2]&!o.0[2], self.0[3]&!o.0[3]]) }
    #[inline] fn count(&self) -> u32 { self.0[0].count_ones() + self.0[1].count_ones() + self.0[2].count_ones() + self.0[3].count_ones() }
    #[inline] fn first_bit(&self) -> Option<usize> {
        for w in 0..4 { if self.0[w] != 0 { return Some((w << 6) + self.0[w].trailing_zeros() as usize); } }
        None
    }
    fn iter_bits(&self, out: &mut Vec<usize>) {
        out.clear();
        for w in 0..4 {
            let mut x = self.0[w];
            while x != 0 {
                let b = x.trailing_zeros() as usize;
                out.push((w << 6) + b);
                x &= x - 1;
            }
        }
    }
}

struct Window { cells: [u8; 5], mask: BB }
struct Tables {
    windows: Vec<Window>,
    cell_windows: Vec<Vec<u16>>,
    near2: Vec<BB>,
    zob_b: [u64; 225],
    zob_w: [u64; 225],
}

impl Tables {
    fn new() -> Self {
        let mut windows = Vec::new();
        let mut cell_windows = vec![Vec::new(); 225];
        let dirs: [(isize, isize, usize); 4] = [(0, 1, 1), (1, -1, 14), (1, 0, 15), (1, 1, 16)];
        for &(dr, dc, step) in &dirs {
            for r in 0..15isize {
                for c in 0..15isize {
                    let r4 = r + 4 * dr; let c4 = c + 4 * dc;
                    if r4 >= 0 && r4 < 15 && c4 >= 0 && c4 < 15 {
                        let p = (r * 15 + c) as usize;
                        let mut cells = [0u8; 5];
                        let mut mask = BB::ZERO;
                        for k in 0..5 { let idx = p + k * step; cells[k] = idx as u8; mask.set(idx); }
                        let wid = windows.len() as u16;
                        windows.push(Window { cells, mask });
                        for &idx in &cells { cell_windows[idx as usize].push(wid); }
                    }
                }
            }
        }
        let mut near2 = vec![BB::ZERO; 225];
        for r in 0..15isize {
            for c in 0..15isize {
                let mut m = BB::ZERO;
                for dr in -2..=2 { for dc in -2..=2 {
                    let nr = r + dr; let nc = c + dc;
                    if nr >= 0 && nr < 15 && nc >= 0 && nc < 15 { m.set((nr * 15 + nc) as usize); }
                }}
                near2[(r * 15 + c) as usize] = m;
            }
        }
        let mut seed = 0x123456789abcdef0u64;
        let mut next_u64 = || {
            seed = seed.wrapping_add(0x9e3779b97f4a7c15);
            let mut z = seed;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
            z ^ (z >> 31)
        };
        let mut zob_b = [0u64; 225]; let mut zob_w = [0u64; 225];
        for i in 0..225 { zob_b[i] = next_u64(); zob_w[i] = next_u64(); }
        Tables { windows, cell_windows, near2, zob_b, zob_w }
    }
}

#[derive(Clone)]
struct Board {
    b: BB, w: BB, hash: u64,
    bc: [u8; 572], wc: [u8; 572],
    b4_wins: [u64; 9], b3_wins: [u64; 9], b2_wins: [u64; 9],
    w4_wins: [u64; 9], w3_wins: [u64; 9], w2_wins: [u64; 9], w1_wins: [u64; 9],
}

impl Board {
    fn new() -> Self {
        Board {
            b: BB::ZERO, w: BB::ZERO, hash: 0,
            bc: [0; 572], wc: [0; 572],
            b4_wins: [0; 9], b3_wins: [0; 9], b2_wins: [0; 9],
            w4_wins: [0; 9], w3_wins: [0; 9], w2_wins: [0; 9], w1_wins: [0; 9],
        }
    }
    #[inline] fn update_win(&mut self, wi: usize) {
        let word = wi >> 6; let bit = 1u64 << (wi & 63);
        let bc = self.bc[wi]; let wc = self.wc[wi];
        if wc == 0 && bc == 4 { self.b4_wins[word] |= bit; } else { self.b4_wins[word] &= !bit; }
        if wc == 0 && bc == 3 { self.b3_wins[word] |= bit; } else { self.b3_wins[word] &= !bit; }
        if wc == 0 && bc == 2 { self.b2_wins[word] |= bit; } else { self.b2_wins[word] &= !bit; }
        if bc == 0 && wc == 4 { self.w4_wins[word] |= bit; } else { self.w4_wins[word] &= !bit; }
        if bc == 0 && wc == 3 { self.w3_wins[word] |= bit; } else { self.w3_wins[word] &= !bit; }
        if bc == 0 && wc == 2 { self.w2_wins[word] |= bit; } else { self.w2_wins[word] &= !bit; }
        if bc == 0 && wc == 1 { self.w1_wins[word] |= bit; } else { self.w1_wins[word] &= !bit; }
    }
    #[inline] fn put_b(&mut self, t: &Tables, x: usize) {
        self.b.set(x); self.hash ^= t.zob_b[x];
        for &w in &t.cell_windows[x] { let wi = w as usize; self.bc[wi] += 1; self.update_win(wi); }
    }
    #[inline] fn pop_b(&mut self, t: &Tables, x: usize) {
        self.b.clear(x); self.hash ^= t.zob_b[x];
        for &w in &t.cell_windows[x] { let wi = w as usize; self.bc[wi] -= 1; self.update_win(wi); }
    }
    #[inline] fn put_w(&mut self, t: &Tables, x: usize) {
        self.w.set(x); self.hash ^= t.zob_w[x];
        for &w in &t.cell_windows[x] { let wi = w as usize; self.wc[wi] += 1; self.update_win(wi); }
    }
    #[inline] fn pop_w(&mut self, t: &Tables, x: usize) {
        self.w.clear(x); self.hash ^= t.zob_w[x];
        for &w in &t.cell_windows[x] { let wi = w as usize; self.wc[wi] -= 1; self.update_win(wi); }
    }
    #[inline] fn mask_of_wins(&self, t: &Tables, wins: &[u64; 9]) -> BB {
        let mut out = BB::ZERO; let occ = self.b.or(self.w);
        for word in 0..9 {
            let mut m = wins[word];
            while m != 0 {
                let b = m.trailing_zeros() as usize;
                out = out.or(t.windows[(word << 6) + b].mask);
                m &= m - 1;
            }
        }
        out.andnot(occ)
    }
    #[inline] fn b4_cells(&self, t: &Tables) -> BB { self.mask_of_wins(t, &self.b4_wins) }
    #[inline] fn w4_cells(&self, t: &Tables) -> BB { self.mask_of_wins(t, &self.w4_wins) }
    #[inline] fn b3_cells(&self, t: &Tables) -> BB { self.mask_of_wins(t, &self.b3_wins) }

    fn w_rel_cells(&self, t: &Tables, min_w: u32) -> BB {
        if min_w >= 5 { return BB::ZERO; }
        let mut combined = [0u64; 9];
        for i in 0..9 {
            let mut m = self.w4_wins[i];
            if min_w <= 3 { m |= self.w3_wins[i]; }
            if min_w <= 2 { m |= self.w2_wins[i]; }
            if min_w <= 1 { m |= self.w1_wins[i]; }
            combined[i] = m;
        }
        self.mask_of_wins(t, &combined)
    }

    fn candidate_moves(&self, t: &Tables) -> Vec<usize> {
        let occ = self.b.or(self.w);
        let mut region = BB::ZERO;
        let mut tmp = Vec::with_capacity(64);
        occ.iter_bits(&mut tmp);
        for &p in &tmp { region = region.or(t.near2[p]); }
        region = region.andnot(occ);
        let mut scores = [0i32; 225];
        let add_score = |scores: &mut [i32; 225], wins: &[u64; 9], val: i32| {
            for word in 0..9 {
                let mut m = wins[word];
                while m != 0 {
                    let b = m.trailing_zeros() as usize;
                    for &c in &t.windows[(word << 6) + b].cells {
                        if region.has(c as usize) { scores[c as usize] += val; }
                    }
                    m &= m - 1;
                }
            }
        };
        add_score(&mut scores, &self.b3_wins, 10000);
        add_score(&mut scores, &self.b2_wins, 200);
        add_score(&mut scores, &self.w3_wins, 500);
        add_score(&mut scores, &self.w2_wins, 30);
        for wi in 0..572 {
            if self.wc[wi] == 0 && self.bc[wi] == 1 {
                for &c in &t.windows[wi].cells {
                    if region.has(c as usize) { scores[c as usize] += 15; }
                }
            }
        }
        region.iter_bits(&mut tmp);
        let mut moves: Vec<(usize, i32)> = tmp.into_iter().map(|c| (c, scores[c])).collect();
        moves.sort_by(|a, b| b.1.cmp(&a.1));
        moves.into_iter().map(|(c, _)| c).collect()
    }
}

struct WinTree { black_move: usize, used_blacks: BB, depth: u8 }
const TT_SIZE: usize = 1 << 21;
const TT_MASK: usize = TT_SIZE - 1;
#[derive(Clone, Copy, Default)]
struct TTEntry { key: u64, k: u8, fail: bool }

struct Solver<'a> {
    t: &'a Tables,
    tt_win: Vec<TTEntry>,
    tt_exc: HashMap<(u64, u8), u32>,
    nodes: u64,
    node_limit: u64,
    aborted: bool,
    extra_k: u8,
}

impl<'a> Solver<'a> {
    fn new(t: &'a Tables, node_limit: u64, extra_k: u8) -> Self {
        Solver { t, tt_win: vec![TTEntry::default(); TT_SIZE], tt_exc: HashMap::new(), nodes: 0, node_limit, aborted: false, extra_k }
    }

    fn vcf(&mut self, bd: &mut Board, k: u8) -> Option<WinTree> {
        if self.aborted || k == 0 { return None; }
        self.nodes += 1;
        if self.nodes > self.node_limit { self.aborted = true; return None; }
        let b4 = bd.b4_cells(self.t);
        if let Some(x) = b4.first_bit() {
            let mut ub = BB::ZERO; ub.set(x);
            return Some(WinTree { black_move: x, used_blacks: ub, depth: 1 });
        }
        if k == 1 { return None; }
        let w4 = bd.w4_cells(self.t);
        let w4_cnt = w4.count();
        if w4_cnt >= 2 { return None; }
        let cands: Vec<usize> = if w4_cnt == 1 {
            vec![w4.first_bit().unwrap()]
        } else {
            let mut v = Vec::new(); bd.b3_cells(self.t).iter_bits(&mut v); v
        };
        for x in cands {
            bd.put_b(self.t, x);
            let nb4 = bd.b4_cells(self.t);
            let nb4_cnt = nb4.count();
            if nb4_cnt >= 2 {
                let mut v = Vec::new(); nb4.iter_bits(&mut v);
                let mut ub = BB::ZERO; ub.set(x); ub.set(v[0]); ub.set(v[1]);
                bd.pop_b(self.t, x);
                return Some(WinTree { black_move: x, used_blacks: ub, depth: 2 });
            }
            if nb4_cnt == 1 && k >= 3 {
                let y = nb4.first_bit().unwrap();
                bd.put_w(self.t, y);
                let res = self.vcf(bd, k - 1);
                bd.pop_w(self.t, y);
                bd.pop_b(self.t, x);
                if let Some(sub) = res {
                    let mut ub = sub.used_blacks; ub.set(x); ub.set(y);
                    return Some(WinTree { black_move: x, used_blacks: ub, depth: sub.depth + 1 });
                }
            } else { bd.pop_b(self.t, x); }
        }
        None
    }

    fn win_in_id(&mut self, bd: &mut Board, max_k: u8) -> Option<WinTree> {
        if max_k >= 2 { if let Some(tr) = self.win_in(bd, 2) { return Some(tr); } if self.aborted { return None; } }
        if let Some(tr) = self.vcf(bd, max_k) { return Some(tr); }
        if self.aborted { return None; }
        for d in 3..max_k {
            if let Some(tr) = self.win_in(bd, d) { return Some(tr); }
            if self.aborted { return None; }
        }
        self.win_in(bd, max_k)
    }

    fn win_in(&mut self, bd: &mut Board, k: u8) -> Option<WinTree> {
        if self.aborted || k == 0 { return None; }
        self.nodes += 1;
        if self.nodes > self.node_limit { self.aborted = true; return None; }
        let b4 = bd.b4_cells(self.t);
        if let Some(x) = b4.first_bit() {
            let mut ub = BB::ZERO; ub.set(x);
            return Some(WinTree { black_move: x, used_blacks: ub, depth: 1 });
        }
        if k == 1 { return None; }
        let w4 = bd.w4_cells(self.t);
        let w4_cnt = w4.count();
        if w4_cnt >= 2 { return None; }
        let slot = (bd.hash as usize ^ (k as usize * 0x9e3779b9)) & TT_MASK;
        let ent = self.tt_win[slot];
        if ent.fail && ent.key == bd.hash && ent.k >= k { return None; }
        let cands: Vec<usize> = if w4_cnt == 1 {
            vec![w4.first_bit().unwrap()]
        } else if k == 2 {
            let mut v = Vec::new(); bd.b3_cells(self.t).iter_bits(&mut v); v
        } else {
            bd.candidate_moves(self.t)
        };
        for x in cands {
            if self.aborted { return None; }
            bd.put_b(self.t, x);
            let nb4 = bd.b4_cells(self.t);
            let nb4_cnt = nb4.count();
            if nb4_cnt >= 2 {
                let mut v = Vec::new(); nb4.iter_bits(&mut v);
                let mut ub = BB::ZERO; ub.set(x); ub.set(v[0]); ub.set(v[1]);
                bd.pop_b(self.t, x);
                return Some(WinTree { black_move: x, used_blacks: ub, depth: 2 });
            }
            if k == 2 { bd.pop_b(self.t, x); continue; }
            if nb4_cnt == 1 {
                let y = nb4.first_bit().unwrap();
                bd.put_w(self.t, y);
                let res = self.win_in_id(bd, k - 1);
                bd.pop_w(self.t, y);
                bd.pop_b(self.t, x);
                if let Some(sub) = res {
                    let mut ub = sub.used_blacks; ub.set(x); ub.set(y);
                    return Some(WinTree { black_move: x, used_blacks: ub, depth: sub.depth + 1 });
                }
            } else {
                let pass_tree = match self.win_in_id(bd, k - 1) {
                    Some(tr) => tr,
                    None => { bd.pop_b(self.t, x); continue; }
                };
                let min_w = if pass_tree.depth <= 4 { 5 - pass_tree.depth as u32 } else { 1 };
                let w_rel = bd.w_rel_cells(self.t, min_w);
                let occ1 = bd.b.or(bd.w);
                let rel = pass_tree.used_blacks.or(w_rel).andnot(occ1);
                let mut replies = Vec::new(); rel.iter_bits(&mut replies);
                let w3 = bd.mask_of_wins(self.t, &bd.w3_wins);
                replies.sort_by_key(|&y| {
                    if y == pass_tree.black_move { 0 }
                    else if w3.has(y) { 1 }
                    else if pass_tree.used_blacks.has(y) { 2 }
                    else { 3 }
                });
                let mut all_ok = true;
                let mut ub = pass_tree.used_blacks; ub.set(x);
                let mut max_d = pass_tree.depth;
                for y in replies {
                    bd.put_w(self.t, y);
                    match self.win_in_id(bd, k - 1) {
                        Some(sub) => { ub = ub.or(sub.used_blacks); if sub.depth > max_d { max_d = sub.depth; } }
                        None => { all_ok = false; bd.pop_w(self.t, y); break; }
                    }
                    bd.pop_w(self.t, y);
                }
                bd.pop_b(self.t, x);
                if all_ok { return Some(WinTree { black_move: x, used_blacks: ub, depth: max_d + 1 }); }
            }
        }
        if !self.aborted { self.tt_win[slot] = TTEntry { key: bd.hash, k, fail: true }; }
        None
    }

    fn min_exc(&mut self, bd: &mut Board, n: u8, mut limit: u32) -> Option<(u32, usize)> {
        if self.aborted || limit == 0 || n == 0 { return None; }
        if let Some(&lb) = self.tt_exc.get(&(bd.hash, n)) {
            if lb >= limit { return None; }
        }
        if limit == 1 {
            if let Some(tr) = self.win_in_id(bd, n) { return Some((0, tr.black_move)); }
        } else {
            if let Some(tr) = self.vcf(bd, n) { return Some((0, tr.black_move)); }
            if self.aborted { return None; }
            if let Some(tr) = self.win_in_id(bd, n.min(4)) { return Some((0, tr.black_move)); }
        }
        if self.aborted || limit <= 1 {
            if !self.aborted { self.tt_exc.insert((bd.hash, n), 1); }
            return None;
        }
        if n == 1 {
            if let Some(tr) = self.win_in_id(bd, 1 + self.extra_k) { return Some((1, tr.black_move)); }
            if !self.aborted { self.tt_exc.insert((bd.hash, n), 999999); }
            return None;
        }
        let w4 = bd.w4_cells(self.t);
        let w4_cnt = w4.count();
        if w4_cnt >= 2 { return None; }
        let cands: Vec<usize> = if w4_cnt == 1 {
            vec![w4.first_bit().unwrap()]
        } else {
            bd.candidate_moves(self.t)
        };
        let orig_limit = limit;
        let mut best: Option<(u32, usize)> = None;
        for x in cands {
            if self.aborted { break; }
            bd.put_b(self.t, x);
            let nb4 = bd.b4_cells(self.t);
            let nb4_cnt = nb4.count();
            if nb4_cnt >= 2 { bd.pop_b(self.t, x); return Some((0, x)); }
            if nb4_cnt == 1 {
                let y = nb4.first_bit().unwrap();
                bd.put_w(self.t, y);
                let res = self.min_exc(bd, n - 1, limit);
                bd.pop_w(self.t, y);
                bd.pop_b(self.t, x);
                if let Some((c, _)) = res {
                    if c < limit { limit = c; best = Some((c, x)); if limit == 0 { return best; } }
                }
            } else {
                let empty_cnt_pre = 225u32 - bd.b.or(bd.w).count();
                let (pass_tree, pass_cost) = if let Some(tr) = self.win_in_id(bd, n - 1) {
                    (tr, 0u32)
                } else if self.extra_k > 0 && limit > empty_cnt_pre {
                    // By monotonicity, if no Wins(n-1) pass win exists, EVERY legal White reply
                    // costs >= 1 exception, so total >= empty_cnt_pre. Only search n-1+extra_k
                    // pass trees when limit > empty_cnt_pre.
                    match self.win_in_id(bd, n - 1 + self.extra_k) {
                        Some(tr) => (tr, 1u32),
                        None => { bd.pop_b(self.t, x); continue; }
                    }
                } else {
                    bd.pop_b(self.t, x); continue;
                };
                let min_w = if pass_tree.depth <= 4 { 5 - pass_tree.depth as u32 } else { 1 };
                let w_rel = bd.w_rel_cells(self.t, min_w);
                let occ1 = bd.b.or(bd.w);
                let mut rel = pass_tree.used_blacks.or(w_rel).andnot(occ1);
                if n <= 4 {
                    // Enumerate ALL near2 White replies at shallow nodes so the choice of pass tree
                    // cannot hide a cheaper reply-by-reply strategy.
                    let mut n2 = BB::ZERO;
                    let mut occ_bits = Vec::with_capacity(32);
                    occ1.iter_bits(&mut occ_bits);
                    for &p in &occ_bits { n2 = n2.or(self.t.near2[p]); }
                    rel = rel.or(n2).andnot(occ1);
                }
                let empty_cnt = 225u32 - occ1.count();
                let non_rel_cnt = empty_cnt - rel.count();
                let base_cost = non_rel_cnt.saturating_mul(pass_cost);
                if base_cost >= limit {
                    bd.pop_b(self.t, x);
                    continue;
                }
                let mut replies = Vec::new(); rel.iter_bits(&mut replies);
                let w3 = bd.mask_of_wins(self.t, &bd.w3_wins);
                replies.sort_by_key(|&y| {
                    if y == pass_tree.black_move { 0 }
                    else if w3.has(y) { 1 }
                    else if pass_tree.used_blacks.has(y) { 2 }
                    else { 3 }
                });
                let mut total = base_cost;
                let mut ok = true;
                for y in replies {
                    bd.put_w(self.t, y);
                    match self.min_exc(bd, n - 1, limit - total) {
                        Some((c, _)) => {
                            total += c;
                            if total >= limit { ok = false; bd.pop_w(self.t, y); break; }
                        }
                        None => { ok = false; bd.pop_w(self.t, y); break; }
                    }
                    bd.pop_w(self.t, y);
                }
                bd.pop_b(self.t, x);
                if ok && total < limit {
                    limit = total; best = Some((total, x));
                    if limit == 0 { return best; }
                }
            }
        }
        if !self.aborted && best.is_none() && self.tt_exc.len() < 1_000_000 {
            self.tt_exc.insert((bd.hash, n), orig_limit);
        }
        best
    }

}

fn sq(idx: usize) -> String {
    format!("{}{}({})", (b'A' + (idx % 15) as u8) as char, (idx / 15) + 1, idx)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 7 {
        eprintln!("Usage: min_exc_v2 <label> <extra_k> <limit> <node_limit> <b_csv> <w_csv>");
        return;
    }
    let label = &args[1];
    let extra_k: u8 = args[2].parse().unwrap();
    let limit: u32 = args[3].parse().unwrap();
    let node_limit: u64 = args[4].parse().unwrap();
    let b_stones: Vec<usize> = args[5].split(',').filter(|s| !s.is_empty()).map(|s| s.parse().unwrap()).collect();
    let w_stones: Vec<usize> = args[6].split(',').filter(|s| !s.is_empty()).map(|s| s.parse().unwrap()).collect();
    let tables = Tables::new();
    let mut bd = Board::new();
    for &x in &b_stones { bd.put_b(&tables, x); }
    for &y in &w_stones { bd.put_w(&tables, y); }
    let n = (16 - b_stones.len()) as u8;
    let t0 = Instant::now();
    let mut s = Solver::new(&tables, node_limit, extra_k);
    let r = s.min_exc(&mut bd, n, limit);
    println!("[v2] {:<24} n={} ek={} lim={} => {:?} (nodes={}, ab={}, {:.2}s)",
        label, n, extra_k, limit, r.map(|(c, m)| (c, sq(m))), s.nodes, s.aborted, t0.elapsed().as_secs_f64());
}
