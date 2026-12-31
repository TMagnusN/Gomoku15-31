
use std::collections::HashMap;
use std::sync::Arc;
use std::thread;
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
}

impl<'a> Solver<'a> {
    fn new(t: &'a Tables, node_limit: u64) -> Self {
        Solver { t, tt_win: vec![TTEntry::default(); TT_SIZE], tt_exc: HashMap::new(), nodes: 0, node_limit, aborted: false }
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
            if d > 4 { break; }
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
            if let Some(tr) = self.win_in(bd, 2) { return Some((1, tr.black_move)); }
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
                let pass_tree = match self.win_in_id(bd, n - 1) {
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
                let mut total = 0u32;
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

fn coord(idx: usize) -> String {
    let r = idx / 15; let c = idx % 15;
    format!("{}{}({})", (b'A' + (14 - c) as u8) as char, 15 - r, idx)
}

fn probe_position(tables: &Arc<Tables>, base_bd: &Board, n: u8, limit: u32, label: &str) {
    let cands = base_bd.candidate_moves(tables);
    println!("=== Probing {} (n={}, {} cands) for 4-threats or fast null-move wins (d<=4) ===", label, n, cands.len());
    let mut promising = Vec::new();
    for &x in &cands {
        let mut bd = base_bd.clone();
        bd.put_b(tables, x);
        let nb4 = bd.b4_cells(tables);
        let nb4_cnt = nb4.count();
        if nb4_cnt >= 2 {
            println!("  !!! IMMEDIATE DOUBLE-4: B {}", coord(x));
            promising.push((x, 0u8));
            continue;
        }
        if nb4_cnt == 1 {
            let y = nb4.first_bit().unwrap();
            println!("  [4-threat] B {:<10} -> forced W {}", coord(x), coord(y));
            promising.push((x, 1u8));
            continue;
        }
        let mut s = Solver::new(tables, 500_000);
        if let Some(tr) = s.vcf(&mut bd, n - 1) {
            println!("  [null-VCF d={}] B {:<10} (first B {})", tr.depth, coord(x), coord(tr.black_move));
            promising.push((x, tr.depth));
        } else if let Some(tr) = s.win_in(&mut bd, 3) {
            println!("  [null-win3 d={}] B {:<10} (first B {})", tr.depth, coord(x), coord(tr.black_move));
            promising.push((x, tr.depth));
        } else if let Some(tr) = s.win_in(&mut bd, 4) {
            println!("  [null-win4 d={}] B {:<10} (first B {})", tr.depth, coord(x), coord(tr.black_move));
            promising.push((x, tr.depth));
        }
    }
    println!("Found {} promising moves at {}. Running full min_exc (limit={}, 60M nodes/cand) in parallel...", promising.len(), label, limit);

    let t0 = Instant::now();
    for chunk in promising.chunks(8) {
        let mut handles = Vec::new();
        for &(x, _tag) in chunk {
            let t = Arc::clone(tables);
            let mut bd = base_bd.clone();
            handles.push(thread::spawn(move || {
                let mut solver = Solver::new(&t, 60_000_000);
                let ts = Instant::now();
                bd.put_b(&t, x);
                let nb4 = bd.b4_cells(&t);
                let nb4_cnt = nb4.count();
                let res = if nb4_cnt >= 2 {
                    Some(0u32)
                } else if nb4_cnt == 1 {
                    let y = nb4.first_bit().unwrap();
                    bd.put_w(&t, y);
                    solver.min_exc(&mut bd, n - 1, limit).map(|(c, _)| c)
                } else {
                    let pass_tree = solver.win_in_id(&mut bd, 4);
                    match pass_tree {
                        None => None,
                        Some(pt) => {
                            let min_w = if pt.depth <= 4 { 5 - pt.depth as u32 } else { 1 };
                            let w_rel = bd.w_rel_cells(&t, min_w);
                            let occ1 = bd.b.or(bd.w);
                            let rel = pt.used_blacks.or(w_rel).andnot(occ1);
                            let mut replies = Vec::new(); rel.iter_bits(&mut replies);
                            let w3 = bd.mask_of_wins(&t, &bd.w3_wins);
                            replies.sort_by_key(|&y| {
                                if y == pt.black_move { 0 }
                                else if w3.has(y) { 1 }
                                else if pt.used_blacks.has(y) { 2 }
                                else { 3 }
                            });
                            let mut total = 0u32;
                            let mut ok = true;
                            for y in replies {
                                bd.put_w(&t, y);
                                match solver.min_exc(&mut bd, n - 1, limit - total) {
                                    Some((c, _)) => {
                                        total += c;
                                        if total >= limit { ok = false; bd.pop_w(&t, y); break; }
                                    }
                                    None => { ok = false; bd.pop_w(&t, y); break; }
                                }
                                bd.pop_w(&t, y);
                            }
                            if ok && total < limit { Some(total) } else { None }
                        }
                    }
                };
                (x, res, solver.nodes, solver.aborted, ts.elapsed().as_secs_f64())
            }));
        }
        for h in handles {
            let (x, res, nodes, aborted, dt) = h.join().unwrap();
            println!("  RESULT B {:<10}: res={:?}, nodes={}, aborted={}, {:.2}s", coord(x), res, nodes, aborted, dt);
        }
    }
    println!("Done {} in {:.2}s\n", label, t0.elapsed().as_secs_f64());
}

fn eval_one_move_parallel(tables: &Arc<Tables>, base_bd: &Board, x: usize, n: u8, limit: u32) {
    let t0 = Instant::now();
    let mut bd = base_bd.clone();
    bd.put_b(tables, x);
    let nb4 = bd.b4_cells(tables);
    if nb4.count() >= 2 {
        println!("  *** B {}: IMMEDIATE DOUBLE-4 (0 exc)!", coord(x));
        return;
    }
    if nb4.count() == 1 {
        let y = nb4.first_bit().unwrap();
        bd.put_w(tables, y);
        let mut s = Solver::new(tables, 30_000_000);
        let r = s.min_exc(&mut bd, n - 1, limit);
        println!("  B {} (4-threat -> W {}): {:?} ({} nodes, ab={}, {:.2}s)", coord(x), coord(y), r.map(|(c,m)|(c,coord(m))), s.nodes, s.aborted, t0.elapsed().as_secs_f64());
        return;
    }
    let mut s0 = Solver::new(tables, 2_000_000);
    let pt = match s0.win_in_id(&mut bd, 4) {
        Some(p) => p,
        None => { println!("  B {}: no d<=4 pass_tree", coord(x)); return; }
    };
    let min_w = if pt.depth <= 4 { 5 - pt.depth as u32 } else { 1 };
    let rel = pt.used_blacks.or(bd.w_rel_cells(tables, min_w)).andnot(bd.b.or(bd.w));
    let mut replies = Vec::new(); rel.iter_bits(&mut replies);
    let w3 = bd.mask_of_wins(tables, &bd.w3_wins);
    replies.sort_by_key(|&y| if y == pt.black_move { 0 } else if w3.has(y) { 1 } else if pt.used_blacks.has(y) { 2 } else { 3 });

    // Evaluate all replies in parallel (8 threads), each with limit
    let mut total = 0u32;
    let mut failed = false;
    let mut aborted_any = false;
    let mut nonzero = Vec::new();
    for chunk in replies.chunks(8) {
        let mut handles = Vec::new();
        for &y in chunk {
            let t = Arc::clone(tables);
            let mut bdy = bd.clone();
            bdy.put_w(&t, y);
            handles.push(thread::spawn(move || {
                let mut s = Solver::new(&t, 35_000_000);
                let r = s.min_exc(&mut bdy, n - 1, limit);
                (y, r.map(|(c, _)| c), s.nodes, s.aborted)
            }));
        }
        for h in handles {
            let (y, c, _nodes, ab) = h.join().unwrap();
            if ab { aborted_any = true; }
            match c {
                Some(0) => {}
                Some(v) => { total += v; nonzero.push((y, v)); }
                None => { failed = true; nonzero.push((y, 999)); }
            }
        }
        if failed || total >= limit { break; }
    }
    let nz_str: Vec<String> = nonzero.iter().map(|&(y, v)| format!("{}:{}", coord(y), v)).collect();
    println!("  B {:<10} (pt d={}, {} replies): total={}, failed={}, ab={}, {:.2}s | nz=[{}]",
        coord(x), pt.depth, replies.len(), total, failed, aborted_any, t0.elapsed().as_secs_f64(), nz_str.join(", "));
}

fn eval_subpos(tables: &Arc<Tables>, base_bd: &Board, b1: usize, w1: usize, n: u8, limit: u32, label: &str) {
    let t0 = Instant::now();
    let mut bd = base_bd.clone();
    bd.put_b(tables, b1);
    bd.put_w(tables, w1);
    let w4 = bd.w4_cells(tables);
    let cands: Vec<usize> = if w4.count() >= 2 {
        println!("=== {} === W has >=2 4-threats, impossible!", label);
        return;
    } else if w4.count() == 1 {
        vec![w4.first_bit().unwrap()]
    } else {
        bd.candidate_moves(tables)
    };
    println!("=== {} (n={}, limit={}, {} B-cands) ===", label, n, limit, cands.len());
    // First pass: check nb4>=1 or pass_tree d<=4 for each candidate Black move x
    let mut best_exc = limit;
    let mut best_move: Option<usize> = None;
    let mut survivors = Vec::new();
    for chunk in cands.chunks(8) {
        let mut handles = Vec::new();
        for &x in chunk {
            let t = Arc::clone(tables);
            let mut bdx = bd.clone();
            handles.push(thread::spawn(move || {
                bdx.put_b(&t, x);
                let nb4 = bdx.b4_cells(&t).count();
                if nb4 >= 2 { return (x, nb4, Some(0u8), 0u64, false); }
                if nb4 == 1 { return (x, 1, Some(0u8), 0u64, false); }
                let mut s = Solver::new(&t, 1_500_000);
                let pt = s.win_in_id(&mut bdx, (n - 1).min(4));
                (x, 0, pt.map(|p| p.depth), s.nodes, s.aborted)
            }));
        }
        for h in handles {
            let (x, nb4, d, _nodes, ab) = h.join().unwrap();
            if nb4 >= 2 {
                println!("  INSTANT WIN (0 exc) by B {}!", coord(x));
                best_exc = 0; best_move = Some(x);
            } else if nb4 == 1 || d.is_some() {
                survivors.push((x, nb4, d));
            } else if ab {
                survivors.push((x, 0, None));
            }
        }
    }
    if best_exc == 0 {
        println!("  => {} SOLVED: 0 exc via B {} in {:.2}s\n", label, coord(best_move.unwrap()), t0.elapsed().as_secs_f64());
        return;
    }
    survivors.sort_by_key(|&(_, nb4, d)| (if nb4 > 0 { 0 } else { 1 }, d.unwrap_or(99)));
    println!("  {} survivors (nb4 or d<=4 or ab) out of {}", survivors.len(), cands.len());
    for &(x, nb4, d) in &survivors {
        if d.is_none() && nb4 == 0 { continue; }
        let mut bdx = bd.clone();
        bdx.put_b(tables, x);
        if nb4 == 1 {
            let y = bdx.b4_cells(tables).first_bit().unwrap();
            bdx.put_w(tables, y);
            let mut s = Solver::new(tables, 20_000_000);
            let r = s.min_exc(&mut bdx, n - 1, best_exc);
            println!("  cand B {:<10} (4->W {}): res={:?}, nodes={}, ab={}", coord(x), coord(y), r.map(|v| v.0), s.nodes, s.aborted);
            if let Some((c, _)) = r { if c < best_exc { best_exc = c; best_move = Some(x); if best_exc == 0 { break; } } }
        } else {
            let mut s0 = Solver::new(tables, 2_000_000);
            let pt = match s0.win_in_id(&mut bdx, (n - 1).min(4)) { Some(p) => p, None => continue };
            let min_w = if pt.depth <= 4 { 5 - pt.depth as u32 } else { 1 };
            let rel = pt.used_blacks.or(bdx.w_rel_cells(tables, min_w)).andnot(bdx.b.or(bdx.w));
            let mut replies = Vec::new(); rel.iter_bits(&mut replies);
            let mut total = 0u32;
            let mut failed = false;
            let mut ab_any = false;
            let mut nz = Vec::new();
            for chunk in replies.chunks(8) {
                if failed { break; }
                let mut handles = Vec::new();
                for &y in chunk {
                    let t = Arc::clone(tables);
                    let mut bdy = bdx.clone();
                    bdy.put_w(&t, y);
                    let lim = best_exc - total;
                    handles.push(thread::spawn(move || {
                        let mut s = Solver::new(&t, 15_000_000);
                        let r = s.min_exc(&mut bdy, n - 1, lim);
                        (y, r.map(|v| v.0), s.aborted)
                    }));
                }
                for h in handles {
                    let (y, r, ab) = h.join().unwrap();
                    if ab { ab_any = true; }
                    match r {
                        Some(0) => {}
                        Some(v) => { total += v; nz.push((y, v)); if total >= best_exc { failed = true; } }
                        None => { failed = true; nz.push((y, 999)); }
                    }
                }
            }
            if !failed && total < best_exc {
                best_exc = total; best_move = Some(x);
                println!("  *** NEW BEST B {:<10} (d={}, {} replies): total={}, nz={:?}", coord(x), pt.depth, replies.len(), total, nz.iter().map(|&(y,v)| format!("{}:{}", coord(y), v)).collect::<Vec<_>>());
                if best_exc == 0 { break; }
            } else {
                println!("  cand B {:<10} (d={}, {} replies): total={}, failed={}, ab={}, nz_cnt={}", coord(x), pt.depth, replies.len(), total, failed, ab_any, nz.len());
            }
        }
    }
    println!("  => {} DONE: best_exc={} via {:?} in {:.2}s\n", label, best_exc, best_move.map(coord), t0.elapsed().as_secs_f64());
}

fn scan_position(tables: &Arc<Tables>, bd: &Board, n: u8, skip_move: usize, label: &str) {
    let t0 = Instant::now();
    let cands = bd.candidate_moves(tables);
    println!("=== SCAN {} (n={}, {} cands) ===", label, n, cands.len());
    let mut survivors = Vec::new();
    for ch in cands.chunks(8) {
        let mut hs = Vec::new();
        for &x in ch {
            let t = Arc::clone(tables);
            let mut b2 = bd.clone();
            hs.push(thread::spawn(move || {
                b2.put_b(&t, x);
                let nb4 = b2.b4_cells(&t).count();
                if nb4 >= 1 { return (x, nb4, Some(0u8), 0usize); }
                let mut s = Solver::new(&t, 1_500_000);
                let pt = s.win_in_id(&mut b2, 3);
                let rel_cnt = if let Some(ref p) = pt {
                    let min_w = if p.depth <= 4 { 5 - p.depth as u32 } else { 1 };
                    p.used_blacks.or(b2.w_rel_cells(&t, min_w)).andnot(b2.b.or(b2.w)).count() as usize
                } else { 0 };
                (x, 0, pt.map(|p| p.depth), rel_cnt)
            }));
        }
        for h in hs {
            let (x, nb4, d, rel) = h.join().unwrap();
            if nb4 >= 1 || d.is_some() {
                survivors.push((x, nb4, d, rel));
            }
        }
    }
    survivors.sort_by_key(|&(_, nb4, d, rel)| (if nb4 > 0 { 0 } else { 1 }, d.unwrap_or(99), rel));
    for &(x, nb4, d, rel) in &survivors {
        let tag = if x == skip_move { " [MAINLINE]" } else { "" };
        println!("  SURV B {:<10}: nb4={}, d={:?}, rel={}{}", coord(x), nb4, d, rel, tag);
    }
    println!("Scan {} done in {:.2}s ({} survivors)\n", label, t0.elapsed().as_secs_f64(), survivors.len());
}

fn main() {
    let tables = Arc::new(Tables::new());
    let moves16: [(usize, usize); 8] = [
        (112, 128), (126, 98), (141, 143), (158, 97),
        (113, 95), (99, 127), (111, 96), (94, 110)
    ];
    let mut bd16 = Board::new();
    for &(b, w) in &moves16 { bd16.put_b(&tables, b); bd16.put_w(&tables, w); }

    // 1. Check the 3 hard replies of after16 + B:F7(129) at n=7 (limit=30)
    println!("=== Testing after16 + B:F7(129) 3 hard replies (n=7, limit=30) ===");
    eval_subpos(&tables, &bd16, 129, 114, 7, 30, "after16 + B:F7(129) + W:F8(114)");
    eval_subpos(&tables, &bd16, 129, 115, 7, 30, "after16 + B:F7(129) + W:E8(115)");
    eval_subpos(&tables, &bd16, 129, 144, 7, 30, "after16 + B:F7(129) + W:F6(144)");

    // 2. Scan after14 (n=9), after12 (n=10), after10 (n=11), after08 (n=12), alternative08 (n=12)
    let mut bd14 = Board::new();
    for &(b, w) in &moves16[..7] { bd14.put_b(&tables, b); bd14.put_w(&tables, w); }
    scan_position(&tables, &bd14, 9, 94, "after14");

    let mut bd12 = Board::new();
    for &(b, w) in &moves16[..6] { bd12.put_b(&tables, b); bd12.put_w(&tables, w); }
    scan_position(&tables, &bd12, 10, 111, "after12");

    let mut bd10 = Board::new();
    for &(b, w) in &moves16[..5] { bd10.put_b(&tables, b); bd10.put_w(&tables, w); }
    scan_position(&tables, &bd10, 11, 99, "after10");

    let mut bd08 = Board::new();
    for &(b, w) in &moves16[..4] { bd08.put_b(&tables, b); bd08.put_w(&tables, w); }
    scan_position(&tables, &bd08, 12, 113, "after08");

    let mut bd_alt = Board::new();
    for &(b, w) in &[(112usize, 128usize), (126, 98), (141, 143), (113, 111)] {
        bd_alt.put_b(&tables, b); bd_alt.put_w(&tables, w);
    }
    scan_position(&tables, &bd_alt, 12, 999, "alternative08");
}
