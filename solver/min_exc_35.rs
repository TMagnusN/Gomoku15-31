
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

    fn dump_exc(&mut self, bd: &mut Board, n: u8, expected: u32, indent: usize) {
        let pad = "  ".repeat(indent);
        if n == 1 {
            if let Some(tr) = self.win_in_id(bd, 1 + self.extra_k) {
                println!("{}[LEAF n=1, exc=1] B {} (win_in d={})", pad, sq(tr.black_move), tr.depth);
            } else {
                println!("{}[LEAF ERROR]", pad);
            }
            return;
        }
        let res = self.min_exc(bd, n, expected + 1);
        let (c, x) = match res {
            Some(v) => v,
            None => { println!("{}[ERR no sol < {}]", pad, expected + 1); return; }
        };
        bd.put_b(self.t, x);
        let nb4 = bd.b4_cells(self.t);
        if nb4.count() == 1 {
            let y = nb4.first_bit().unwrap();
            println!("{}[n={}, exc={}] B {} (4thr -> W {})", pad, n, c, sq(x), sq(y));
            bd.put_w(self.t, y);
            if c > 0 { self.dump_exc(bd, n - 1, c, indent + 1); }
            bd.pop_w(self.t, y);
            bd.pop_b(self.t, x);
            return;
        }
        let pt = self.win_in_id(bd, n - 1).expect("pass_tree failed");
        let min_w = if pt.depth <= 4 { 5 - pt.depth as u32 } else { 1 };
        let rel = pt.used_blacks.or(bd.w_rel_cells(self.t, min_w)).andnot(bd.b.or(bd.w));
        let mut replies = Vec::new(); rel.iter_bits(&mut replies);
        println!("{}[n={}, exc={}] B {} (pt d={}, {} rel replies)", pad, n, c, sq(x), pt.depth, replies.len());
        let mut nz = Vec::new();
        for y in replies {
            bd.put_w(self.t, y);
            let sub = self.min_exc(bd, n - 1, c + 1).unwrap_or_else(|| panic!("sub min_exc failed for y={}", sq(y)));
            if sub.0 > 0 { nz.push((y, sub.0)); }
            bd.pop_w(self.t, y);
        }
        for (y, sc) in nz {
            println!("{}  W {} -> exc={}", pad, sq(y), sc);
            bd.put_w(self.t, y);
            self.dump_exc(bd, n - 1, sc, indent + 2);
            bd.pop_w(self.t, y);
        }
        bd.pop_b(self.t, x);
    }

}


fn sq(idx: usize) -> String {
    format!("{}{}({})", (b'A' + (idx % 15) as u8) as char, (idx / 15) + 1, idx)
}

fn build_mainline(plies: usize, t: &Tables) -> (Board, u8) {
    let moves: &[(usize, usize)] = &[
        (112, 128), // after02
        (126, 98),  // after04
        (141, 143), // after06
        (158, 97),  // after08
        (113, 95),  // after10
        (99, 127),  // after12
        (111, 96),  // after14
        (94, 110),  // after16
        (156, 171), // after18
    ];
    let pairs = plies / 2;
    let mut bd = Board::new();
    for i in 0..pairs {
        bd.put_b(t, moves[i].0);
        bd.put_w(t, moves[i].1);
    }
    let n = (16 - pairs) as u8;
    (bd, n)
}

fn scan_pos(tables: &Arc<Tables>, base_bd: &Board, n: u8, extra_k: u8, limit: u32, node_limit: u64, label: &str) {
    let t0 = Instant::now();
    let w4 = base_bd.w4_cells(tables);
    let cands: Vec<usize> = if w4.count() >= 2 {
        println!("=== {} === W has >=2 4-threats, impossible!", label);
        return;
    } else if w4.count() == 1 {
        vec![w4.first_bit().unwrap()]
    } else {
        base_bd.candidate_moves(tables)
    };
    println!("=== SCAN {} (n={}, extra_k={}, target_ply={}, limit={}, {} cands, node_limit={}) ===",
        label, n, extra_k, 31 + 2 * extra_k, limit, cands.len(), node_limit);

    // Filter to 4-threats or moves with a pass_tree in <= min(n-1, 4) (or VCF in n-1)
    let mut promising: Vec<(usize, &'static str, u8)> = Vec::new();
    let mut skipped_no_pass: Vec<usize> = Vec::new();
    for &x in &cands {
        let mut bd = base_bd.clone();
        bd.put_b(tables, x);
        let nb4 = bd.b4_cells(tables);
        if nb4.count() >= 2 {
            promising.push((x, "dbl4", 0));
            continue;
        }
        if nb4.count() == 1 {
            promising.push((x, "4thr", 1));
            continue;
        }
        let mut s = Solver::new(tables, 600_000, extra_k);
        if let Some(tr) = s.vcf(&mut bd, n - 1) {
            promising.push((x, "vcf", tr.depth));
        } else if let Some(tr) = s.win_in(&mut bd, 3) {
            promising.push((x, "w3", tr.depth));
        } else if let Some(tr) = s.win_in(&mut bd, 4) {
            promising.push((x, "w4", tr.depth));
        } else {
            skipped_no_pass.push(x);
        }
    }
    println!("  Promising: {} moves | Skipped (no d<=4 pass_tree / VCF): {} moves", promising.len(), skipped_no_pass.len());

    let mut best: Option<(u32, usize)> = None;
    for chunk in promising.chunks(8) {
        let mut handles = Vec::new();
        for &(x, tag, d) in chunk {
            let t = Arc::clone(tables);
            let mut bd = base_bd.clone();
            handles.push(thread::spawn(move || {
                let ts = Instant::now();
                let mut solver = Solver::new(&t, node_limit, extra_k);
                bd.put_b(&t, x);
                let nb4 = bd.b4_cells(&t);
                let res = if nb4.count() >= 2 {
                    Some(0u32)
                } else if nb4.count() == 1 {
                    let y = nb4.first_bit().unwrap();
                    bd.put_w(&t, y);
                    solver.min_exc(&mut bd, n - 1, limit).map(|(c, _)| c)
                } else {
                    match solver.win_in_id(&mut bd, (n - 1).min(4)) {
                        None => None,
                        Some(pt) => {
                            let min_w = if pt.depth <= 4 { 5 - pt.depth as u32 } else { 1 };
                            let rel = pt.used_blacks.or(bd.w_rel_cells(&t, min_w)).andnot(bd.b.or(bd.w));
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
                (x, tag, d, res, solver.nodes, solver.aborted, ts.elapsed().as_secs_f64())
            }));
        }
        for h in handles {
            let (x, tag, d, res, nodes, ab, dt) = h.join().unwrap();
            if let Some(c) = res {
                println!("  *** HIT B {:<10} [{} d={}]: exc={} (nodes={}, ab={}, {:.2}s)", sq(x), tag, d, c, nodes, ab, dt);
                if best.is_none() || c < best.unwrap().0 { best = Some((c, x)); }
            } else if ab {
                println!("  [ABORT] B {:<10} [{} d={}]: >=limit or aborted (nodes={}, {:.2}s)", sq(x), tag, d, nodes, dt);
            } else {
                println!("  [>=lim] B {:<10} [{} d={}]: >= {} (nodes={}, {:.2}s)", sq(x), tag, d, limit, nodes, dt);
            }
        }
    }
    println!("=== DONE {} in {:.2}s | BEST = {:?} ===
", label, t0.elapsed().as_secs_f64(), best.map(|(c, x)| (c, sq(x))));
}


fn eval_move_replies(tables: &Arc<Tables>, base_bd: &Board, x: usize, n: u8, extra_k: u8, limit: u32, node_limit: u64) -> Option<u32> {
    let t0 = Instant::now();
    let mut bd = base_bd.clone();
    bd.put_b(tables, x);
    let nb4 = bd.b4_cells(tables);
    if nb4.count() >= 2 {
        println!("  *** B {}: IMMEDIATE DOUBLE-4 (0 exc)!", sq(x));
        return Some(0);
    }
    if nb4.count() == 1 {
        let y = nb4.first_bit().unwrap();
        bd.put_w(tables, y);
        let mut s = Solver::new(tables, node_limit, extra_k);
        let r = s.min_exc(&mut bd, n - 1, limit);
        println!("  B {:<10} (4thr->W {:<10}): {:?} (nodes={}, ab={}, {:.2}s)",
            sq(x), sq(y), r.map(|(c, m)| (c, sq(m))), s.nodes, s.aborted, t0.elapsed().as_secs_f64());
        return r.map(|(c, _)| c);
    }
    let mut s0 = Solver::new(tables, 2_000_000, extra_k);
    let pt = match s0.win_in_id(&mut bd, (n - 1).min(4)) {
        Some(p) => p,
        None => return None,
    };
    let min_w = if pt.depth <= 4 { 5 - pt.depth as u32 } else { 1 };
    let rel = pt.used_blacks.or(bd.w_rel_cells(tables, min_w)).andnot(bd.b.or(bd.w));
    let mut replies = Vec::new(); rel.iter_bits(&mut replies);
    let w3 = bd.mask_of_wins(tables, &bd.w3_wins);
    replies.sort_by_key(|&y| if y == pt.black_move { 0 } else if w3.has(y) { 1 } else if pt.used_blacks.has(y) { 2 } else { 3 });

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
                let mut s = Solver::new(&t, node_limit, extra_k);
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
    let nz_str: Vec<String> = nonzero.iter().map(|&(y, v)| format!("{}:{}", sq(y), v)).collect();
    if !failed && total < limit {
        println!("  *** HIT B {:<10} (pt d={}, {} replies): total={}, ab={}, {:.2}s | nz=[{}]",
            sq(x), pt.depth, replies.len(), total, aborted_any, t0.elapsed().as_secs_f64(), nz_str.join(", "));
        Some(total)
    } else {
        println!("  [>=lim] B {:<10} (pt d={}, {} replies): total={}, failed={}, ab={}, {:.2}s | nz=[{}]",
            sq(x), pt.depth, replies.len(), total, failed, aborted_any, t0.elapsed().as_secs_f64(), nz_str.join(", "));
        None
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let tables = Arc::new(Tables::new());
    if args.len() < 2 {
        eprintln!("Usage: min_exc_35 scan <plies> <extra_k> <limit> [node_limit]");
        eprintln!("       min_exc_35 move <plies> <x> <extra_k> <limit> [node_limit]");
        eprintln!("       min_exc_35 sub <plies> <b1> <w1> <extra_k> <limit> [node_limit]");
        return;
    }
    match args[1].as_str() {
        "scan" => {
            let plies: usize = args[2].parse().unwrap();
            let extra_k: u8 = args[3].parse().unwrap();
            let limit: u32 = args[4].parse().unwrap();
            let node_limit: u64 = if args.len() > 5 { args[5].parse().unwrap() } else { 40_000_000 };
            let (bd, n) = build_mainline(plies, &tables);
            scan_pos(&tables, &bd, n, extra_k, limit, node_limit, &format!("after{}", plies));
        }
        "move" => {
            let plies: usize = args[2].parse().unwrap();
            let x: usize = args[3].parse().unwrap();
            let extra_k: u8 = args[4].parse().unwrap();
            let limit: u32 = args[5].parse().unwrap();
            let node_limit: u64 = if args.len() > 6 { args[6].parse().unwrap() } else { 40_000_000 };
            let (bd, n) = build_mainline(plies, &tables);
            println!("=== MOVE after{} + B {} (n={}, extra_k={}, limit={}) ===", plies, sq(x), n, extra_k, limit);
            eval_move_replies(&tables, &bd, x, n, extra_k, limit, node_limit);
        }
        "scan_par" => {
            let plies: usize = args[2].parse().unwrap();
            let extra_k: u8 = args[3].parse().unwrap();
            let limit: u32 = args[4].parse().unwrap();
            let node_limit: u64 = if args.len() > 5 { args[5].parse().unwrap() } else { 40_000_000 };
            let (bd, n) = build_mainline(plies, &tables);
            let w4 = bd.w4_cells(&tables);
            let cands: Vec<usize> = if w4.count() >= 2 { vec![] } else if w4.count() == 1 { vec![w4.first_bit().unwrap()] } else { bd.candidate_moves(&tables) };
            println!("=== SCAN_PAR after{} (n={}, extra_k={}, limit={}, {} cands) ===", plies, n, extra_k, limit, cands.len());
            let mut best: Option<(u32, usize)> = None;
            let mut cur_lim = limit;
            for x in cands {
                if let Some(c) = eval_move_replies(&tables, &bd, x, n, extra_k, cur_lim, node_limit) {
                    if c < cur_lim { cur_lim = c; best = Some((c, x)); }
                }
            }
            println!("=== DONE SCAN_PAR after{} | BEST = {:?} ===", plies, best.map(|(c, x)| (c, sq(x))));
        }
        "sub_par" => {
            let plies: usize = args[2].parse().unwrap();
            let b1: usize = args[3].parse().unwrap();
            let w1: usize = args[4].parse().unwrap();
            let extra_k: u8 = args[5].parse().unwrap();
            let limit: u32 = args[6].parse().unwrap();
            let node_limit: u64 = if args.len() > 7 { args[7].parse().unwrap() } else { 40_000_000 };
            let (mut bd, n) = build_mainline(plies, &tables);
            bd.put_b(&tables, b1);
            bd.put_w(&tables, w1);
            let w4 = bd.w4_cells(&tables);
            let cands: Vec<usize> = if w4.count() >= 2 { vec![] } else if w4.count() == 1 { vec![w4.first_bit().unwrap()] } else { bd.candidate_moves(&tables) };
            println!("=== SUB_PAR after{}+B{}+W{} (n={}, extra_k={}, limit={}, {} cands) ===", plies, b1, w1, n - 1, extra_k, limit, cands.len());
            let mut best: Option<(u32, usize)> = None;
            let mut cur_lim = limit;
            for x in cands {
                if let Some(c) = eval_move_replies(&tables, &bd, x, n - 1, extra_k, cur_lim, node_limit) {
                    if c < cur_lim { cur_lim = c; best = Some((c, x)); }
                }
            }
            println!("=== DONE SUB_PAR | BEST = {:?} ===", best.map(|(c, x)| (c, sq(x))));
        }
        "dump_j5" => {
            let extra_k: u8 = args[2].parse().unwrap();
            let (mut bd, n) = build_mainline(18, &tables);
            bd.put_b(&tables, 157);
            bd.put_w(&tables, 155);
            let mut s = Solver::new(&tables, 80_000_000, extra_k);
            let r = s.min_exc(&mut bd, n - 1, 28);
            println!("=== DUMP afterJ5 (extra_k={}, target_ply={}) => {:?} ===", extra_k, 31 + 2 * extra_k, r);
            if let Some((c, _)) = r {
                let mut s2 = Solver::new(&tables, 80_000_000, extra_k);
                s2.dump_exc(&mut bd, n - 1, c, 0);
            }
        }
        "check_j5g4" => {
            let extra_k: u8 = args[2].parse().unwrap();
            let (mut bd, _) = build_mainline(18, &tables);
            bd.put_b(&tables, 157);
            bd.put_w(&tables, 155);
            bd.put_b(&tables, 125);
            bd.put_w(&tables, 173);
            let mut s0 = Solver::new(&tables, 80_000_000, extra_k);
            let best_g4 = s0.min_exc(&mut bd, 5, 28);
            println!("=== afterJ5G4 (n=5, extra_k={}) best = {:?} ===", extra_k, best_g4.map(|(c, m)| (c, sq(m))));
            if let Some((c, x)) = best_g4 {
                bd.put_b(&tables, x);
                let pt = s0.win_in_id(&mut bd, 4).expect("pt at g4");
                let min_w = if pt.depth <= 4 { 5 - pt.depth as u32 } else { 1 };
                let rel = pt.used_blacks.or(bd.w_rel_cells(&tables, min_w)).andnot(bd.b.or(bd.w));
                let mut replies = Vec::new(); rel.iter_bits(&mut replies);
                println!("  B {} (pt d={}, {} rel replies, total={}):", sq(x), pt.depth, replies.len(), c);
                let mut sum = 0u32;
                for y in replies {
                    bd.put_w(&tables, y);
                    let mut sy = Solver::new(&tables, 20_000_000, extra_k);
                    let ry = sy.min_exc(&mut bd, 4, 28).unwrap();
                    if ry.0 > 0 {
                        println!("    W {:<10} -> exc={} (B {})", sq(y), ry.0, sq(ry.1));
                        sum += ry.0;
                    }
                    bd.pop_w(&tables, y);
                }
                println!("  SUM = {}", sum);
            }
        }
        "dump_two" => {
            let (mut base, _) = build_mainline(18, &tables);
            base.put_b(&tables, 157); base.put_w(&tables, 155);
            base.put_b(&tables, 125); base.put_w(&tables, 173);
            base.put_b(&tables, 172);

            fn print_win3(s: &mut Solver, bd: &mut Board, k: u8, indent: usize) {
                let pad = "  ".repeat(indent);
                let b4 = bd.b4_cells(s.t);
                if let Some(x) = b4.first_bit() {
                    println!("{}WIN1 B {} (completes 5)", pad, sq(x));
                    return;
                }
                let tr = s.win_in_id(bd, k).expect("win_in failed");
                let x = tr.black_move;
                bd.put_b(s.t, x);
                let nb4 = bd.b4_cells(s.t);
                if nb4.count() >= 2 {
                    let mut v = Vec::new(); nb4.iter_bits(&mut v);
                    println!("{}WIN2 B {} -> double4 {:?} (k={})", pad, sq(x), v.iter().map(|&i| sq(i)).collect::<Vec<_>>(), k);
                } else if nb4.count() == 1 {
                    let y = nb4.first_bit().unwrap();
                    println!("{}WIN{} B {} (4thr -> W {})", pad, k, sq(x), sq(y));
                    bd.put_w(s.t, y);
                    print_win3(s, bd, k - 1, indent + 1);
                    bd.pop_w(s.t, y);
                } else {
                    let pt = s.win_in_id(bd, k - 1).expect("pt failed");
                    let min_w = if pt.depth <= 4 { 5 - pt.depth as u32 } else { 1 };
                    let rel = pt.used_blacks.or(bd.w_rel_cells(s.t, min_w)).andnot(bd.b.or(bd.w));
                    let mut reps = Vec::new(); rel.iter_bits(&mut reps);
                    println!("{}WIN{} B {} (pt d={}, {} rel replies: {:?})", pad, k, sq(x), pt.depth, reps.len(), reps.iter().map(|&i| sq(i)).collect::<Vec<_>>());
                    println!("{}  [default/pass]:", pad);
                    print_win3(s, bd, k - 1, indent + 2);
                    for y in reps {
                        println!("{}  [if W {}]:", pad, sq(y));
                        bd.put_w(s.t, y);
                        print_win3(s, bd, k - 1, indent + 2);
                        bd.pop_w(s.t, y);
                    }
                }
                bd.pop_b(s.t, x);
            }

            fn dump_node(t: &Tables, bd: &mut Board, n: u8, lim: u32, indent: usize) {
                let pad = "  ".repeat(indent);
                let mut s = Solver::new(t, 20_000_000, 2);
                if n == 1 {
                    println!("{}=== LEAF n=1 (Wins 3) ===", pad);
                    print_win3(&mut s, bd, 3, indent + 1);
                    return;
                }
                let (c, x) = s.min_exc(bd, n, lim).expect("min_exc failed");
                bd.put_b(t, x);
                let nb4 = bd.b4_cells(t);
                if nb4.count() == 1 {
                    let y = nb4.first_bit().unwrap();
                    println!("{}MOVE n={} exc={} B {} -> forced W {}", pad, n, c, sq(x), sq(y));
                    bd.put_w(t, y);
                    if c > 0 { dump_node(t, bd, n - 1, c + 1, indent + 1); }
                    bd.pop_w(t, y);
                } else {
                    let pt = s.win_in_id(bd, n - 1).expect("pt failed");
                    let min_w = if pt.depth <= 4 { 5 - pt.depth as u32 } else { 1 };
                    let rel = pt.used_blacks.or(bd.w_rel_cells(t, min_w)).andnot(bd.b.or(bd.w));
                    let mut reps = Vec::new(); rel.iter_bits(&mut reps);
                    println!("{}MOVE n={} exc={} B {} (pt d={}, {} rel replies)", pad, n, c, sq(x), pt.depth, reps.len());
                    for y in reps {
                        bd.put_w(t, y);
                        let mut sy = Solver::new(t, 10_000_000, 2);
                        let (sc, _) = sy.min_exc(bd, n - 1, c + 1).expect("sub failed");
                        if sc > 0 {
                            println!("{}  EXC W {} -> exc={}", pad, sq(y), sc);
                            dump_node(t, bd, n - 1, sc + 1, indent + 2);
                        }
                        bd.pop_w(t, y);
                    }
                }
                bd.pop_b(t, x);
            }

            for &(wmove, name, lim) in &[(130usize, "W:K9(130) [was 6 -> now 1]", 2u32), (129usize, "W:J9(129) [was 3 -> now 2]", 3u32)] {
                println!("\n================ {} ================", name);
                let mut bd = base.clone();
                bd.put_w(&tables, wmove);
                dump_node(&tables, &mut bd, 4, lim, 0);
            }
        }
        "dump_plans" => {
            let (mut base, _) = build_mainline(18, &tables);
            base.put_b(&tables, 157); base.put_w(&tables, 155);
            base.put_b(&tables, 125); base.put_w(&tables, 173);
            base.put_b(&tables, 172);

            let cases: Vec<(&str, usize, usize, usize, usize, Vec<usize>)> = vec![
                ("W:130 -> B:114/W:115 -> B:129", 130, 114, 115, 129, vec![144]),
                ("W:129 -> B:115/W:114 -> B:131", 129, 115, 114, 131, vec![83, 147]),
            ];
            for (name, w1, b2, w2, b3, excs) in cases {
                println!("\n=== {} ===", name);
                let mut bd = base.clone();
                bd.put_w(&tables, w1); bd.put_b(&tables, b2); bd.put_w(&tables, w2); bd.put_b(&tables, b3);
                let mut s = Solver::new(&tables, 10_000_000, 2);
                let pt = s.win_in_id(&mut bd, 2).expect("pt2");
                let mut v = Vec::new();
                bd.put_b(&tables, pt.black_move);
                bd.b4_cells(&tables).iter_bits(&mut v);
                bd.pop_b(&tables, pt.black_move);
                println!("  PASS WIN2: B {} -> double4 {:?}", sq(pt.black_move), v.iter().map(|&i| sq(i)).collect::<Vec<_>>());
                let rel = pt.used_blacks.or(bd.w_rel_cells(&tables, 3)).andnot(bd.b.or(bd.w));
                let mut reps = Vec::new(); rel.iter_bits(&mut reps);
                for y in reps {
                    if excs.contains(&y) { println!("  EXC W {}", sq(y)); continue; }
                    bd.put_w(&tables, y);
                    let tr = s.win_in_id(&mut bd, 2).expect("sub win2");
                    bd.put_b(&tables, tr.black_move);
                    let mut v2 = Vec::new();
                    bd.b4_cells(&tables).iter_bits(&mut v2);
                    bd.pop_b(&tables, tr.black_move);
                    println!("  IF W {} -> WIN2 B {} -> double4 {:?}", sq(y), sq(tr.black_move), v2.iter().map(|&i| sq(i)).collect::<Vec<_>>());
                    bd.pop_w(&tables, y);
                }
            }
        }
        "eval_board" => {
            let extra_k: u8 = args[2].parse().unwrap();
            let limit: u32 = args[3].parse().unwrap();
            let node_limit: u64 = args[4].parse().unwrap();
            let b_stones: Vec<usize> = args[5].split(',').filter(|s| !s.is_empty()).map(|s| s.parse().unwrap()).collect();
            let w_stones: Vec<usize> = args[6].split(',').filter(|s| !s.is_empty()).map(|s| s.parse().unwrap()).collect();
            let mut bd = Board::new();
            for &x in &b_stones { bd.put_b(&tables, x); }
            for &y in &w_stones { bd.put_w(&tables, y); }
            let n = (16 - b_stones.len()) as u8;
            let t0 = Instant::now();
            let mut s = Solver::new(&tables, node_limit, extra_k);
            let r = s.min_exc(&mut bd, n, limit);
            println!("EVAL_BOARD nb={} nw={} n={} extra_k={} lim={} => {:?} (nodes={}, ab={}, {:.2}s)",
                b_stones.len(), w_stones.len(), n, extra_k, limit,
                r.map(|(c, m)| (c, sq(m))), s.nodes, s.aborted, t0.elapsed().as_secs_f64());
        }
        "sub" => {
            let plies: usize = args[2].parse().unwrap();
            let b1: usize = args[3].parse().unwrap();
            let w1: usize = args[4].parse().unwrap();
            let extra_k: u8 = args[5].parse().unwrap();
            let limit: u32 = args[6].parse().unwrap();
            let node_limit: u64 = if args.len() > 7 { args[7].parse().unwrap() } else { 40_000_000 };
            let (mut bd, n) = build_mainline(plies, &tables);
            bd.put_b(&tables, b1);
            bd.put_w(&tables, w1);
            scan_pos(&tables, &bd, n - 1, extra_k, limit, node_limit, &format!("after{}+B{}+W{}", plies, b1, w1));
        }
        _ => eprintln!("Unknown cmd"),
    }
}
