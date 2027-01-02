
use std::collections::HashMap;
use std::time::Instant;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
struct BB([u64; 4]);

impl BB {
    const ZERO: BB = BB([0; 4]);
    #[inline] fn set(&mut self, i: usize) { self.0[i >> 6] |= 1u64 << (i & 63); }
    #[inline] fn has(&self, i: usize) -> bool { (self.0[i >> 6] & (1u64 << (i & 63))) != 0 }
    #[inline] fn or(&self, o: BB) -> BB { BB([self.0[0]|o.0[0], self.0[1]|o.0[1], self.0[2]|o.0[2], self.0[3]|o.0[3]]) }
    #[inline] fn and(&self, o: BB) -> BB { BB([self.0[0]&o.0[0], self.0[1]&o.0[1], self.0[2]&o.0[2], self.0[3]&o.0[3]]) }
    #[inline] fn andnot(&self, o: BB) -> BB { BB([self.0[0]&!o.0[0], self.0[1]&!o.0[1], self.0[2]&!o.0[2], self.0[3]&!o.0[3]]) }
    #[inline] fn is_zero(&self) -> bool { (self.0[0] | self.0[1] | self.0[2] | self.0[3]) == 0 }
    #[inline] fn count(&self) -> u32 { self.0[0].count_ones() + self.0[1].count_ones() + self.0[2].count_ones() + self.0[3].count_ones() }
    #[inline] fn first_bit(&self) -> Option<usize> {
        for w in 0..4 { if self.0[w] != 0 { return Some((w << 6) + self.0[w].trailing_zeros() as usize); } }
        None
    }
    fn iter_bits(&self) -> Vec<usize> {
        let mut out = Vec::new();
        for w in 0..4 {
            let mut x = self.0[w];
            while x != 0 {
                let b = x.trailing_zeros() as usize;
                out.push((w << 6) + b);
                x &= x - 1;
            }
        }
        out
    }
}

struct Window {
    lean_id: usize,
    cells: [usize; 5],
    mask: BB,
}

struct Tables {
    board: BB,
    windows: Vec<Window>,
    near2: Vec<BB>,
}

impl Tables {
    fn new() -> Self {
        let mut board = BB::ZERO;
        for i in 0..225 { board.set(i); }
        let mut windows = Vec::new();
        let dirs: [(isize, isize, usize); 4] = [(0, 1, 1), (1, -1, 14), (1, 0, 15), (1, 1, 16)];
        for (d, &(dr, dc, step)) in dirs.iter().enumerate() {
            for r in 0..15isize {
                for c in 0..15isize {
                    let r4 = r + 4 * dr;
                    let c4 = c + 4 * dc;
                    if r4 >= 0 && r4 < 15 && c4 >= 0 && c4 < 15 {
                        let p = (r * 15 + c) as usize;
                        let mut cells = [0usize; 5];
                        let mut mask = BB::ZERO;
                        for k in 0..5 {
                            let idx = p + k * step;
                            cells[k] = idx;
                            mask.set(idx);
                        }
                        windows.push(Window { lean_id: d * 225 + p, cells, mask });
                    }
                }
            }
        }
        let mut near2 = vec![BB::ZERO; 225];
        for r in 0..15isize {
            for c in 0..15isize {
                let mut m = BB::ZERO;
                for dr in -2..=2 {
                    for dc in -2..=2 {
                        let nr = r + dr; let nc = c + dc;
                        if nr >= 0 && nr < 15 && nc >= 0 && nc < 15 { m.set((nr * 15 + nc) as usize); }
                    }
                }
                near2[(r * 15 + c) as usize] = m;
            }
        }
        Tables { board, windows, near2 }
    }

    fn four_threats(&self, me: BB, opp: BB) -> Vec<(usize, usize)> {
        let mut res = Vec::new();
        let mut seen = BB::ZERO;
        for w in &self.windows {
            if !w.mask.and(opp).is_zero() { continue; }
            let mine = w.mask.and(me);
            if mine.count() == 4 {
                let empty = w.mask.andnot(mine);
                if let Some(q) = empty.first_bit() {
                    if !seen.has(q) { seen.set(q); res.push((q, w.lean_id)); }
                }
            }
        }
        res
    }

    fn window_cells_ge(&self, me: BB, opp: BB, min_stones: u32) -> BB {
        let mut out = BB::ZERO;
        let occ = me.or(opp);
        for w in &self.windows {
            if !w.mask.and(opp).is_zero() { continue; }
            if w.mask.and(me).count() >= min_stones {
                out = out.or(w.mask.andnot(occ));
            }
        }
        out
    }

    fn candidate_moves(&self, b: BB, w: BB) -> Vec<usize> {
        let occ = b.or(w);
        let mut region = BB::ZERO;
        for p in occ.iter_bits() { region = region.or(self.near2[p]); }
        region = region.andnot(occ);
        let mut scores = [0i32; 225];
        for win in &self.windows {
            let bc = win.mask.and(b).count();
            let wc = win.mask.and(w).count();
            if wc == 0 && bc > 0 {
                let s = match bc { 3 => 10000, 2 => 200, 1 => 15, _ => 0 };
                if s > 0 { for &c in &win.cells { if region.has(c) { scores[c] += s; } } }
            } else if bc == 0 && wc >= 2 {
                let s = match wc { 3 => 500, 2 => 30, _ => 0 };
                for &c in &win.cells { if region.has(c) { scores[c] += s; } }
            }
        }
        let mut moves: Vec<(usize, i32)> = region.iter_bits().into_iter().map(|c| (c, scores[c])).collect();
        moves.sort_by(|a, b| b.1.cmp(&a.1));
        moves.into_iter().map(|(c, _)| c).collect()
    }
}

#[derive(Clone)]
struct WinTree {
    black_move: usize,
    used_blacks: BB,
}

struct Solver<'a> {
    t: &'a Tables,
    tt_win: HashMap<(BB, BB, u8), bool>,
    nodes: u64,
    node_limit: u64,
    aborted: bool,
}

impl<'a> Solver<'a> {
    fn new(t: &'a Tables, node_limit: u64) -> Self {
        Solver { t, tt_win: HashMap::new(), nodes: 0, node_limit, aborted: false }
    }

    fn win_in(&mut self, b: BB, w: BB, k: u8) -> Option<WinTree> {
        if self.aborted { return None; }
        self.nodes += 1;
        if self.nodes > self.node_limit { self.aborted = true; return None; }
        if k == 0 { return None; }

        let b4 = self.t.four_threats(b, w);
        if !b4.is_empty() {
            let x = b4[0].0;
            let mut ub = BB::ZERO; ub.set(x);
            return Some(WinTree { black_move: x, used_blacks: ub });
        }
        if k == 1 { return None; }

        let w4 = self.t.four_threats(w, b);
        if w4.len() >= 2 { return None; }

        if let Some(&res) = self.tt_win.get(&(b, w, k)) {
            if !res { return None; }
        }

        let cands: Vec<usize> = if w4.len() == 1 {
            vec![w4[0].0]
        } else if k == 2 {
            self.t.window_cells_ge(b, w, 3).iter_bits()
        } else {
            self.t.candidate_moves(b, w)
        };

        for x in cands {
            if self.aborted { return None; }
            let mut b1 = b; b1.set(x);
            let nb4 = self.t.four_threats(b1, w);
            if nb4.len() >= 2 {
                let mut ub = BB::ZERO; ub.set(x); ub.set(nb4[0].0); ub.set(nb4[1].0);
                return Some(WinTree { black_move: x, used_blacks: ub });
            }
            if k == 2 { continue; }
            if nb4.len() == 1 {
                let y = nb4[0].0;
                let mut w1 = w; w1.set(y);
                if let Some(sub) = self.win_in(b1, w1, k - 1) {
                    let mut ub = sub.used_blacks; ub.set(x); ub.set(y);
                    return Some(WinTree { black_move: x, used_blacks: ub });
                }
            } else {
                let pass_tree = match self.win_in(b1, w, k - 1) {
                    Some(tr) => tr,
                    None => continue,
                };
                let min_w = if k <= 5 { 6 - k as u32 } else { 1 };
                let w_rel = self.t.window_cells_ge(w, b1, min_w);
                let occ1 = b1.or(w);
                let rel = pass_tree.used_blacks.or(w_rel).andnot(occ1);
                let mut replies = rel.iter_bits();
                let w3 = self.t.window_cells_ge(w, b1, 3);
                replies.sort_by_key(|&y| {
                    if y == pass_tree.black_move { 0 }
                    else if w3.has(y) { 1 }
                    else if pass_tree.used_blacks.has(y) { 2 }
                    else { 3 }
                });
                let mut all_ok = true;
                let mut ub = pass_tree.used_blacks; ub.set(x);
                for y in replies {
                    let mut w1 = w; w1.set(y);
                    match self.win_in(b1, w1, k - 1) {
                        Some(sub) => { ub = ub.or(sub.used_blacks); }
                        None => { all_ok = false; break; }
                    }
                }
                if all_ok { return Some(WinTree { black_move: x, used_blacks: ub }); }
            }
        }
        if !self.aborted { self.tt_win.insert((b, w, k), false); }
        None
    }

    // Find minimum exceptions < limit for Black to win in n moves (exceptions win in n+1).
    // Returns Some((count, best_black_move))
    fn min_exc(&mut self, b: BB, w: BB, n: u8, mut limit: u32, verbose: bool) -> Option<(u32, usize)> {
        if self.aborted || limit == 0 { return None; }
        if n == 0 { return None; }

        // Check 0 exceptions first
        if let Some(tr) = self.win_in(b, w, n) {
            return Some((0, tr.black_move));
        }
        if self.aborted || limit <= 1 { return None; }

        if n == 1 {
            if let Some(tr) = self.win_in(b, w, 2) {
                return Some((1, tr.black_move));
            }
            return None;
        }

        let w4 = self.t.four_threats(w, b);
        if w4.len() >= 2 { return None; }
        let cands: Vec<usize> = if w4.len() == 1 {
            vec![w4[0].0]
        } else {
            self.t.candidate_moves(b, w)
        };

        let mut best: Option<(u32, usize)> = None;
        for x in cands {
            if self.aborted { break; }
            let mut b1 = b; b1.set(x);
            let nb4 = self.t.four_threats(b1, w);
            if nb4.len() >= 2 {
                return Some((0, x));
            }
            if nb4.len() == 1 {
                let y = nb4[0].0;
                let mut w1 = w; w1.set(y);
                if let Some((c, _)) = self.min_exc(b1, w1, n - 1, limit, false) {
                    if verbose { println!("    cand B {} (force W {}): {} exc", coord(x), coord(y), c); }
                    if c < limit {
                        limit = c;
                        best = Some((c, x));
                        if limit == 0 { return best; }
                    }
                }
            } else {
                // Non-four move: null-move MUST win in n-1, otherwise >= ~180 exceptions!
                let pass_tree = match self.win_in(b1, w, n - 1) {
                    Some(tr) => tr,
                    None => continue,
                };
                let min_w = if n <= 5 { 6 - n as u32 } else { 1 };
                let w_rel = self.t.window_cells_ge(w, b1, min_w);
                let occ1 = b1.or(w);
                let rel = pass_tree.used_blacks.or(w_rel).andnot(occ1);
                let mut replies = rel.iter_bits();
                let w3 = self.t.window_cells_ge(w, b1, 3);
                replies.sort_by_key(|&y| {
                    if y == pass_tree.black_move { 0 }
                    else if w3.has(y) { 1 }
                    else if pass_tree.used_blacks.has(y) { 2 }
                    else { 3 }
                });
                let mut total: u32 = 0;
                let mut ok = true;
                for y in replies {
                    let mut w1 = w; w1.set(y);
                    match self.min_exc(b1, w1, n - 1, limit - total, false) {
                        Some((c, _)) => {
                            total += c;
                            if total >= limit { ok = false; break; }
                        }
                        None => { ok = false; break; }
                    }
                }
                if ok && total < limit {
                    if verbose { println!("    cand B {} (non-4): {} exc", coord(x), total); }
                    limit = total;
                    best = Some((total, x));
                    if limit == 0 { return best; }
                }
            }
        }
        best
    }
}

fn coord(idx: usize) -> String {
    let r = idx / 15;
    let c = idx % 15;
    let col = (b'A' + (14 - c) as u8) as char;
    let row = 15 - r;
    format!("{}{}({})", col, row, idx)
}

fn main() {
    let tables = Tables::new();
    let moves18: [(usize, usize); 9] = [
        (112, 128), (126, 98), (141, 143), (158, 97),
        (113, 95), (99, 127), (111, 96), (94, 110), (156, 171)
    ];
    let mut b18 = BB::ZERO; let mut w18 = BB::ZERO;
    for &(b, w) in &moves18 { b18.set(b); w18.set(w); }

    let mut b_j5g4 = b18; let mut w_j5g4 = w18;
    b_j5g4.set(157); w_j5g4.set(155);
    b_j5g4.set(125); w_j5g4.set(173);
    b_j5g4.set(172);

    let mut solver = Solver::new(&tables, 5_000_000);

    // 1. Test afterJ5G4F5 (cur 6), afterJ5G4E7 (cur 6), afterJ5G4F7 (cur 3) at n=4
    println!("=== 1. Testing multi-exception n=4 subtrees ===");
    for &(name, wy, cur) in &[("F5", 159usize, 6u32), ("E7", 130, 6), ("F7", 129, 3)] {
        let mut w = w_j5g4; w.set(wy);
        solver.nodes = 0; solver.aborted = false;
        let t0 = Instant::now();
        let res = solver.min_exc(b_j5g4, w, 4, cur + 1, true);
        println!("  afterJ5G4{} (cur {}): {:?} ({} nodes, {:.3}s)", name, cur, res.map(|(c,m)| (c, coord(m))), solver.nodes, t0.elapsed().as_secs_f64());
    }

    // 2. Test afterJ5G4 (before 172, cur 27) at n=5!
    println!("\n=== 2. Testing afterJ5G4 (cur 27) at n=5 ===");
    let mut b_j5g4_pre = b18; let mut w_j5g4_pre = w18;
    b_j5g4_pre.set(157); w_j5g4_pre.set(155);
    b_j5g4_pre.set(125); w_j5g4_pre.set(173);
    solver.nodes = 0; solver.aborted = false;
    let t0 = Instant::now();
    let res = solver.min_exc(b_j5g4_pre, w_j5g4_pre, 5, 28, true);
    println!("  afterJ5G4 (cur 27): {:?} ({} nodes, {:.3}s, aborted={})", res.map(|(c,m)| (c, coord(m))), solver.nodes, t0.elapsed().as_secs_f64(), solver.aborted);

    // 3. Test afterF5E4 (cur 2) at n=5
    println!("\n=== 3. Testing afterF5E4 (cur 2) at n=5 ===");
    let mut b_f5 = b18; let mut w_f5 = w18;
    b_f5.set(157); w_f5.set(159); b_f5.set(109);
    let mut w_f5e4 = w_f5; w_f5e4.set(175);
    solver.nodes = 0; solver.aborted = false;
    let t0 = Instant::now();
    let res = solver.min_exc(b_f5, w_f5e4, 5, 3, true);
    println!("  afterF5E4 (cur 2): {:?} ({} nodes, {:.3}s)", res.map(|(c,m)| (c, coord(m))), solver.nodes, t0.elapsed().as_secs_f64());

    // 4. Test afterF5 (before 109, cur 3) at n=6
    println!("\n=== 4. Testing afterF5 (cur 3) at n=6 ===");
    let mut b_f5_pre = b18; let mut w_f5_pre = w18;
    b_f5_pre.set(157); w_f5_pre.set(159);
    solver.nodes = 0; solver.aborted = false;
    let t0 = Instant::now();
    let res = solver.min_exc(b_f5_pre, w_f5_pre, 6, 4, true);
    println!("  afterF5 (cur 3): {:?} ({} nodes, {:.3}s, aborted={})", res.map(|(c,m)| (c, coord(m))), solver.nodes, t0.elapsed().as_secs_f64(), solver.aborted);
}
