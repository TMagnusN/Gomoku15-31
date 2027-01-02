
use std::collections::HashMap;
use std::time::Instant;

// 225-bit bitboard
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
struct BB([u64; 4]);

impl BB {
    const ZERO: BB = BB([0; 4]);
    #[inline]
    fn set(&mut self, i: usize) {
        self.0[i >> 6] |= 1u64 << (i & 63);
    }
    #[inline]
    fn clear(&mut self, i: usize) {
        self.0[i >> 6] &= !(1u64 << (i & 63));
    }
    #[inline]
    fn has(&self, i: usize) -> bool {
        (self.0[i >> 6] & (1u64 << (i & 63))) != 0
    }
    #[inline]
    fn or(&self, o: BB) -> BB {
        BB([self.0[0] | o.0[0], self.0[1] | o.0[1], self.0[2] | o.0[2], self.0[3] | o.0[3]])
    }
    #[inline]
    fn and(&self, o: BB) -> BB {
        BB([self.0[0] & o.0[0], self.0[1] & o.0[1], self.0[2] & o.0[2], self.0[3] & o.0[3]])
    }
    #[inline]
    fn andnot(&self, o: BB) -> BB {
        BB([self.0[0] & !o.0[0], self.0[1] & !o.0[1], self.0[2] & !o.0[2], self.0[3] & !o.0[3]])
    }
    #[inline]
    fn is_zero(&self) -> bool {
        (self.0[0] | self.0[1] | self.0[2] | self.0[3]) == 0
    }
    #[inline]
    fn count(&self) -> u32 {
        self.0[0].count_ones() + self.0[1].count_ones() + self.0[2].count_ones() + self.0[3].count_ones()
    }
    #[inline]
    fn first_bit(&self) -> Option<usize> {
        for w in 0..4 {
            if self.0[w] != 0 {
                return Some((w << 6) + self.0[w].trailing_zeros() as usize);
            }
        }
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
    lean_id: usize, // 225 * d + p
    cells: [usize; 5],
    mask: BB,
}

struct Tables {
    board: BB,
    windows: Vec<Window>,
    cell_windows: Vec<Vec<usize>>, // for each cell, indices into windows
    near2: Vec<BB>, // cells within Chebyshev distance 2
}

impl Tables {
    fn new() -> Self {
        let mut board = BB::ZERO;
        for i in 0..225 { board.set(i); }
        let mut windows = Vec::new();
        let mut cell_windows = vec![Vec::new(); 225];
        // d=0: right (+1), d=1: down-left (+14), d=2: down (+15), d=3: down-right (+16)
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
                        let wid = windows.len();
                        windows.push(Window { lean_id: d * 225 + p, cells, mask });
                        for &idx in &cells {
                            cell_windows[idx].push(wid);
                        }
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
                        let nr = r + dr;
                        let nc = c + dc;
                        if nr >= 0 && nr < 15 && nc >= 0 && nc < 15 {
                            m.set((nr * 15 + nc) as usize);
                        }
                    }
                }
                near2[(r * 15 + c) as usize] = m;
            }
        }
        Tables { board, windows, cell_windows, near2 }
    }

    // Cells that complete a 5-in-a-row for 'me' (given 'opp' blocks windows)
    fn four_threats(&self, me: BB, opp: BB) -> Vec<(usize, usize)> {
        // returns (empty_cell, lean_window_id)
        let mut res = Vec::new();
        let mut seen = BB::ZERO;
        for w in &self.windows {
            if !w.mask.and(opp).is_zero() { continue; }
            let mine = w.mask.and(me);
            if mine.count() == 4 {
                let empty = w.mask.andnot(mine);
                if let Some(q) = empty.first_bit() {
                    if !seen.has(q) {
                        seen.set(q);
                        res.push((q, w.lean_id));
                    }
                }
            }
        }
        res
    }

    // Does 'me' already have 5 in a row?
    fn has_five(&self, me: BB) -> bool {
        for w in &self.windows {
            if w.mask.and(me) == w.mask { return true; }
        }
        false
    }

    // Cells that lie in an open 'me' window with >= min_stones stones of 'me'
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

    // Score candidate Black moves for move ordering
    fn candidate_moves(&self, b: BB, w: BB, full_board: bool) -> Vec<(usize, i32)> {
        let occ = b.or(w);
        let mut region = BB::ZERO;
        if full_board {
            region = self.board.andnot(occ);
        } else {
            for p in occ.iter_bits() {
                region = region.or(self.near2[p]);
            }
            region = region.andnot(occ);
        }
        let mut scores = [0i32; 225];
        for win in &self.windows {
            let bc = win.mask.and(b).count();
            let wc = win.mask.and(w).count();
            if wc == 0 && bc > 0 {
                let s = match bc {
                    3 => 10000, // creates a 4-threat!
                    2 => 200,   // creates a 3-in-a-row
                    1 => 15,
                    _ => 0,
                };
                if s > 0 {
                    for &c in &win.cells {
                        if region.has(c) { scores[c] += s; }
                    }
                }
            } else if bc == 0 && wc >= 2 {
                let s = match wc {
                    3 => 500, // blocks white 3-in-a-row
                    2 => 30,
                    _ => 0,
                };
                for &c in &win.cells {
                    if region.has(c) { scores[c] += s; }
                }
            }
        }
        let mut moves: Vec<(usize, i32)> = region.iter_bits().into_iter().map(|c| (c, scores[c])).collect();
        moves.sort_by(|a, b| b.1.cmp(&a.1));
        moves
    }
}

#[derive(Clone)]
struct WinTree {
    black_move: usize,
    used_blacks: BB,
}

struct Solver<'a> {
    t: &'a Tables,
    tt: HashMap<(BB, BB, u8), bool>,
    nodes: u64,
    node_limit: u64,
    aborted: bool,
}

impl<'a> Solver<'a> {
    fn new(t: &'a Tables, node_limit: u64) -> Self {
        Solver { t, tt: HashMap::new(), nodes: 0, node_limit, aborted: false }
    }

    // Exact check: can Black force a win in <= k Black moves?
    // Returns Some(used_black_cells) if yes.
    fn win_in(&mut self, b: BB, w: BB, k: u8) -> Option<WinTree> {
        if self.aborted { return None; }
        self.nodes += 1;
        if self.nodes > self.node_limit {
            self.aborted = true;
            return None;
        }
        if k == 0 { return None; }

        // 1. Check immediate Black 5-in-a-row
        let b4 = self.t.four_threats(b, w);
        if !b4.is_empty() {
            let x = b4[0].0;
            let mut ub = BB::ZERO;
            ub.set(x);
            return Some(WinTree { black_move: x, used_blacks: ub });
        }
        if k == 1 { return None; }

        // 2. Check White 4-threats
        let w4 = self.t.four_threats(w, b);
        if w4.len() >= 2 { return None; }

        // TT lookup
        if let Some(&res) = self.tt.get(&(b, w, k)) {
            if !res { return None; }
        }

        // Candidate Black moves
        let cands: Vec<usize> = if w4.len() == 1 {
            vec![w4[0].0]
        } else if k == 2 {
            // Only moves that lie in open Black 3-in-a-row windows can create a double-four!
            let b3 = self.t.window_cells_ge(b, w, 3);
            b3.iter_bits()
        } else {
            self.t.candidate_moves(b, w, false).into_iter().map(|(c, _)| c).collect()
        };

        for x in cands {
            if self.aborted { return None; }
            let mut b1 = b;
            b1.set(x);
            let nb4 = self.t.four_threats(b1, w);
            if nb4.len() >= 2 {
                // Double four -> win in 2!
                let mut ub = BB::ZERO;
                ub.set(x);
                ub.set(nb4[0].0);
                ub.set(nb4[1].0);
                return Some(WinTree { black_move: x, used_blacks: ub });
            }
            if k == 2 { continue; }
            if nb4.len() == 1 {
                // Forcing four! White MUST reply at nb4[0].0
                let y = nb4[0].0;
                let mut w1 = w;
                w1.set(y);
                if let Some(sub) = self.win_in(b1, w1, k - 1) {
                    let mut ub = sub.used_blacks;
                    ub.set(x);
                    ub.set(y);
                    return Some(WinTree { black_move: x, used_blacks: ub });
                }
            } else {
                // Non-four move: null-move witness test first!
                let pass_tree = match self.win_in(b1, w, k - 1) {
                    Some(tr) => tr,
                    None => continue,
                };
                // Relevant White replies:
                // - any cell in pass_tree.used_blacks
                // - any cell in an open White window with >= max(1, 5 - (k-1)) White stones
                //   (since White gets at most k-1 moves total including y, wait: Black has k-1 moves left,
                //    so White gets at most k-2 more moves after y! Plus y = k-1 White moves total.
                //    To reach 4 stones before Black's last move? Actually White needs 5 stones to win,
                //    so White needs >= 5 - (k-1) existing stones in a window! For k=3 -> >=3; k=4 -> >=2; k=5 -> >=1)
                let min_w = if k <= 5 { 6 - k as u32 } else { 1 };
                let w_rel = self.t.window_cells_ge(w, b1, min_w);
                let occ1 = b1.or(w);
                let rel = pass_tree.used_blacks.or(w_rel).andnot(occ1);

                // Order White replies: pass_tree.black_move first, then white 3-windows, then rest
                let mut replies = rel.iter_bits();
                let w3 = self.t.window_cells_ge(w, b1, 3);
                replies.sort_by_key(|&y| {
                    if y == pass_tree.black_move { 0 }
                    else if w3.has(y) { 1 }
                    else if pass_tree.used_blacks.has(y) { 2 }
                    else { 3 }
                });

                let mut all_ok = true;
                let mut ub = pass_tree.used_blacks;
                ub.set(x);
                for y in replies {
                    let mut w1 = w;
                    w1.set(y);
                    match self.win_in(b1, w1, k - 1) {
                        Some(sub) => { ub = ub.or(sub.used_blacks); }
                        None => { all_ok = false; break; }
                    }
                }
                if all_ok {
                    return Some(WinTree { black_move: x, used_blacks: ub });
                }
            }
        }

        if !self.aborted {
            self.tt.insert((b, w, k), false);
        }
        None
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
    let mut b18 = BB::ZERO;
    let mut w18 = BB::ZERO;
    for &(b, w) in &moves18 { b18.set(b); w18.set(w); }

    // Test all 15 afterJ5G4* positions at k=4!
    let j5_replies: [(&str, usize); 15] = [
        ("H10", 82), ("K7", 124), ("K6", 139), ("H3", 187), ("L7", 123),
        ("G11", 68), ("F5", 159), ("E7", 130), ("J12", 50), ("J11", 65),
        ("F12", 54), ("J10", 80), ("G2", 203), ("F7", 129), ("F1", 219),
    ];

    let mut b_j5g4 = b18; let mut w_j5g4 = w18;
    b_j5g4.set(157); w_j5g4.set(155);
    b_j5g4.set(125); w_j5g4.set(173);
    b_j5g4.set(172);

    println!("=== Testing 15 afterJ5G4* positions for win in k=4 ===");
    let mut solver = Solver::new(&tables, 2_000_000);
    for &(name, wy) in &j5_replies {
        let mut w = w_j5g4;
        w.set(wy);
        solver.nodes = 0;
        solver.aborted = false;
        let t0 = Instant::now();
        let res = solver.win_in(b_j5g4, w, 4);
        let dt = t0.elapsed().as_secs_f64();
        match res {
            Some(tr) => println!("  afterJ5G4{:<4} (W {}): WIN in 4! B {} ({} nodes, {:.3}s)", name, wy, coord(tr.black_move), solver.nodes, dt),
            None => println!("  afterJ5G4{:<4} (W {}): {} ({} nodes, {:.3}s)", name, wy, if solver.aborted { "ABORTED" } else { "NO WIN in 4" }, solver.nodes, dt),
        }
    }

    // Test the 3 afterF5* positions at k=4!
    println!("\n=== Testing 3 afterF5* positions for win in k=4 ===");
    let mut b_f5 = b18; let mut w_f5 = w18;
    b_f5.set(157); w_f5.set(159);
    b_f5.set(109);

    let f5_cases: [(&str, usize, usize, usize); 3] = [
        ("F5E4J7", 175, 191, 125),
        ("F5E4G4", 175, 191, 173),
        ("F5D3J7", 191, 175, 125),
    ];
    for &(name, w1, b2, w2) in &f5_cases {
        let mut b = b_f5; let mut w = w_f5;
        w.set(w1); b.set(b2); w.set(w2);
        solver.nodes = 0; solver.aborted = false;
        let t0 = Instant::now();
        let res = solver.win_in(b, w, 4);
        let dt = t0.elapsed().as_secs_f64();
        match res {
            Some(tr) => println!("  after{:<8}: WIN in 4! B {} ({} nodes, {:.3}s)", name, coord(tr.black_move), solver.nodes, dt),
            None => println!("  after{:<8}: {} ({} nodes, {:.3}s)", name, if solver.aborted { "ABORTED" } else { "NO WIN in 4" }, solver.nodes, dt),
        }
    }

    // Test afterF5E4, afterF5D3 at k=5, and afterJ5G4 (before 172) at k=5!
    println!("\n=== Testing afterF5E4, afterF5D3 at k=5 ===");
    for &(name, w1) in &[("F5E4", 175usize), ("F5D3", 191usize)] {
        let mut w = w_f5; w.set(w1);
        solver.nodes = 0; solver.aborted = false;
        let t0 = Instant::now();
        let res = solver.win_in(b_f5, w, 5);
        let dt = t0.elapsed().as_secs_f64();
        match res {
            Some(tr) => println!("  after{:<6}: WIN in 5! B {} ({} nodes, {:.3}s)", name, coord(tr.black_move), solver.nodes, dt),
            None => println!("  after{:<6}: {} ({} nodes, {:.3}s)", name, if solver.aborted { "ABORTED" } else { "NO WIN in 5" }, solver.nodes, dt),
        }
    }

    println!("\n=== Testing afterJ5G4 (before 172) at k=5 ===");
    let mut b_j5g4_pre = b18; let mut w_j5g4_pre = w18;
    b_j5g4_pre.set(157); w_j5g4_pre.set(155);
    b_j5g4_pre.set(125); w_j5g4_pre.set(173);
    solver.nodes = 0; solver.aborted = false;
    let t0 = Instant::now();
    let res = solver.win_in(b_j5g4_pre, w_j5g4_pre, 5);
    let dt = t0.elapsed().as_secs_f64();
    match res {
        Some(tr) => println!("  afterJ5G4: WIN in 5! B {} ({} nodes, {:.3}s)", coord(tr.black_move), solver.nodes, dt),
        None => println!("  afterJ5G4: {} ({} nodes, {:.3}s)", if solver.aborted { "ABORTED" } else { "NO WIN in 5" }, solver.nodes, dt),
    }

    println!("\n=== Testing afterF5 (before 109) at k=6 ===");
    let mut b_f5_pre = b18; let mut w_f5_pre = w18;
    b_f5_pre.set(157); w_f5_pre.set(159);
    solver.nodes = 0; solver.aborted = false;
    let t0 = Instant::now();
    let res = solver.win_in(b_f5_pre, w_f5_pre, 6);
    let dt = t0.elapsed().as_secs_f64();
    match res {
        Some(tr) => println!("  afterF5: WIN in 6! B {} ({} nodes, {:.3}s)", coord(tr.black_move), solver.nodes, dt),
        None => println!("  afterF5: {} ({} nodes, {:.3}s)", if solver.aborted { "ABORTED" } else { "NO WIN in 6" }, solver.nodes, dt),
    }
}
