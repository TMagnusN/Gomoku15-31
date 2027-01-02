
use std::collections::HashMap;
use std::sync::Arc;
use std::thread;
use std::time::Instant;

const INF: u32 = 1_000_000_000;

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

    fn candidate_moves(&self, t: &Tables, max_cands: usize) -> Vec<usize> {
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
        add_score(&mut scores, &self.b2_wins, 300);
        add_score(&mut scores, &self.w3_wins, 800);
        add_score(&mut scores, &self.w2_wins, 50);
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
        moves.truncate(max_cands);
        moves.into_iter().map(|(c, _)| c).collect()
    }
}

struct WinTree { black_move: usize, used_blacks: BB, depth: u8 }

#[derive(Clone, Copy)]
struct PnDn { pn: u32, dn: u32 }

struct Dfpn<'a> {
    t: &'a Tables,
    tt_or: HashMap<(u64, u8), PnDn>,
    tt_and: HashMap<(u64, u8), PnDn>,
    nodes: u64,
    node_limit: u64,
}

impl<'a> Dfpn<'a> {
    fn new(t: &'a Tables, node_limit: u64) -> Self {
        Dfpn { t, tt_or: HashMap::with_capacity(200_000), tt_and: HashMap::with_capacity(200_000), nodes: 0, node_limit }
    }

    fn vcf(&mut self, bd: &mut Board, k: u8, budget: &mut u32) -> Option<WinTree> {
        if k == 0 || *budget == 0 { return None; }
        *budget -= 1;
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
                let res = self.vcf(bd, k - 1, budget);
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

    fn win_in_small(&mut self, bd: &mut Board, k: u8) -> Option<WinTree> {
        let mut bud = 2000;
        if let Some(tr) = self.vcf(bd, k, &mut bud) { return Some(tr); }
        if k <= 2 { return None; }
        // k == 3 exact
        let w4 = bd.w4_cells(self.t);
        if w4.count() >= 2 { return None; }
        let cands: Vec<usize> = if w4.count() == 1 { vec![w4.first_bit().unwrap()] } else { bd.candidate_moves(self.t, 40) };
        for x in cands {
            bd.put_b(self.t, x);
            let nb4 = bd.b4_cells(self.t);
            if nb4.count() >= 2 {
                let mut v = Vec::new(); nb4.iter_bits(&mut v);
                let mut ub = BB::ZERO; ub.set(x); ub.set(v[0]); ub.set(v[1]);
                bd.pop_b(self.t, x);
                return Some(WinTree { black_move: x, used_blacks: ub, depth: 2 });
            }
            if nb4.count() == 1 {
                let y = nb4.first_bit().unwrap();
                bd.put_w(self.t, y);
                let mut b2 = 500;
                let res = self.vcf(bd, 2, &mut b2);
                bd.pop_w(self.t, y);
                bd.pop_b(self.t, x);
                if let Some(sub) = res {
                    let mut ub = sub.used_blacks; ub.set(x); ub.set(y);
                    return Some(WinTree { black_move: x, used_blacks: ub, depth: sub.depth + 1 });
                }
            } else {
                let mut b2 = 500;
                let pt = match self.vcf(bd, 2, &mut b2) {
                    Some(tr) => tr,
                    None => { bd.pop_b(self.t, x); continue; }
                };
                let rel = pt.used_blacks.or(bd.w_rel_cells(self.t, 3)).andnot(bd.b.or(bd.w));
                let mut replies = Vec::new(); rel.iter_bits(&mut replies);
                let mut ok = true;
                let mut ub = pt.used_blacks; ub.set(x);
                for y in replies {
                    bd.put_w(self.t, y);
                    let mut b3 = 500;
                    match self.vcf(bd, 2, &mut b3) {
                        Some(sub) => { ub = ub.or(sub.used_blacks); }
                        None => { ok = false; bd.pop_w(self.t, y); break; }
                    }
                    bd.pop_w(self.t, y);
                }
                bd.pop_b(self.t, x);
                if ok { return Some(WinTree { black_move: x, used_blacks: ub, depth: 3 }); }
            }
        }
        None
    }

    fn get_or(&self, h: u64, k: u8) -> PnDn {
        self.tt_or.get(&(h, k)).copied().unwrap_or(PnDn { pn: 1, dn: 1 })
    }
    fn get_and(&self, h: u64, k: u8) -> PnDn {
        self.tt_and.get(&(h, k)).copied().unwrap_or(PnDn { pn: 1, dn: 1 })
    }

    // OR node: Black to move, k Black moves remaining
    fn mid_or(&mut self, bd: &mut Board, k: u8, th_pn: u32, th_dn: u32) -> PnDn {
        let key = (bd.hash, k);
        if let Some(&e) = self.tt_or.get(&key) {
            if e.pn == 0 || e.dn == 0 || e.pn >= th_pn || e.dn >= th_dn { return e; }
        }
        self.nodes += 1;
        if self.nodes > self.node_limit { return self.get_or(bd.hash, k); }

        // Terminal checks
        if k == 0 {
            let r = PnDn { pn: INF, dn: 0 }; self.tt_or.insert(key, r); return r;
        }
        if bd.b4_cells(self.t).first_bit().is_some() {
            let r = PnDn { pn: 0, dn: INF }; self.tt_or.insert(key, r); return r;
        }
        if k == 1 {
            let r = PnDn { pn: INF, dn: 0 }; self.tt_or.insert(key, r); return r;
        }
        let w4 = bd.w4_cells(self.t);
        let w4_cnt = w4.count();
        if w4_cnt >= 2 {
            let r = PnDn { pn: INF, dn: 0 }; self.tt_or.insert(key, r); return r;
        }
        if k <= 3 {
            let r = if self.win_in_small(bd, k).is_some() { PnDn { pn: 0, dn: INF } } else { PnDn { pn: INF, dn: 0 } };
            self.tt_or.insert(key, r); return r;
        }
        // Quick VCF check
        let mut bud = 400;
        if self.vcf(bd, k, &mut bud).is_some() {
            let r = PnDn { pn: 0, dn: INF }; self.tt_or.insert(key, r); return r;
        }

        // Generate Black candidate moves (top 20 for k>=6, top 30 for k<=5)
        let cands: Vec<usize> = if w4_cnt == 1 {
            vec![w4.first_bit().unwrap()]
        } else {
            bd.candidate_moves(self.t, if k >= 6 { 20 } else { 30 })
        };
        if cands.is_empty() {
            let r = PnDn { pn: INF, dn: 0 }; self.tt_or.insert(key, r); return r;
        }

        loop {
            if self.nodes > self.node_limit { return self.get_or(bd.hash, k); }
            let mut min_pn = INF;
            let mut second_pn = INF;
            let mut sum_dn = 0u32;
            let mut best_x = cands[0];
            let mut best_dn = 1u32;

            for &x in &cands {
                let ch_hash = bd.hash ^ self.t.zob_b[x];
                let e = self.get_and(ch_hash, k - 1);
                if e.pn < min_pn {
                    second_pn = min_pn;
                    min_pn = e.pn;
                    best_x = x;
                    best_dn = e.dn;
                } else if e.pn < second_pn {
                    second_pn = e.pn;
                }
                sum_dn = sum_dn.saturating_add(e.dn).min(INF);
                if min_pn == 0 { break; }
            }

            let cur = PnDn { pn: min_pn, dn: if min_pn == 0 { INF } else { sum_dn } };
            if self.tt_or.len() < 2_000_000 { self.tt_or.insert(key, cur); }
            if cur.pn >= th_pn || cur.dn >= th_dn { return cur; }

            let c_th_pn = th_pn.min(second_pn.saturating_add(1));
            let c_th_dn = th_dn.saturating_sub(sum_dn).saturating_add(best_dn).min(INF);
            bd.put_b(self.t, best_x);
            self.mid_and(bd, k - 1, c_th_pn, c_th_dn);
            bd.pop_b(self.t, best_x);
        }
    }

    // AND node: White to move, Black has k moves remaining after White's reply
    fn mid_and(&mut self, bd: &mut Board, k: u8, th_pn: u32, th_dn: u32) -> PnDn {
        let key = (bd.hash, k);
        if let Some(&e) = self.tt_and.get(&key) {
            if e.pn == 0 || e.dn == 0 || e.pn >= th_pn || e.dn >= th_dn { return e; }
        }
        self.nodes += 1;
        if self.nodes > self.node_limit { return self.get_and(bd.hash, k); }

        let nb4 = bd.b4_cells(self.t);
        let nb4_cnt = nb4.count();
        if nb4_cnt >= 2 {
            let r = PnDn { pn: 0, dn: INF }; self.tt_and.insert(key, r); return r;
        }
        if nb4_cnt == 1 {
            let y = nb4.first_bit().unwrap();
            bd.put_w(self.t, y);
            let r = self.mid_or(bd, k, th_pn, th_dn);
            bd.pop_w(self.t, y);
            if self.tt_and.len() < 2_000_000 { self.tt_and.insert(key, r); }
            return r;
        }

        // Non-4 Black move: check fast null-move witness (VCF or win_in_small(3))!
        let mut bud = 600;
        let pt = self.vcf(bd, k, &mut bud).or_else(|| if k >= 3 { self.win_in_small(bd, 3) } else { None });
        let replies: Vec<usize> = match pt {
            Some(pt) => {
                let min_w = if pt.depth <= 4 { 5 - pt.depth as u32 } else { 1 };
                let rel = pt.used_blacks.or(bd.w_rel_cells(self.t, min_w)).andnot(bd.b.or(bd.w));
                let mut v = Vec::new(); rel.iter_bits(&mut v); v
            }
            None => {
                // No fast null-move witness -> treat as disproved (or requires too slow threat)
                let r = PnDn { pn: INF, dn: 0 }; self.tt_and.insert(key, r); return r;
            }
        };

        if replies.is_empty() {
            let r = PnDn { pn: 0, dn: INF }; self.tt_and.insert(key, r); return r;
        }

        loop {
            if self.nodes > self.node_limit { return self.get_and(bd.hash, k); }
            let mut sum_pn = 0u32;
            let mut min_dn = INF;
            let mut second_dn = INF;
            let mut best_y = replies[0];
            let mut best_pn = 1u32;

            for &y in &replies {
                let ch_hash = bd.hash ^ self.t.zob_w[y];
                let e = self.get_or(ch_hash, k);
                if e.dn < min_dn {
                    second_dn = min_dn;
                    min_dn = e.dn;
                    best_y = y;
                    best_pn = e.pn;
                } else if e.dn < second_dn {
                    second_dn = e.dn;
                }
                sum_pn = sum_pn.saturating_add(e.pn).min(INF);
                if min_dn == 0 { break; }
            }

            let cur = PnDn { pn: if min_dn == 0 { INF } else { sum_pn }, dn: min_dn };
            if self.tt_and.len() < 2_000_000 { self.tt_and.insert(key, cur); }
            if cur.pn >= th_pn || cur.dn >= th_dn { return cur; }

            let c_th_dn = th_dn.min(second_dn.saturating_add(1));
            let c_th_pn = th_pn.saturating_sub(sum_pn).saturating_add(best_pn).min(INF);
            bd.put_w(self.t, best_y);
            self.mid_or(bd, k, c_th_pn, c_th_dn);
            bd.pop_w(self.t, best_y);
        }
    }
}

fn coord(idx: usize) -> String {
    let r = idx / 15; let c = idx % 15;
    format!("{}{}({})", (b'A' + (14 - c) as u8) as char, 15 - r, idx)
}

fn test_dfpn_root(tables: &Arc<Tables>, base_bd: &Board, k: u8, node_limit: u64, label: &str) {
    let t0 = Instant::now();
    let cands = base_bd.candidate_moves(tables, 24);
    println!("=== df-pn {} (k={}, {} root cands, {}M nodes/cand) ===", label, k, cands.len(), node_limit / 1_000_000);
    for chunk in cands.chunks(8) {
        let mut handles = Vec::new();
        for &x in chunk {
            let t = Arc::clone(tables);
            let mut bd = base_bd.clone();
            handles.push(thread::spawn(move || {
                let ts = Instant::now();
                bd.put_b(&t, x);
                let mut dfpn = Dfpn::new(&t, node_limit);
                let r = dfpn.mid_and(&mut bd, k - 1, INF, INF);
                (x, r, dfpn.nodes, ts.elapsed().as_secs_f64())
            }));
        }
        for h in handles {
            let (x, r, nodes, dt) = h.join().unwrap();
            let tag = if r.pn == 0 { "*** PROVED WIN (0 EXC) ***" } else if r.dn == 0 { "disproved" } else { "unknown" };
            if r.pn == 0 || r.dn > 0 {
                println!("  B {:<10}: {} (pn={}, dn={}, {} nodes, {:.2}s)", coord(x), tag, r.pn, r.dn, nodes, dt);
            }
        }
    }
    println!("Done {} in {:.2}s\n", label, t0.elapsed().as_secs_f64());
}

// Test a position at depth k, allowing quiet root Black moves!
// For each root Black move x:
//   - If nb4 >= 2: IMMEDIATE WIN!
//   - If nb4 == 1: test forced W reply with dfpn(k-1).
//   - If nb4 == 0: first test null-move dfpn(k-1)! If proved, test top-20 W replies; if all proved, test ALL legal W replies!
fn test_quiet_root(tables: &Arc<Tables>, base_bd: &Board, k: u8, node_limit: u64, label: &str) {
    let t0 = Instant::now();
    let w4 = base_bd.w4_cells(tables);
    let cands: Vec<usize> = if w4.count() >= 2 { println!("[{}] W4>=2!", label); return; }
        else if w4.count() == 1 { vec![w4.first_bit().unwrap()] }
        else { base_bd.candidate_moves(tables, 32) };
    println!("=== Quiet-Root df-pn {} (k={}, {} cands, {}k nodes/test) ===", label, k, cands.len(), node_limit / 1000);

    for chunk in cands.chunks(8) {
        let mut handles = Vec::new();
        for &x in chunk {
            let t = Arc::clone(tables);
            let mut bd = base_bd.clone();
            handles.push(thread::spawn(move || {
                let ts = Instant::now();
                bd.put_b(&t, x);
                let nb4 = bd.b4_cells(&t);
                if nb4.count() >= 2 {
                    return (x, "DOUBLE-4 WIN", 0, 0, 0, ts.elapsed().as_secs_f64());
                }
                let mut dfpn = Dfpn::new(&t, node_limit);
                if nb4.count() == 1 {
                    let y = nb4.first_bit().unwrap();
                    bd.put_w(&t, y);
                    let r = dfpn.mid_or(&mut bd, k - 1, INF, INF);
                    let st = if r.pn == 0 { "*** PROVED ***" } else if r.dn == 0 { "disproved" } else { "unknown" };
                    return (x, st, r.pn, r.dn, dfpn.nodes, ts.elapsed().as_secs_f64());
                }
                // First check fast pass_tree (vcf or win_in_small(3))
                let r_and = dfpn.mid_and(&mut bd, k - 1, INF, INF);
                if r_and.pn == 0 {
                    return (x, "*** PROVED (fast-pt) ***", 0, INF, dfpn.nodes, ts.elapsed().as_secs_f64());
                }
                // If fast-pt failed, test quiet move: first check null-move (White passes) with dfpn!
                let mut dfpn_q = Dfpn::new(&t, node_limit);
                let r_pass = dfpn_q.mid_or(&mut bd, k - 1, INF, INF);
                if r_pass.pn != 0 {
                    let st = if r_pass.dn == 0 { "pass-disproved" } else { "pass-unknown" };
                    return (x, st, r_pass.pn, r_pass.dn, dfpn_q.nodes, ts.elapsed().as_secs_f64());
                }
                // Null-move PROVED! Now test top 25 White replies!
                let w_cands = bd.candidate_moves(&t, 25);
                let mut proved_w = 0u32;
                let mut failed_w = 0u32;
                let mut unk_w = 0u32;
                for &y in &w_cands {
                    bd.put_w(&t, y);
                    let r = dfpn_q.mid_or(&mut bd, k - 1, INF, INF);
                    bd.pop_w(&t, y);
                    if r.pn == 0 { proved_w += 1; }
                    else if r.dn == 0 { failed_w += 1; if failed_w >= 3 { break; } }
                    else { unk_w += 1; if unk_w >= 3 { break; } }
                }
                if failed_w == 0 && unk_w == 0 {
                    return (x, "*** QUIET ALL-25 PROVED! ***", 0, proved_w, dfpn_q.nodes, ts.elapsed().as_secs_f64());
                } else if failed_w <= 2 && unk_w <= 2 {
                    return (x, "QUIET NEAR-WIN!", failed_w, unk_w, dfpn_q.nodes, ts.elapsed().as_secs_f64());
                }
                (x, "quiet-failed", failed_w, unk_w, dfpn_q.nodes, ts.elapsed().as_secs_f64())
            }));
        }
        for h in handles {
            let (x, st, a, b, nodes, dt) = h.join().unwrap();
            if st.starts_with("***") || st.contains("NEAR") || st == "unknown" || st == "pass-unknown" {
                println!("  B {:<10}: {:<26} (a={}, b={}, {} nodes, {:.2}s)", coord(x), st, a, b, nodes, dt);
            }
        }
    }
    println!("Done {} in {:.2}s\n", label, t0.elapsed().as_secs_f64());
}

fn main() {
    let tables = Arc::new(Tables::new());
    let moves18: [(usize, usize); 9] = [
        (112, 128), (126, 98), (141, 143), (158, 97),
        (113, 95), (99, 127), (111, 96), (94, 110), (156, 171)
    ];

    // 1. alternative08 (k=12) with quiet root!
    let mut bd_alt = Board::new();
    for &(b, w) in &[(112usize, 128usize), (126, 98), (141, 143), (113, 111)] {
        bd_alt.put_b(&tables, b); bd_alt.put_w(&tables, w);
    }
    test_quiet_root(&tables, &bd_alt, 12, 400_000, "alternative08 (k=12)");

    // 2. after10 (k=11) with quiet root!
    let mut bd10 = Board::new();
    for &(b, w) in &moves18[..5] { bd10.put_b(&tables, b); bd10.put_w(&tables, w); }
    test_quiet_root(&tables, &bd10, 11, 400_000, "after10 (k=11)");

    // 3. after08 (k=12) with quiet root!
    let mut bd08 = Board::new();
    for &(b, w) in &moves18[..4] { bd08.put_b(&tables, b); bd08.put_w(&tables, w); }
    test_quiet_root(&tables, &bd08, 12, 400_000, "after08 (k=12)");

    // 4. alt12+F7/E6+F8/F9 and +F8/F6 (k=8)
    let base_alt12: [(usize, usize); 6] = [
        (112, 128), (126, 98), (141, 143), (113, 111), (127, 155), (97, 82)
    ];
    for &(name, wy) in &[("alt12+F7/E6+F8/F9 (k=8)", 99usize), ("alt12+F7/E6+F8/F6 (k=8)", 144usize)] {
        let mut bd = Board::new();
        for &(b, w) in &base_alt12 { bd.put_b(&tables, b); bd.put_w(&tables, w); }
        bd.put_b(&tables, 129); bd.put_w(&tables, 145);
        bd.put_b(&tables, 114); bd.put_w(&tables, wy);
        test_quiet_root(&tables, &bd, 8, 400_000, name);
    }
}
