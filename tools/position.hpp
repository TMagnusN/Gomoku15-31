// Geometry, occupancy constraints and serialization for 15 x 15 freestyle Gomoku.
#pragma once

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace replay {

using U = std::uint64_t;
using Byte = std::uint8_t;
using std::vector;
using Data = vector<Byte>;

inline void require(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

template<int N> struct Bits {
    U v[N]{};
    bool operator==(const Bits&) const = default;
    explicit operator bool() const {
        U all = 0;
        for (U word : v) all |= word;
        return all != 0;
    }
    Bits operator&(const Bits& b) const {
        Bits a;
        for (int i = 0; i < N; ++i) a.v[i] = v[i] & b.v[i];
        return a;
    }
    Bits operator|(const Bits& b) const {
        Bits a;
        for (int i = 0; i < N; ++i) a.v[i] = v[i] | b.v[i];
        return a;
    }
    Bits operator-(const Bits& b) const {
        Bits a;
        for (int i = 0; i < N; ++i) a.v[i] = v[i] & ~b.v[i];
        return a;
    }
    void operator|=(const Bits& b) { *this = *this | b; }
    void operator-=(const Bits& b) { *this = *this - b; }
    void set(int p) { v[p / 64] |= U(1) << (p % 64); }
    bool has(int p) const { return (v[p / 64] >> (p % 64)) & 1; }
    int count() const {
        int n = 0;
        for (U word : v) n += std::popcount(word);
        return n;
    }
    int first() const {
        for (int i = 0; i < N; ++i)
            if (v[i]) return i * 64 + std::countr_zero(v[i]);
        return -1;
    }
    template<class Fn> void each(Fn f) const {
        for (int i = 0; i < N; ++i)
            for (U word = v[i]; word; word &= word - 1)
                f(i * 64 + std::countr_zero(word));
    }
};

using Cells = Bits<4>;
using Lines = Bits<9>;
inline Cells cells, square[225], segment[572];
inline Lines lines, through[225];
inline int encoded[572];

inline void geometry() {
    int n = 0;
    for (int p = 0; p < 225; ++p) {
        cells.set(p);
        square[p].set(p);
        // Right, down-left, down, down-right. Test both endpoints.
        for (int d = 0; d < 4; ++d) {
            int dr = d == 0 ? 0 : 1;
            int dc = d == 0 ? 1 : d - 2;
            int r = p / 15 + 4 * dr, c = p % 15 + 4 * dc;
            if (r >= 15 || c < 0 || c >= 15) continue;
            for (int k = 0; k < 5; ++k) {
                int q = p + k * (15 * dr + dc);
                through[q].set(n);
                segment[n].set(q);
            }
            encoded[n] = 225 * d + p;
            lines.set(n++);
        }
    }
    require(n == 572, "wrong number of segments");
}

inline Cells spread(const Lines& mask) {
    Cells s;
    mask.each([&](int i) { s |= segment[i]; });
    return s;
}
inline Lines picks(const Cells& mask) {
    Lines s;
    mask.each([&](int p) { s |= through[p]; });
    return s;
}

struct Board {
    Cells occ;
    Lines one, two, three, four; // Segments hit at least this many times.
    Board put(int p) const {
        const Lines& h = through[p];
        return {occ | square[p], one | h, two | (one & h),
                three | (two & h), four | (three & h)};
    }
};

// A plan need not know all of White's stones. It needs some squares occupied,
// some free, and at most j White hits on every segment in limit[j].
struct Precondition {
    Cells need, avoid;
    Lines limit[4];
    Precondition() = default;
    Precondition(const Board& afterBlack, int x) {
        avoid.set(x);
        limit[3] = lines - afterBlack.one;
    }
    void add(const Precondition& child, Cells group) {
        require(group && !(group & child.avoid), "group obstructs a future move");
        avoid |= child.avoid;
        need |= group.count() == 1 ? child.need - group : child.need;
        Lines touched = picks(group);
        require(!(child.limit[0] & touched), "group breaks a White hit limit");
        for (int i = 0; i < 3; ++i)
            limit[i] |= child.limit[i] | (child.limit[i + 1] & touched);
    }
};

struct Plan {
    Precondition pre;
    int cost = 0, moves = 0; // Explicit nodes, then longest path including the win.
    Data buf;
    explicit operator bool() const { return cost != 0; }
    Plan() = default;
    Plan(const Board& b, int x) : pre(b, x), cost(1), moves(1) {
        buf.reserve(16);
        buf.push_back(Byte(x));
        buf.push_back(0);
    }
    void threat(const Board& b, int q) {
        int i = (b.four & through[q]).first();
        require(i >= 0 && !(segment[i] - b.occ - square[q]), "bad winning point");
        pre.avoid.set(q);
        ++buf[1];
        buf.push_back(0);
        buf.push_back(Byte(q));
        buf.push_back(Byte(encoded[i]));
        buf.push_back(Byte(encoded[i] >> 8));
        moves = std::max(moves, 2);
    }
    void add(const Plan& child, Cells group) {
        pre.add(child.pre, group);
        cost += child.cost;
        moves = std::max(moves, child.moves + 1);
        ++buf[1];
        if (group.count() == 1) {
            buf.push_back(1);
            buf.push_back(Byte(group.first()));
        } else {
            buf.push_back(2);
            for (int i = 0; i < 29; ++i)
                buf.push_back(Byte(group.v[i / 8] >> (8 * (i % 8))));
        }
        buf.insert(buf.end(), child.buf.begin(), child.buf.end());
    }
};

} // namespace replay

