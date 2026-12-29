// Build grouped replies from UnknownGlyph's untrusted 33-ply move choices.
// The line witnesses and defensive coverage are reconstructed from the game.
// Input: MIT, Copyright (c) 2026 UnknownGlyph, GitHub release v1.1.0.
// Reuse the same continuation for multiple replies when all its requirements hold.

#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <cmath>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

using namespace std;
using Byte = unsigned char;
using Cells = bitset<225>;
using Lines = bitset<572>;
using Record = vector<Byte>;
namespace fs = std::filesystem;

template<size_t N> int first(const bitset<N>& mask, int start = 0) {
    while (start < int(N) && !mask[start]) ++start;
    return start;
}

template<class Bits, class Fn> void each(const Bits& mask, Fn f) {
    if (mask.none()) return;
    for (int i = first(mask); i < int(mask.size()); i = first(mask, i+1)) f(i);
}

struct Geometry {
    Cells one[225], line[572];
    Lines hit[225];
    int id[572];
    Geometry() {
        int idx = 0;
        for (int d = 0; d < 4; ++d) for (int x = 0; x < 225; ++x) {
            int step = d == 0 ? 1 : 13 + d;
            if (x + step * 4 >= 225) continue;
            if (d == 1 && x % 15 < 4) continue;
            if ((d == 0 || d == 3) && x % 15 > 10) continue;
            id[idx] = d * 225 + x;
            for (int k = 0; k < 5; ++k) {
                int z = x + k * step;
                line[idx].set(z);
                hit[z].set(idx);
            }
            ++idx;
        }
        if (idx != 572) throw runtime_error("bad windows");
        for (int x = 0; x < 225; ++x) one[x].set(x);
    }
    Lines touched(const Cells& m) const {
        Lines a;
        each(m, [&](int x) { a |= hit[x]; });
        return a;
    }
    Cells footprint(const Lines& m) const {
        Cells a;
        each(m, [&](int i) { a |= line[i]; });
        return a;
    }
    void threat(Record& out, const Cells& b, int q) const {
        int chosen = -1;
        each(hit[q], [&](int i) {
            if (chosen < 0 && (line[i] & ~(b | one[q])).none()) chosen = id[i];
        });
        if (chosen < 0) throw runtime_error("missing winning line");
        out.insert(out.end(), {0, Byte(q), Byte(chosen), Byte(chosen >> 8)});
    }
} const g;

// count[j] holds windows hit by at least j+1 moves. A single alternative set
// can contribute at most one hit to a window, regardless of its cardinality.
struct Position {
    Cells possible, certain;
    Lines count[4];

    void put(const Cells& s) {
        possible |= s;
        if (s.count() == 1) certain |= s;
        Lines touch = g.touched(s);
        for (int i = 3; i > 0; --i) count[i] |= count[i-1] & touch;
        count[0] |= touch;
    }
    Position with(const Cells& s) const {
        Position p(*this);
        p.put(s);
        return p;
    }
};

// The backwards requirements complement the forward positions. Need is a
// lower bound on White; reserved cells must be vacant. A set bit of forbids[j]
// means a pre-existing count of j+1 on that window invalidates this strategy.
struct Strategy {
    Cells need, reserved;
    Lines forbids[4];
    int moves = 1;
    int depth = 1;
    Record data;

    Strategy(int x, const Position& b) {
        data = {Byte(x), 0};
        reserved.set(x);
        forbids[3] = ~b.count[0];
    }
    bool admissible(const Position& w) const {
        if ((need & ~w.certain).any() || (reserved & w.possible).any()) return false;
        for (int i = 0; i < 4; ++i) if ((w.count[i] & forbids[i]).any()) return false;
        return true;
    }
    Cells accepts(const Position& w) const {
        Cells missing = need & ~w.certain;
        if (missing.count() > 1 || (reserved & w.possible).any()) return {};
        for (int i = 0; i < 4; ++i) if ((w.count[i] & forbids[i]).any()) return {};
        Lines critical = forbids[0] | (forbids[1] & w.count[0]) |
                         (forbids[2] & w.count[1]) | (forbids[3] & w.count[2]);
        return ~(reserved | g.footprint(critical)) & (missing.any() ? missing : ~Cells{});
    }
    void add(const Strategy& child, const Cells& s) {
        if (s.none()) throw runtime_error("empty group");
        if (s.count() == 1) {
            need |= child.need & ~s;
            data.push_back(1);
            data.push_back(Byte(first(s)));
        } else {
            need |= child.need;
            data.push_back(2);
            for (int k = 0; k < 29; ++k)
                data.push_back(Byte(((s >> (8*k)) & Cells{255}).to_ulong()));
        }
        reserved |= child.reserved;
        Lines used = g.touched(s);
        for (int i = 0; i < 3; ++i) forbids[i] |= child.forbids[i] | (child.forbids[i+1] & used);
        data.insert(data.end(), child.data.begin(), child.data.end());
        ++data[1];
        moves += child.moves;
        depth = max(depth, child.depth + 1);
    }
    void attack(const Position& b, int q) {
        ++data[1];
        reserved.set(q);
        g.threat(data, b.possible, q);
        depth = max(depth, 2);
    }
};

struct Candidate {
    Strategy plan;
    Cells answers;
};

struct Converter {
    Record bytes;
    vector<int> end;
    vector<int> history;
    size_t seen = 0;
    // Record subtree boundaries so moves made redundant by a threat can be skipped.
    int scan(int pos, int remaining = 16) {
        if (remaining == 0) throw runtime_error("excessive depth");
        int i = pos + 2, n = bytes.at(pos + 1);
        for (int k = 0; k < n; ++k) i = scan(i + 1, remaining-1);
        return end[pos] = i;
    }

    explicit Converter(const fs::path& input) {
        ifstream f(input, ios::binary | ios::ate);
        if (!f) throw runtime_error(input.string());
        auto size = f.tellg();
        if (size <= 0 || size > 10000000) throw runtime_error("bad move tape size");
        bytes.resize(size_t(size));
        f.seekg(0);
        if (!f.read(reinterpret_cast<char*>(bytes.data()), bytes.size())) throw runtime_error("read failed");
        end.resize(bytes.size());
        if (scan(0) != int(bytes.size())) throw runtime_error("trailing data");
    }

    [[noreturn]] void fail(const char* reason, int pos) {
        cerr << reason << " at " << pos << " after " << seen << " visited nodes. Path:";
        for (int y : history) cerr << ' ' << y;
        cerr << '\n';
        throw runtime_error(reason);
    }

    Strategy choose(int pos, const Position& before, const Position& w, int budget) {
        ++seen;
        int x = bytes[pos];
        if (x >= 225 || w.possible[x] || before.possible[x]) fail("illegal Black", pos);
        if (budget < 2) fail("no budget", pos);
        Position b = before.with(g.one[x]);
        if ((w.count[3] & ~b.count[0]).any()) fail("White wins", pos);
        Cells avail = ~b.possible;
        Cells free = avail & ~w.certain;
        Strategy result(x, b);

        // After a four, every White reply except the forced block loses in one.
        Cells immediate = g.footprint(b.count[3] & ~g.touched(w.possible)) & avail;
        if (immediate.count() >= 2) {
            int p = first(immediate);
            result.attack(b, p);
            result.attack(b, first(immediate, p+1));
            return result;
        }
        int n = bytes[pos+1];
        array<int,226> child{};
        Cells explicitMoves;
        int next = pos+2;
        for (int j = 0; j < n; ++j) {
            int y = bytes[next++];
            if (y > 225 || child[y]) fail("bad White reply", pos);
            child[y] = next;
            if (y < 225) explicitMoves.set(y);
            next = end[next];
        }
        auto sub = [&](int y, Cells s) {
            history.push_back(x);
            history.push_back(y);
            auto value = choose(child[y], b, w.with(s), budget-1);
            history.pop_back();
            history.pop_back();
            return value;
        };
        if (immediate.any() && (child[first(immediate)] || child[225])) {
            int q = first(immediate);
            int y = child[q] ? q : 225;
            result.attack(b, q);
            auto continuation = sub(y, g.one[q]);
            result.add(continuation, g.one[q]);
            if (!result.admissible(w)) fail("forced assumptions", pos);
            return result;
        }
        if (budget < 3) fail("four required", pos);

        vector<Candidate> plans;
        plans.reserve(n + 8);
        auto offer = [&](Strategy childPlan, int origin) {
            Cells scope = childPlan.accepts(w) & avail;
            if (origin >= 0 && origin < 225 && !scope[origin]) fail("unusable continuation", pos);
            if (scope.any()) plans.push_back({std::move(childPlan), scope});
        };

        // Two open triples through a common empty point give a double threat.
        // The scope of this plan automatically excludes any White counterattack.
        Cells links[225];
        Cells centers;
        each(b.count[2] & ~g.touched(w.possible), [&](int i) {
            Cells gaps = g.line[i] & avail;
            if (gaps.count() != 2) return;
            int p = first(gaps), q = first(gaps, p+1);
            links[p].set(q);
            links[q].set(p);
            centers |= gaps;
        });
        each(centers, [&](int t) {
            if (links[t].count() < 2) return;
            Position after = b.with(g.one[t]);
            each(links[t], [&](int a) {
                for (int c = first(links[t], a+1); c < 225; c = first(links[t], c+1)) {
                    Strategy fork(t, after);
                    fork.attack(after, a);
                    fork.attack(after, c);
                    offer(std::move(fork), -1);
                }
            });
        });
        if (immediate.any()) {
            result.attack(b, first(immediate));
            free &= immediate;
        }
        Cells required = free;
        for (const auto& a : plans) required &= ~a.answers;
        if (child[225] && (required & ~explicitMoves).any()) {
            Cells pass = free & ~explicitMoves;
            auto fallback = sub(225, pass);
            if ((pass & ~fallback.accepts(w)).any()) fail("pass coverage", pos);
            offer(std::move(fallback), 225);
        }
        for (const auto& a : plans) required &= ~a.answers;
        if ((required & ~explicitMoves).any()) {
            cerr << "No reply for " << first(required & ~explicitMoves) << ", moves=" << n << '\n';
            fail("missing child", pos);
        }
        each(required, [&](int y) { offer(sub(y, g.one[y]), y); });
        // Greedy set cover, balancing the number of covered squares against
        // the size of the child. This score has no role in verification.
        Cells todo = free, occupied = w.certain;
        while (todo.any()) {
            int index = -1;
            double best = 0;
            for (int j = 0; j < int(plans.size()); ++j) {
                auto& a = plans[j];
                int count = (todo & a.answers).count();
                if (!count) continue;
                double score = double(count) / pow(double(a.plan.moves + 3), 0.7);
                if (score > best) { best = score; index = j; }
            }
            if (index < 0) fail("uncovered", pos);
            const auto& a = plans[index];
            Cells group = a.answers & (todo | occupied);
            result.add(a.plan, group);
            todo &= ~group;
            occupied &= ~group;
        }
        result.need |= occupied;
        if (!result.admissible(w)) fail("bad precondition", pos);
        return result;
    }
};

int main(int argc, char** argv) {
    const fs::path dir = argc > 1 ? argv[1] : "output";
    const fs::path inputDir = argc > 2 ? argv[2] : "moves";
    fs::create_directories(dir);
    int total = 0;
    for (int y = 224; y > 112; --y) {
        if (y%15 < 7 || y%15 > y/15) continue;
        auto input = inputDir / (to_string(y) + ".moves");
        clock_t t = clock();
        Converter c(input);
        c.history = {112, y};
        auto s = c.choose(0, Position{}.with(g.one[112]), Position{}.with(g.one[y]), 16);
        if (s.depth > 16) throw runtime_error("too deep");
        auto path = dir / (to_string(y) + ".bin");
        ofstream out(path, ios::binary);
        out.write(reinterpret_cast<const char*>(s.data.data()), s.data.size());
        if (!out) throw runtime_error("write failed");
        total += s.moves;
        cout << "W2 " << y << " : " << c.seen << '/' << (c.bytes.size() + 1) / 3
             << " visited, " << s.moves << " nodes, " << s.data.size() << " bytes, "
             << s.depth * 2 + 1 << " plies, " << (clock() - t) / double(CLOCKS_PER_SEC)
             << " s, cumulative " << total << endl;
    }
}
