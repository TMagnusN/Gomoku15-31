// Reuse continuations between openings that reach the same Black stones.
// This program only proposes strategies. Lean checks each output from scratch.
//
//   c++ -std=c++20 -O3 factor.cpp -o factor
//   ./factor input-directory output-directory 1
//
// Each directory contains one tree for each of the 35 White representatives.
// Every pass preserves the deadline of each tree, including the final five.

#include "position.hpp"
#include <filesystem>
#include <unordered_map>
#include <unordered_set>

namespace replay {
namespace fs = std::filesystem;

// The fixed White stones and a simultaneous upper bound for all positions in
// a subtree. A group can touch many segments, but raises each count by at most 1.
struct White {
    Cells fixed;
    Board upper;

    White reply(Cells mask) const {
        if (mask.count() == 1) return {fixed | mask, upper.put(mask.first())};
        Lines h = picks(mask);
        return {fixed, {upper.occ | mask, upper.one | h, upper.two | (upper.one & h),
                        upper.three | (upper.two & h), upper.four | (upper.three & h)}};
    }

    // All requirements except the lower bound on the occupied squares.
    bool fits(const Precondition& p) const {
        return !(p.avoid & upper.occ) && !(p.limit[0] & upper.one)
            && !(p.limit[1] & upper.two) && !(p.limit[2] & upper.three)
            && !(p.limit[3] & upper.four);
    }

    bool permits(const Precondition& p) const { return !(p.need - fixed) && fits(p); }

    // If a child requires one White square we don't already know, the
    // reply must be that square. A saturated segment cannot be touched again.
    Cells replies(const Precondition& p) const {
        if (!fits(p)) return {};
        Cells missing = p.need - fixed;
        if (missing.count() > 1) return {};
        Lines full = p.limit[0] | (p.limit[1] & upper.one)
                   | (p.limit[2] & upper.two) | (p.limit[3] & upper.three);
        if (!missing) return cells - p.avoid - spread(full);
        if ((missing & p.avoid) || (full & through[missing.first()])) return {};
        return missing;
    }
};

struct Reader {
    const Byte *at, *end;

    int get() {
        require(at != end, "short input");
        return *at++;
    }
    int cell() {
        int p = get();
        require(p < 225, "bad cell");
        return p;
    }
    Cells mask(int tag) {
        if (tag == 1) return square[cell()];
        require(tag == 2, "bad branch tag");
        Cells m;
        for (int i = 0; i < 29; ++i) m.v[i / 8] |= U(get()) << (8 * (i % 8));
        require(m && !(m - cells), "bad reply mask");
        return m;
    }
    void skip() {
        cell();
        for (int n = get(); n; --n) {
            int tag = get();
            if (tag == 0) { cell(); get(); get(); }
            else { mask(tag); skip(); }
        }
    }
};

// Hashes only filter duplicate offers. A collision can lose an opportunity
// to save space. It cannot turn a failed game check into a successful one.
U mix(U x) {
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}
struct Hash {
    size_t operator()(const Cells& c) const noexcept {
        return mix(c.v[0] + mix(c.v[1] + mix(c.v[2] + mix(c.v[3]))));
    }
};

struct Entry {
    Precondition pre;
    int cost = 1, moves = 1, next = 0;
    const Byte *begin, *end;
    U key = 0;

    Plan copy() const {
        Plan p;
        p.pre = pre;
        p.cost = cost;
        p.moves = moves;
        p.buf.assign(begin, end);
        return p;
    }
};

struct Offer {
    Cells mask;
    int cost;
    const Plan* local;
    const Entry* saved;

    void use(Plan& parent, Cells group) const {
        if (local) parent.add(*local, group);
        else parent.add(saved->copy(), group);
    }
};

class Factor {
    // The input buffers own the bytes referenced by entries. Bounding the
    // number of entries limits memory without changing the proof obligations.
    static constexpr int maxEntries = 1'100'000;
    std::array<Data, 225> input;
    std::array<int, 225> budget{};
    std::unordered_map<Cells, int, Hash> head;
    std::unordered_set<U> seen;
    vector<Entry> book;

    int first(Cells black) const {
        auto i = head.find(black);
        return i == head.end() ? 0 : i->second;
    }
    Reader stream(int y) const {
        const Data& d = input[y];
        return {d.data(), d.data() + d.size()};
    }

    // Fold the tree upward. Each segment has one fewer White hit available
    // if the chosen group touches it. Squares omitted from the reply list
    // must already be occupied.
    Entry record(Reader& in, const Board& b, int depth) {
        require(depth < 16, "input beyond the 33-ply target");
        Entry e;
        e.begin = in.at;
        int x = in.cell(), n = in.get();
        require(n > 0 && !b.occ.has(x), "bad Black node");
        Board a = b.put(x);
        e.pre = Precondition(a, x);
        Cells rem = cells - a.occ;
        e.key = mix(x + n * 225);
        for (int i = 0; i < n; ++i) {
            int tag = in.get();
            if (tag == 0) {
                int q = in.cell(), code = in.get();
                code += 256 * in.get();
                e.pre.avoid.set(q);
                e.moves = std::max(e.moves, 2);
                rem = rem & square[q];
                e.key += mix(225 + code * 225 + q);
            } else {
                Cells mask = in.mask(tag);
                Entry sub = record(in, a, depth + 1);
                e.pre.add(sub.pre, mask);
                e.moves = std::max(e.moves, sub.moves + 1);
                e.cost += sub.cost;
                rem -= mask;
                e.key += mix(Hash{}(mask) + mix(sub.key));
            }
        }
        e.pre.need |= rem;
        e.end = in.at;
        e.key = mix(e.key);
        if (book.size() < maxEntries && seen.insert(mix(e.key + Hash{}(b.occ))).second) {
            int& slot = head[b.occ];
            e.next = slot;
            slot = int(book.size());
            book.push_back(e);
        }
        return e;
    }

    // Consider one Black action, keeping the existing subtrees as candidates
    // and adding continuations from all roots with the same Black stones.
    Plan cover(const Board& a, const White& w, int x, int budgetLeft, int limit,
               const vector<Plan>& local) const {
        if ((w.upper.four - a.one) || !(cells - a.occ - w.upper.occ)) return {};
        Plan out(a, x);
        Cells remaining = cells - a.occ - w.fixed;
        Cells old = w.fixed;
        Cells tips = spread(a.four) - a.occ - w.upper.occ;
        while (tips && remaining) {
            int q = tips.first();
            out.threat(a, q);
            remaining = remaining & square[q];
            old = old & square[q];
            tips -= square[q];
        }
        if (!remaining) return out;
        if (budgetLeft <= 2 || limit <= 2) return {};

        vector<Offer> options;
        Cells covered;
        auto offer = [&](const Precondition& pre, int cost, int moves,
                         const Plan* plan, const Entry* saved) {
            if (moves >= budgetLeft || cost >= limit - 1) return;
            Cells m = w.replies(pre);
            if (!(m & remaining)) return;
            options.push_back({m, cost, plan, saved});
            covered |= m;
        };
        for (const Plan& p : local) offer(p.pre, p.cost, p.moves, &p, nullptr);
        for (int i = first(a.occ); i; i = book[i].next) {
            const Entry& e = book[i];
            offer(e.pre, e.cost, e.moves, nullptr, &e);
        }
        if (remaining - covered) return {};

        // Maximize newly covered cells per node. Compare ratios exactly.
        // Including compatible occupied cells weakens the assumptions needed
        // to reuse this plan at another occurrence of the same Black stones.
        while (remaining) {
            const Offer* best = nullptr;
            int gain = 0;
            for (const Offer& p : options) {
                int n = (remaining & p.mask).count();
                if (n && (!best || std::int64_t(n) * best->cost > std::int64_t(gain) * p.cost)) {
                    best = &p;
                    gain = n;
                }
            }
            if (!best || out.cost + best->cost >= limit) return {};
            Cells group = (remaining | old) & best->mask;
            best->use(out, group);
            old -= group;
            remaining -= group;
        }
        out.pre.need |= old;
        return out;
    }

    Plan improve(Reader& in, const Board& b, const White& w, int moves) const {
        int x = in.cell(), n = in.get();
        Board a = b.put(x);
        vector<Plan> local;
        for (int i = 0; i < n; ++i) {
            int tag = in.get();
            if (tag == 0) { in.cell(); in.get(); in.get(); continue; }
            Cells mask = in.mask(tag) - a.occ - w.fixed;
            if (mask) local.push_back(improve(in, a, w.reply(mask), moves - 1));
            else in.skip();
        }
        Plan best = cover(a, w, x, moves, 1 << 30, local);
        require(bool(best), "failed to reconstruct original cover");
        if (best.cost == 1) return best;
        const Entry* cheaper = nullptr;
        int limit = best.cost;
        Cells alternatives;
        for (int i = first(b.occ); i; i = book[i].next) {
            const Entry& e = book[i];
            alternatives.set(*e.begin);
            if (e.moves <= moves && e.cost < limit && w.permits(e.pre)) {
                cheaper = &e;
                limit = e.cost;
            }
        }
        if (cheaper) best = cheaper->copy();
        alternatives -= w.upper.occ | square[x];
        alternatives.each([&](int q) {
            if (best.cost <= 2) return;
            Plan p = cover(b.put(q), w, q, moves, best.cost, {});
            if (p && p.cost < best.cost) best = std::move(p);
        });
        require(w.permits(best.pre) && best.moves <= moves, "invalid replacement");
        return best;
    }

public:
    void run(const fs::path& source, const fs::path& target) {
        book.reserve(maxEntries);
        book.emplace_back();
        head.reserve(410000);
        seen.reserve(maxEntries);
        Board start = Board{}.put(112);
        int before = 0, after = 0;
        for (int r = 1; r <= 7; ++r) for (int c = 0; c <= r; ++c) {
            int y = 112 + 15 * r + c;
            std::ifstream file(source / (std::to_string(y) + ".bin"),
                               std::ios::binary | std::ios::ate);
            require(bool(file), "cannot read input tree");
            auto size = file.tellg();
            require(size > 0 && size < (1 << 28), "invalid input length");
            input[y].resize(size_t(size));
            file.seekg(0);
            file.read(reinterpret_cast<char*>(input[y].data()), size);
            require(bool(file), "short input tree");
            Reader in = stream(y);
            Entry root = record(in, start, 1);
            require(in.at == in.end && root.moves <= 16 && White{square[y], Board{}.put(y)}.permits(root.pre),
                    "bad input root");
            budget[y] = root.moves;
            before += root.cost;
        }
        seen.clear();
        fs::create_directories(target);
        for (int y = 0; y < 225; ++y) if (budget[y]) {
            Reader in = stream(y);
            White w{square[y], Board{}.put(y)};
            Plan root = improve(in, start, w, budget[y]);
            require(in.at == in.end && root.moves <= budget[y] && w.permits(root.pre),
                    "bad result root");
            std::ofstream file(target / (std::to_string(y) + ".bin"), std::ios::binary);
            file.write(reinterpret_cast<const char*>(root.buf.data()), root.buf.size());
            file.close();
            require(bool(file), "cannot write output tree");
            after += root.cost;
            std::printf("W%d  %d nodes  %d plies\n", y, root.cost, 2 * root.moves + 1);
            std::fflush(stdout);
        }
        std::printf("%d -> %d nodes\n", before, after);
    }
};
} // namespace replay

int main(int argc, char** argv) try {
    if (argc != 4) throw std::runtime_error("usage: factor INPUT OUTPUT PASSES");
    const int passes = std::stoi(argv[3]);
    replay::require(passes > 0, "need at least one pass");
    namespace fs = std::filesystem;
    const fs::path source(argv[1]), target(argv[2]);
    replay::require(fs::weakly_canonical(source) != fs::weakly_canonical(target),
                    "the source directory must be distinct from the output directory");
    replay::geometry();
    for (int i = 0; i < passes; ++i)
        replay::Factor{}.run(i == 0 ? source : target, target);
    return 0;
} catch (const std::exception& ex) {
    std::fprintf(stderr, "%s\n", ex.what());
    return 1;
}

