"""Optional forward diagnostic for the converted row-major strategies."""
import json
from pathlib import Path
import sys
import time

ALL = (1 << 225) - 1
LINES = {}
AT = [0] * 232
for r in range(15):
    for c in range(15):
        for j, (dr, dc) in enumerate(((0, 1), (1, -1), (1, 0), (1, 1))):
            if r + 4*dr >= 15 or not 0 <= c + 4*dc < 15:
                continue
            x = 15*r + c
            cells = [x + i*(15*dr + dc) for i in range(5)]
            LINES[x + 225*j] = sum(1 << z for z in cells)
            for z in cells:
                AT[z] |= 1 << (len(LINES)-1)
assert len(LINES) == 572

# Table per byte of a group mask. Entry j lists all windows hit by the
# subset encoded in the eight bits of j at the corresponding byte offset.
TABLE = []
for i in range(0, 232, 8):
    table = [0]
    for z in range(i, i + 8):
        table.extend([value | AT[z] for value in table])
    TABLE.append(table)


def scan(y, data, cap):
    idx = total = 0

    def node(b, req, may, lo, mid, high, four, blocked, left):
        nonlocal idx, total
        total += 1
        x, n = data[idx], data[idx+1]
        idx += 2
        assert left >= 2 and x < 225 and n and not ((1 << x) & (b | may))
        b |= 1 << x
        assert (b | may) != ALL
        blocked |= AT[x]
        assert not (four & ~blocked)
        todo = ALL & ~(b | req)
        depth = 2
        for _ in range(n):
            tag = data[idx]
            idx += 1
            if tag == 0:
                q, a, z = data[idx:idx+3]
                idx += 3
                assert q < 225 and not ((b | may) >> q & 1)
                assert not (LINES[a + z * 256] & ~(b | (1 << q)))
                todo &= 1 << q
            else:
                if tag == 1:
                    u = data[idx]
                    assert u < 225
                    idx += 1
                    move = 1 << u
                    new = req | move
                    touch = AT[u]
                else:
                    assert tag == 2
                    raw = data[idx:idx+29]
                    assert len(raw) == 29
                    move = int.from_bytes(raw, "little")
                    idx += 29
                    assert 0 < move <= ALL
                    new = req
                    touch = 0
                    for table, byte in zip(TABLE, raw):
                        touch |= table[byte]
                todo &= ~move
                d = node(b, new, may | move, lo | touch, mid | (touch & lo),
                         high | (touch & mid), four | (touch & high), blocked, left - 1)
                depth = max(depth, 1 + d)
        assert not todo
        return depth

    depth = node(1 << 112, 1 << y, 1 << y, AT[y], 0, 0, 0, AT[112], cap)
    assert idx == len(data)
    return depth, total


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run this diagnostic with Python assertions enabled")
    start = time.monotonic()
    source = Path(sys.argv[1] if len(sys.argv) > 1 else "output")
    index = Path(sys.argv[2] if len(sys.argv) > 2 else "moves/deadlines.json")
    caps = json.loads(index.read_text(encoding="ascii"))
    openings = sorted(source.glob("*.bin"))
    expected = {112 + 15*r + c for r in range(1, 8) for c in range(r+1)}
    assert {int(path.stem) for path in openings} == expected == set(map(int, caps))
    count = 0
    for path in openings:
        assert caps[path.stem] <= 33
        cap = (caps[path.stem] - 1) // 2
        d, n = scan(int(path.stem), path.read_bytes(), cap)
        count += n
        print(path, 2*d + 1, n, count, round(time.monotonic()-start, 2), flush=True)
    print("OK", len(openings), "classes")
