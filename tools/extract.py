"""Stream UnknownGlyph's MIT-licensed certificates into a compact move list.

Input SHA-256 7cd81deec98255c76ecf22c79fccf36ebccf5b26a368350bcbcebbad3cb6a4b2.
See https://github.com/UnknownGlyph/gomoku15-exact-bounds/releases/tag/v1.1.0.
Input is untrusted. No checker result from the upstream package is used.
"""

import argparse
import hashlib
import json
from pathlib import Path
import tarfile


CHECKSUM = "7cd81deec98255c76ecf22c79fccf36ebccf5b26a368350bcbcebbad3cb6a4b2"
# A half-turn places every first White reply in the canonical triangle.
CELL = {f"{chr(65 + x)}{y + 1}": 224 - (x + 15 * y)
        for x in range(15) for y in range(15)}


def encode(proof, buf):
    """Write a Black move plus its exceptions. Cell 225 marks a fallback."""
    tag = proof["t"]
    if tag not in ("A", "AT10", "A1"):
        raise ValueError(f"unexpected attack {tag!r}")
    buf.append(CELL[proof["m"]])
    if tag != "A":
        buf.append(0)
        return
    replies = proof["c"]
    tag = replies["t"]
    if tag in ("AD4", "A5"):
        buf.append(0)
    elif tag == "F1":
        buf.extend((1, CELL[replies["d"]]))
        encode(replies["c"], buf)
    else:
        if tag not in ("F2", "F3"):
            raise ValueError(f"unexpected response {tag!r}")
        buf.append(len(replies["ch"]) + int(tag == "F3"))
        if tag == "F3":
            buf.append(225)
            encode(replies["pass"], buf)
        for sq, child in replies["ch"].items():
            buf.append(CELL[sq])
            encode(child, buf)


def macro(node, leaves, buf):
    """Resolve a manifest against the already encoded leaf files."""
    tag = node["type"]
    if tag == "CERT_FILE":
        buf.extend(leaves[node["file"]])
    elif tag == "B_BRANCH":
        buf.append(CELL[node["b_move"]])
        macro(node["child"], leaves, buf)
    else:
        if tag != "M18_WHITE_TURN":
            raise ValueError(f"unexpected branch type {tag!r}")
        buf.extend((1 + len(node["children"]), 225))
        buf.extend(leaves[node["pass_cert"]])
        for sq, child in node["children"].items():
            buf.append(CELL[sq])
            macro(child, leaves, buf)


def extract(archive, target):
    if hashlib.sha256(archive.read_bytes()).hexdigest() != CHECKSUM:
        raise ValueError("input differs from the recorded v1.1.0 strategy archive")
    leaves = {}
    deadlines = {}
    target.mkdir(parents=True, exist_ok=True)

    def flush(proof):
        y, x = CELL[proof["w2"]], CELL[proof["b3"]]
        if not 0 <= y % 15 - 7 <= y // 15 - 7 <= 7 or y == 112 or y in deadlines:
            raise ValueError(f"bad opening {y}")
        deadlines[y] = proof["deadline_ply"]
        buf = bytearray([x])
        macro(proof["tree"], leaves, buf)
        out = target / f"{y}.moves"
        out.write_bytes(buf)
        print(out, proof["w2"], x, deadlines[y], len(leaves), (len(buf) + 1) // 3)
        leaves.clear()

    # Files are grouped by opening and the manifest can precede some leaves.
    current = None
    manifest = None
    with tarfile.open(archive, "r:gz", stream=True) as t:
        for f in t:
            if "/orbits/" not in f.name or not f.name.endswith(".json"):
                continue
            entry = f.name.split("/", 1)[1]
            orbit = entry.split("/")[1]
            if current != orbit:
                if manifest:
                    flush(manifest)
                current = orbit
                manifest = None
            proof = json.load(t.extractfile(f))
            buf = bytearray()
            if entry.endswith("manifest.json"):
                manifest = proof
            else:
                encode(proof["tree"], buf)
                leaves[entry] = buf
        if manifest:
            flush(manifest)
    if len(deadlines) != 35:
        raise ValueError("incomplete set of first replies")
    (target / "deadlines.json").write_text(
        json.dumps(deadlines, sort_keys=True, indent=2) + "\n", encoding="ascii")


if __name__ == "__main__":
    args = argparse.ArgumentParser()
    args.add_argument("archive", type=Path)
    args.add_argument("target", type=Path, nargs="?", default="moves")
    options = args.parse_args()
    extract(options.archive, options.target)
