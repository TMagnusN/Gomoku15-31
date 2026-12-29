# Original 33-ply baseline generator

These optional tools reproduce the original baseline, including the 34 unchanged opening files. The new diagonal response tables and final subtree are supplied directly in this project. Running the baseline generator does not regenerate those replacements. Use a separate output directory.

Start with a fresh working directory containing the files in this folder. The source is the 33,105,759-byte proof archive on [UnknownGlyph's v1.1.0 GitHub release](https://github.com/UnknownGlyph/gomoku15-exact-bounds/releases/tag/v1.1.0). Save it as `short.tgz`. Its [MIT licence](../data/LICENSE) accompanies the derived data. The extractor checks SHA-256 `7cd81deec98255c76ecf22c79fccf36ebccf5b26a368350bcbcebbad3cb6a4b2`.

Use Python 3.13 or later and a C++20 compiler. The following commands work in a POSIX shell. On Windows use the corresponding executable names, for example `.\build_strategy.exe`.

```sh
python extract.py short.tgz moves
g++ -std=c++20 -O3 convert.cpp -o build_strategy
./build_strategy initial moves
g++ -std=c++20 -O3 factor.cpp -o factor
./factor initial result 1
python audit.py result moves/deadlines.json
```

* `extract.py` reads each class from the archive, rotates coordinates by 180 degrees and keeps the candidate moves.
* `convert.cpp` reconstructs forced continuations and groups replies with a common strategy. The initial output contains 4,457,601 Black nodes.
* `factor.cpp` reuses compatible continuations after different move orders. One pass reduces the total to 2,727,255 nodes while preserving the time limits.
* `audit.py` is a separate diagnostic. The logical validation takes place in the Lean kernel. [File hashes](../verification/strategy.sha256) identify the exact bytes used in this build.

## File format

Number cells from zero in row-major order. Each file `y.bin` begins on the Black turn after Black 112 and White y. The representatives have y = 112 + 15r + c with 1 ≤ r ≤ 7 and 0 ≤ c ≤ r.

A node contains one byte for Black's move and one byte for the number of response branches. Each branch starts with a tag byte.

| Tag | Remaining bytes | Meaning |
| --- | --- | --- |
| 0 | Cell q, little-endian 16-bit window number | Every White reply except q leaves Black a win at q. |
| 1 | White cell y, child node | White plays y. |
| 2 | 29-byte little-endian cell mask, child node | White plays one cell in the mask. |

Window number 225d + p encodes initial cell p and direction d in the order right, down-left, down and down-right. The final winning move counts toward the deadline.
