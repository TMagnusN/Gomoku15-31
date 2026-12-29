import Gomoku.Replay

/-!
The path to each White turn is in row-major order, after a half-turn
to the canonical representative. Each table covers the side replies
at one Black stone. The bound counts subsequent Black stones.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

namespace Gomoku.Slant

replay_replies answers03 14 [112, 128, 126] "data/slant/03.bin" 1152
replay_replies answers05 13 [112, 128, 126, 98, 141] "data/slant/05.bin" 1152
replay_replies answers07 12 [112, 128, 126, 98, 141, 143, 158] "data/slant/07.bin" 1152
replay_replies answers09 11 [112, 128, 126, 98, 141, 143, 158, 97, 113] "data/slant/09.bin" 1152
replay_replies answers11 10 [112, 128, 126, 98, 141, 143, 158, 97, 113, 95, 99] "data/slant/11.bin" 1152
replay_replies answers13 9 [112, 128, 126, 98, 141, 143, 158, 97, 113, 95, 99, 127, 111] "data/slant/13.bin" 1152
replay_replies answers15 8 [112, 128, 126, 98, 141, 143, 158, 97, 113, 95, 99, 127, 111, 96, 94] "data/slant/15.bin" 1152
replay_replies answers17 7 [112, 128, 126, 98, 141, 143, 158, 97, 113, 95, 99, 127, 111, 96, 94, 110, 156] "data/slant/17.bin" 1152
replay_replies answers07b 12 [112, 128, 126, 98, 141, 143, 113] "data/slant/07b.bin" 1152

end Gomoku.Slant
