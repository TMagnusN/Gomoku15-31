import Gomoku.Replay

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

namespace Gomoku

-- The budget counts remaining Black moves after the first White stone.
replay_gomoku win142 142 15 "data/142.bin" 1152
replay_gomoku win143 143 15 "data/143.bin" 1152
replay_gomoku win144 144 15 "data/144.bin" 1152

end Gomoku
