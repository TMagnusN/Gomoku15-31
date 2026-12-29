import Gomoku.Replay

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

namespace Gomoku

-- The budget counts remaining Black moves after the first White stone.
replay_gomoku win157 157 15 "data/157.bin" 1152
replay_gomoku win158 158 15 "data/158.bin" 1152
replay_gomoku win159 159 15 "data/159.bin" 1152
replay_gomoku win160 160 12 "data/160.bin" 1152

end Gomoku
