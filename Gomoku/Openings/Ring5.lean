import Gomoku.Replay

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

namespace Gomoku

-- The budget counts remaining Black moves after the first White stone.
replay_gomoku win187 187 12 "data/187.bin" 1152
replay_gomoku win188 188 12 "data/188.bin" 1152
replay_gomoku win189 189 12 "data/189.bin" 1152
replay_gomoku win190 190 12 "data/190.bin" 1152
replay_gomoku win191 191 12 "data/191.bin" 1152
replay_gomoku win192 192 11 "data/192.bin" 1152

end Gomoku
