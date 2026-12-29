import Gomoku.Replay

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

namespace Gomoku

-- The budget counts remaining Black moves after the first White stone.
replay_gomoku win217 217 11 "data/217.bin" 1152
replay_gomoku win218 218 11 "data/218.bin" 1152
replay_gomoku win219 219 11 "data/219.bin" 1152
replay_gomoku win220 220 11 "data/220.bin" 1152
replay_gomoku win221 221 11 "data/221.bin" 1152
replay_gomoku win222 222 11 "data/222.bin" 1152
replay_gomoku win223 223 10 "data/223.bin" 1152
replay_gomoku win224 224 10 "data/224.bin" 1152

end Gomoku
