import Gomoku.Replay

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

namespace Gomoku

-- The budget counts remaining Black moves after the first White stone.
replay_gomoku win172 172 13 "data/172.bin" 1152
replay_gomoku win173 173 12 "data/173.bin" 1152
replay_gomoku win174 174 13 "data/174.bin" 1152
replay_gomoku win175 175 13 "data/175.bin" 1152
replay_gomoku win176 176 12 "data/176.bin" 1152

end Gomoku
