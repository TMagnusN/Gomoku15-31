import Gomoku.Replay

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

namespace Gomoku

-- The budget counts remaining Black moves after the first White stone.
replay_gomoku win202 202 11 "data/202.bin" 1152
replay_gomoku win203 203 11 "data/203.bin" 1152
replay_gomoku win204 204 11 "data/204.bin" 1152
replay_gomoku win205 205 11 "data/205.bin" 1152
replay_gomoku win206 206 11 "data/206.bin" 1152
replay_gomoku win207 207 11 "data/207.bin" 1152
replay_gomoku win208 208 10 "data/208.bin" 1152

end Gomoku
