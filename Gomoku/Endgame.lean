import Gomoku.Ending

/-!
Final response tree after the eighteenth stone. The four directions
are numbered as in Game.lean. A single or grouped branch in a Plan
finishes on time. Only the explicit children of Ending.move can use
the extra move. This file supplies data, checked in Openings/I9.lean.
-/

namespace Gomoku.Slant

private def afterJ5G4H10 : Ending :=
  .move 114 (some (.threat 115 111))
    [(115, .move 159 (some (.threat 160 156))
               [(160, .move 144 (some (.threat 129 549))
                          [(129, .last 130 (.join (.threat 116 341) (.threat 186 355)))])])]

private def afterJ5G4K7 : Ending :=
  .move 114 (some (.threat 115 111))
    [(115, .move 159 (some (.threat 160 156))
               [(160, .move 144 (some (.threat 129 549))
                          [(129, .last 130 (.join (.threat 116 341) (.threat 186 355)))])])]

private def afterJ5G4K6 : Ending :=
  .move 114 (some (.threat 115 111))
    [(115, .move 159 (some (.threat 160 156))
               [(160, .move 144 (some (.threat 129 549))
                          [(129, .last 130 (.join (.threat 116 341) (.threat 186 355)))])])]

private def afterJ5G4H3 : Ending :=
  .move 114 (some (.threat 115 111))
    [(115, .move 159 (some (.threat 160 156))
               [(160, .move 144 (some (.threat 129 549))
                          [(129, .last 130 (.join (.threat 116 341) (.threat 186 355)))])])]

private def afterJ5G4L7 : Ending :=
  .move 114 (some (.threat 115 111))
    [(115, .move 159 (some (.threat 160 156))
               [(160, .move 144 (some (.threat 129 549))
                          [(129, .last 130 (.join (.threat 116 341) (.threat 186 355)))])])]

private def afterJ5G4G11 : Ending :=
  .move 114 (some (.threat 115 111))
    [(115, .move 159 (some (.threat 160 156))
               [(160, .move 144 (some (.threat 129 549))
                          [(129, .last 130 (.join (.threat 116 341) (.threat 186 355)))])])]

private def afterJ5G4F5 : Ending :=
  .move 124 (some (.join
                     (.group 0x1ffffffff6fff6fff0fff4fff0ffc6ff7bfffffffffffffffffffffff 140
                        (.join (.threat 108 783) (.threat 188 799)))
                     (.group 0x100000000000100000001000000000000000000000000000 109
                        (.join (.threat 93 768) (.single 93 79 (.join (.threat 64 514) (.threat 139 529)))))))
    [(175, .move 191 (some (.group 0x1ffffffff6fffefff8fffcfff8ffc6ff7bfffffffffffffffffffffff 140
                                (.join (.threat 108 783) (.threat 188 799))))
               [(140, .move 109 (some (.threat 93 768))
                          [(93, .last 79 (.join (.threat 64 514) (.threat 139 529)))]),
                (108, .move 109 (some (.threat 93 768))
                          [(93, .last 79 (.join (.threat 64 514) (.threat 139 529)))]),
                (188, .move 109 (some (.threat 93 768))
                          [(93, .last 79 (.join (.threat 64 514) (.threat 139 529)))])]),
     (191, .move 175 (some (.group 0x1ffffffffefff6fff8fffcfff8ffc6ff7bfffffffffffffffffffffff 140
                                (.join (.threat 108 783) (.threat 188 799))))
               [(140, .move 109 (some (.threat 93 768))
                          [(93, .last 79 (.join (.threat 64 514) (.threat 139 529)))]),
                (108, .move 109 (some (.threat 93 768))
                          [(93, .last 79 (.join (.threat 64 514) (.threat 139 529)))]),
                (188, .move 109 (some (.threat 93 768))
                          [(93, .last 79 (.join (.threat 64 514) (.threat 139 529)))])])]

private def afterJ5G4E7 : Ending :=
  .move 124 (some (.join
                     (.group 0x1ffffffffefffefff8fffcff00ffc6ff7bfffffffffffffffffffffff 140
                        (.join (.threat 108 783) (.threat 188 799)))
                     (.group 0x100000000000100000001000000000000000000000000000 109
                        (.join (.threat 93 768) (.single 93 79 (.join (.threat 64 514) (.threat 139 529)))))))
    [(131, .move 129 (some (.group 0x1ffffffffefffefff8fffcffd8ffc6ff7bfffffffffffffffffffffff 140
                                (.join (.threat 108 783) (.threat 188 799))))
               [(140, .move 109 (some (.threat 93 768))
                          [(93, .last 79 (.join (.threat 64 514) (.threat 139 529)))]),
                (108, .move 109 (some (.threat 93 768))
                          [(93, .last 79 (.join (.threat 64 514) (.threat 139 529)))]),
                (188, .move 109 (some (.threat 93 768))
                          [(93, .last 79 (.join (.threat 64 514) (.threat 139 529)))])]),
     (129, .move 131 (some (.group 0x1ffffffffefffefff8fffcff78ffc6ff7bfffffffffffffffffffffff 140
                                (.join (.threat 108 783) (.threat 188 799))))
               [(140, .move 109 (some (.threat 93 768))
                          [(93, .last 79 (.join (.threat 64 514) (.threat 139 529)))]),
                (108, .move 109 (some (.threat 93 768))
                          [(93, .last 79 (.join (.threat 64 514) (.threat 139 529)))]),
                (188, .move 109 (some (.threat 93 768))
                          [(93, .last 79 (.join (.threat 64 514) (.threat 139 529)))])])]

private def afterJ5G4J12 : Ending :=
  .move 114 (some (.threat 115 111))
    [(115, .move 159 (some (.threat 160 156))
               [(160, .move 144 (some (.threat 129 549))
                          [(129, .last 130 (.join (.threat 116 341) (.threat 186 355)))])])]

private def afterJ5G4J11 : Ending :=
  .move 114 (some (.threat 115 111))
    [(115, .move 159 (some (.threat 160 156))
               [(160, .move 144 (some (.threat 129 549))
                          [(129, .last 130 (.join (.threat 116 341) (.threat 186 355)))])])]

private def afterJ5G4F12 : Ending :=
  .move 114 (some (.threat 115 111))
    [(115, .move 159 (some (.threat 160 156))
               [(160, .move 144 (some (.threat 129 549))
                          [(129, .last 130 (.join (.threat 116 341) (.threat 186 355)))])])]

private def afterJ5G4J10 : Ending :=
  .move 114 (some (.threat 115 111))
    [(115, .move 159 (some (.threat 160 156))
               [(160, .move 144 (some (.threat 129 549))
                          [(129, .last 130 (.join (.threat 116 341) (.threat 186 355)))])])]

private def afterJ5G4G2 : Ending :=
  .move 114 (some (.threat 115 111))
    [(115, .move 159 (some (.threat 160 156))
               [(160, .move 144 (some (.threat 129 549))
                          [(129, .last 130 (.join (.threat 116 341) (.threat 186 355)))])])]

private def afterJ5G4F7 : Ending :=
  .move 124 (some (.join
                     (.group 0x1f7fff7ff63ff67ff07fe47f907e427d63f7affedffbbffffffffffff 130
                        (.join
                           (.group 0x1ffffffffefffefff8fffcffb8ffc6ff7bfffffffffffffffffffffff 140
                              (.join (.threat 108 783) (.threat 188 799)))
                           (.group 0x100000000000100000001000000000000000000000000000 144
                              (.join (.threat 116 341) (.threat 186 355)))))
                     (.join
                        (.group 0x80008008c0088008801880008184821808500120044000000000000 140
                           (.join (.threat 108 783) (.threat 188 799)))
                        (.group 0x100000000000100000001000000000000000000000000000 109
                           (.join
                              (.threat 93 768)
                              (.single 93 79 (.join (.threat 64 514) (.threat 139 529))))))))
    [(130, .move 131 (some (.group 0x1ffffffffefffefff8fffcff78ffc6ff7bfffffffffffffffffffffff 140
                                (.join (.threat 108 783) (.threat 188 799))))
               [(140, .move 109 (some (.threat 93 768))
                          [(93, .last 79 (.join (.threat 64 514) (.threat 139 529)))]),
                (108, .move 109 (some (.threat 93 768))
                          [(93, .last 79 (.join (.threat 64 514) (.threat 139 529)))]),
                (188, .move 109 (some (.threat 93 768))
                          [(93, .last 79 (.join (.threat 64 514) (.threat 139 529)))])])]

private def afterJ5G4F1 : Ending :=
  .move 114 (some (.threat 115 111))
    [(115, .move 159 (some (.threat 160 156))
               [(160, .move 144 (some (.threat 129 549))
                          [(129, .last 130 (.join (.threat 116 341) (.threat 186 355)))])])]

private def afterJ5G4 : Ending :=
  .move 172 (some (.join
                     (.join
                        (.group 0x1f7fff7ff67ff67ff03ff47f007fc07f61ffa7fecffbbffffffffffff 109
                           (.join
                              (.threat 93 768)
                              (.single 93 124
                                 (.join
                                    (.group 0x1ffffffffffffefff8fffd7ff8ffc5ff7bfff7ffeffffffffffffffff 79
                                       (.join (.threat 64 514) (.threat 139 529)))
                                    (.join
                                       (.single 64 139 (.join (.threat 79 529) (.threat 154 544)))
                                       (.group 0x80000000000000080000000000000000000 140
                                          (.join (.threat 108 783) (.threat 188 799))))))))
                        (.group 0x100000000400100900003000200080010000000000000000 114
                           (.join
                              (.threat 115 111)
                              (.single 115 144
                                 (.join
                                    (.group 0x1ffffffffffffefff0ffedffd9ff87ff7bfefffffffffffffffffffff 129
                                       (.join (.threat 84 534) (.threat 159 549)))
                                    (.group 0x8000000200000000001000000000000000000000 130
                                       (.join (.threat 116 341) (.threat 186 355))))))))
                     (.join
                        (.group 0x800080000000800000000000000000000000000000000000 159
                           (.join
                              (.threat 160 156)
                              (.single 160 144
                                 (.join
                                    (.group 0x1ffffffffffffefff0ffedffd9ff07ff7bfffffffffffffffffffffff 114
                                       (.join (.threat 115 111) (.threat 129 549)))
                                    (.group 0x2000c0000000000000000000000000000 130
                                       (.join (.threat 116 341) (.threat 186 355)))))))
                        (.single 107 124
                           (.join
                              (.join
                                 (.group 0x1ffffffffefffe7ff87ffc7ff87fc67f7bfffffffffffffffffffffff 140
                                    (.join (.threat 108 783) (.threat 188 799)))
                                 (.group 0x100000000000100000001000000000000000000000000000 109
                                    (.join
                                       (.threat 93 768)
                                       (.single 93 79 (.join (.threat 64 514) (.threat 139 529))))))
                              (.join
                                 (.single 123 139
                                    (.join
                                       (.join
                                          (.group 0x1ffffffffffffefff8fffd7ff8ffc5ff79fff7fffffffffffffffffff 109
                                             (.join (.threat 79 529) (.threat 93 768)))
                                          (.single 79 109 (.join (.threat 93 768) (.threat 154 544))))
                                       (.join
                                          (.single 93 109 (.join (.threat 79 529) (.threat 154 544)))
                                          (.single 109 140 (.join (.threat 108 783) (.threat 188 799))))))
                                 (.group 0x8000800080000000800000000000000000000000000 123
                                    (.join
                                       (.threat 122 122)
                                       (.single 122 140 (.join (.threat 108 783) (.threat 188 799)))))))))))
    [(82, afterJ5G4H10),
     (124, afterJ5G4K7),
     (139, afterJ5G4K6),
     (187, afterJ5G4H3),
     (123, afterJ5G4L7),
     (68, afterJ5G4G11),
     (159, afterJ5G4F5),
     (130, afterJ5G4E7),
     (50, afterJ5G4J12),
     (65, afterJ5G4J11),
     (54, afterJ5G4F12),
     (80, afterJ5G4J10),
     (203, afterJ5G4G2),
     (129, afterJ5G4F7),
     (219, afterJ5G4F1)]

private def afterJ5 : Ending :=
  .move 125 (some (.join
                     (.group 0x1ffffffffffffdfff8fffdfff9ffc5ff79fffffffffffffffffffffff 109
                        (.join (.threat 93 768) (.threat 173 784)))
                     (.group 0x2000200000000000000000000000 159
                        (.join
                           (.threat 160 156)
                           (.single 160 131
                              (.join
                                 (.group 0x1ffffffffffffffff0ff7dff79ff07ff7bff7fff7ffffffffffffffff 115
                                    (.join
                                       (.threat 114 111)
                                       (.single 114 83 (.join (.threat 67 742) (.threat 147 758)))))
                                 (.join
                                    (.single 67 115
                                       (.join
                                          (.threat 114 111)
                                          (.single 114 147 (.join (.threat 83 758) (.threat 163 774)))))
                                    (.group 0x80000000c0000000800000000000000000000 173
                                       (.join
                                          (.threat 189 800)
                                          (.single 189 145 (.join (.threat 117 342) (.threat 187 356))))))))))))
    [(173, afterJ5G4)]

private def afterF5E4J7 : Ending :=
  .move 154 (some (.threat 155 154))
    [(155, .move 140 (some (.threat 168 337))
               [(168, .move 124 (some (.threat 139 544))
                          [(139, .last 108 (.join (.threat 92 767) (.threat 172 783)))])])]

private def afterF5E4G4 : Ending :=
  .move 154 (some (.threat 155 154))
    [(155, .move 124 (some (.threat 139 544))
               [(139, .move 140 (some (.threat 168 337))
                          [(168, .last 108 (.join (.threat 92 767) (.threat 172 783)))])])]

private def afterF5E4 : Ending :=
  .move 191 (some (.join
                     (.group 0x1ffffffff7fffdfff8fffdfff9ffc5ff79fffffffffffffffffffffff 125
                        (.join (.threat 93 768) (.threat 173 784)))
                     (.single 93 124
                        (.join
                           (.join
                              (.group 0x1ffffffff7fffffff8fffd7ffaffc5ff7bfff7ffeffffffffffffffff 79
                                 (.join (.threat 64 514) (.threat 139 529)))
                              (.single 64 139 (.join (.threat 79 529) (.threat 154 544))))
                           (.join
                              (.single 79 154 (.join (.threat 139 544) (.threat 155 154)))
                              (.single 139 140
                                 (.join
                                    (.group 0x1ffffffff7fffefff8fffcfffaffc4ff7afffffffffffffffffffffff 108
                                       (.join (.threat 92 767) (.threat 172 783)))
                                    (.group 0x10000000000000001000100000000000000000000000 154
                                       (.join (.threat 155 154) (.threat 168 337))))))))))
    [(125, afterF5E4J7),
     (173, afterF5E4G4)]

private def afterF5D3J7 : Ending :=
  .move 154 (some (.threat 155 154))
    [(155, .move 140 (some (.threat 168 337))
               [(168, .move 124 (some (.threat 139 544))
                          [(139, .last 108 (.join (.threat 92 767) (.threat 172 783)))])])]

private def afterF5D3 : Ending :=
  .move 175 (some (.join
                     (.group 0x1ffffffffffff5fff8fffdfff9ffc5ff79fffffffffffffffffffffff 125
                        (.join (.threat 93 768) (.threat 173 784)))
                     (.group 0x20000000000000000000200000000000000000000000 124
                        (.join
                           (.join
                              (.group 0x1ffffffffffff7fff8fffd7ffaffc5ff7bfff7ffeffffffffffffffff 79
                                 (.join (.threat 64 514) (.threat 139 529)))
                              (.single 64 139 (.join (.threat 79 529) (.threat 154 544))))
                           (.join
                              (.single 79 154 (.join (.threat 139 544) (.threat 155 154)))
                              (.single 139 140
                                 (.join
                                    (.group 0x1ffffffffffff6fff8fffcfffaffc4ff7afffffffffffffffffffffff 108
                                       (.join (.threat 92 767) (.threat 172 783)))
                                    (.group 0x10000000000000001000100000000000000000000000 154
                                       (.join (.threat 155 154) (.threat 168 337))))))))))
    [(125, afterF5D3J7)]

private def afterF5 : Ending :=
  .move 109 (some (.join
                     (.group 0x1ffffffff7fff5fff0fff5fff1ffc5ff79fffffffffffffffffffffff 125
                        (.join (.threat 93 768) (.threat 173 784)))
                     (.group 0x20000000000020000000200000000000000000000000 154
                        (.join
                           (.threat 155 154)
                           (.single 155 140
                              (.join
                                 (.threat 168 337)
                                 (.single 168 124
                                    (.join
                                       (.threat 139 544)
                                       (.single 139 108 (.join (.threat 92 767) (.threat 172 783)))))))))))
    [(175, afterF5E4),
     (191, afterF5D3)]

def ending : Ending :=
  .move 157 (some (.join
                     (.group 0x1ffffffffffffffff03ffdfffbffc7ff7bfffffffffffffffffffffff 155
                        (.join (.threat 154 154) (.threat 159 155)))
                     (.single 154 159 (.join (.threat 155 155) (.threat 160 156)))))
    [(155, afterJ5),
     (159, afterF5)]

theorem ending_count : Ending.count 7 ending = 30 := by decide +kernel


/-!
Ply-35 variant (relaxed deadline for exception lines: Wins 3 at n = 1).
Only two branches of `afterJ5G4` change:
- `W: 130 (K9)`: drops from 6 exceptions to 1 exception (`afterJ5G4E7_35`).
- `W: 129 (J9)`: drops from 3 exceptions to 2 exceptions (`afterJ5G4F7_35`).
Total per diagonal drops from 30 to 24 (96 total across the 4 diagonals).
-/

private def leafE9_35 (mask : Nat) : Ending :=
  .last 124 (.join
               (.group mask 79 (.join (.threat 64 514) (.threat 139 529)))
               (.join
                  (.single 64 139 (.join (.threat 79 529) (.threat 154 544)))
                  (.join
                     (.single 79 140 (.join (.threat 108 783) (.threat 188 799)))
                     (.single 139 140 (.join (.threat 108 783) (.threat 188 799))))))

private def afterJ5G4E7_35 : Ending :=
  .move 114 (some (.threat 115 111))
    [(115, .move 129 (some (.join
                              (.group 0x1ffffffffffffc7ff87fe5ff81ff03ff03fefffdfffffffffffffffff 84
                                 (.join (.threat 69 519) (.threat 144 534)))
                              (.join
                                 (.single 69 144 (.join (.threat 84 534) (.threat 159 549)))
                                 (.single 84 159 (.join (.threat 144 549) (.threat 160 156))))))
               [(144, .move 109 (some (.threat 93 768))
                          [(93, leafE9_35 0x1ffffffffffffc7ff87fe57f80ff01ff01fff7ffeffffffffffffffff)])])]

private def afterJ5G4F7_35 : Ending :=
  .move 115 (some (.threat 114 111))
    [(114, .move 131 (some (.join
                              (.group 0x1ffffffffffffc7ff87f75ff41ff03ff03ff7fff7ffffffffffffffff 83
                                 (.join (.threat 67 742) (.threat 147 758)))
                              (.single 67 147 (.join (.threat 83 758) (.threat 163 774)))))
               [(83, .move 109 (some (.threat 93 768))
                         [(93, leafE9_35 0x1ffffffffffffc7ff87ff57f40ff01ff01ff77ffeffffffffffffffff)]),
                (147, .move 109 (some (.threat 93 768))
                          [(93, leafE9_35 0x1ffffffffffffc7ff87f757f40ff01ff01fff7ffeffffffffffffffff)])])]

private def afterJ5G4_35 : Ending :=
  match afterJ5G4 with
  | .move x a _ =>
    .move x a
      [(82, afterJ5G4H10),
       (124, afterJ5G4K7),
       (139, afterJ5G4K6),
       (187, afterJ5G4H3),
       (123, afterJ5G4L7),
       (68, afterJ5G4G11),
       (159, afterJ5G4F5),
       (130, afterJ5G4E7_35),
       (50, afterJ5G4J12),
       (65, afterJ5G4J11),
       (54, afterJ5G4F12),
       (80, afterJ5G4J10),
       (203, afterJ5G4G2),
       (129, afterJ5G4F7_35),
       (219, afterJ5G4F1)]
  | other => other

private def afterJ5_35 : Ending :=
  match afterJ5 with
  | .move x a _ => .move x a [(173, afterJ5G4_35)]
  | other => other

def ending35 : Ending :=
  match ending with
  | .move x a _ => .move x a [(155, afterJ5_35), (159, afterF5)]
  | other => other

theorem ending35_count : Ending.count 7 ending35 = 24 := by decide +kernel

end Gomoku.Slant
