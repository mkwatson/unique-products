/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S30`

Verified subtrees (`12` subtrees, kernel weight `432`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S30

open Depth1.CoverCheck

lemma sub_33 : checkTree
    ⟨-1000000, -750000, -250000, 0, 862500, 948750, -750000, -500000⟩
    (.split 0 (-875000)
      (.split 1 (-125000)
        (.split 3 (-625000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 2, 0)]))
        (.split 3 (-625000)
          (.leaf false [(8, 2, 0)])
          (.split 2 (905625) (.prune 1) (.leaf false [(8, 2, 0)]))))
      (.split 1 (-125000)
        (.split 3 (-625000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 2, 0)]))
        (.split 3 (-625000) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)]))))
    = true := by
  decide +kernel

lemma sub_121 : checkTree
    ⟨-875000, -750000, -625000, -500000, 1121250, 1207500, -250000, -125000⟩
    (.split 2 (1164375)
      (.split 0 (-812500)
        (.split 1 (-562500)
          (.split 3 (-187500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
          (.leaf false [(8, 0, 2)]))
        (.leaf false [(8, 0, 2)]))
      (.leaf false [(4, 2, 1), (8, 0, 2)]))
    = true := by
  decide +kernel

lemma sub_169 : checkTree
    ⟨-875000, -750000, -500000, -250000, 1293750, 1380000, -750000, -500000⟩
    (.split 1 (-375000)
      (.split 3 (-625000)
        (.split 2 (1336875)
          (.leaf false [])
          (.split 0 (-812500) (.leaf false []) (.leaf false [])))
        (.leaf false [(4, 2, 1)]))
      (.split 3 (-625000) (.leaf false [(14, 0, 2)]) (.leaf false [(4, 2, 1)])))
    = true := by
  decide +kernel

lemma sub_264 : checkTree
    ⟨-875000, -750000, -250000, 0, 1207500, 1293750, -250000, 0⟩
    (.split 1 (-125000)
      (.split 3 (-125000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 3 (-125000)
        (.split 2 (1250625)
          (.leaf false [(4, 2, 1), (8, 0, 2)])
          (.leaf false [(4, 2, 1), (8, 0, 2)]))
        (.leaf false [(4, 2, 1), (16, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_340 : checkTree
    ⟨-750000, -625000, -250000, 0, 862500, 948750, 0, 250000⟩
    (.split 1 (-125000)
      (.split 3 (125000) (.leaf false [(8, 0, 2)]) (.leaf false [(9, 0, 2)]))
      (.split 3 (125000)
        (.leaf false [(4, 2, 1), (8, 0, 2), (9, 0, 2)])
        (.leaf false [(9, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_365 : checkTree
    ⟨-1000000, -750000, -250000, 0, 862500, 1035000, 750000, 1000000⟩
    (.split 2 (948750)
      (.split 0 (-875000)
        (.split 1 (-125000)
          (.split 3 (875000) (.leaf false [(9, 2, 1)]) (.leaf false [(9, 1, 2)]))
          (.split 3 (875000) (.leaf false [(9, 1, 2)]) (.leaf false [(9, 1, 2)])))
        (.split 1 (-125000) (.leaf false [(9, 1, 2)]) (.leaf false [(9, 1, 2)])))
      (.split 0 (-875000)
        (.split 1 (-125000) (.leaf false [(9, 0, 1)]) (.leaf false [(9, 1, 2), (150, 2, 0)]))
        (.split 1 (-125000) (.leaf false [(9, 1, 2)]) (.leaf false [(9, 1, 2)]))))
    = true := by
  decide +kernel

lemma sub_489 : checkTree
    ⟨-500000, 0, -500000, 0, 1035000, 1380000, 0, 500000⟩
    (.split 2 (1207500)
      (.split 0 (-250000)
        (.split 1 (-250000)
          (.split 3 (250000)
            (.split 2 (1121250)
              (.split 0 (-375000)
                (.split 1 (-375000)
                  (.leaf false [(4, 2, 1), (8, 0, 2)])
                  (.split 3 (125000)
                    (.split 2 (1078125)
                      (.split 0 (-437500)
                        (.split 1 (-312500) (.prune 3) (.prune 3))
                        (.prune 3))
                      (.split 0 (-437500)
                        (.split 1 (-312500) (.prune 3) (.prune 2))
                        (.prune 2)))
                    (.split 2 (1078125)
                      (.split 0 (-437500)
                        (.split 1 (-312500) (.prune 3) (.prune 3))
                        (.prune 3))
                      (.split 0 (-437500)
                        (.split 1 (-312500) (.prune 3) (.prune 2))
                        (.prune 2)))))
                (.prune 3))
              (.split 0 (-375000)
                (.split 1 (-375000)
                  (.split 3 (125000) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 1, 2)]))
                  (.prune 2))
                (.prune 2)))
            (.split 2 (1121250)
              (.split 0 (-375000)
                (.split 1 (-375000)
                  (.leaf false [(4, 1, 2), (9, 0, 2)])
                  (.split 3 (375000)
                    (.split 2 (1078125)
                      (.split 0 (-437500)
                        (.split 1 (-312500) (.prune 3) (.prune 3))
                        (.prune 3))
                      (.split 0 (-437500)
                        (.split 1 (-312500) (.prune 3) (.prune 2))
                        (.prune 2)))
                    (.split 2 (1078125)
                      (.split 0 (-437500)
                        (.split 1 (-312500) (.prune 3) (.prune 3))
                        (.prune 3))
                      (.split 0 (-437500)
                        (.split 1 (-312500) (.prune 3) (.prune 2))
                        (.prune 2)))))
                (.prune 3))
              (.split 0 (-375000)
                (.split 1 (-375000) (.leaf false [(4, 1, 2)]) (.prune 2))
                (.prune 2))))
          (.prune 3))
        (.prune 2))
      (.prune 2))
    = true := by
  decide +kernel

lemma sub_506 : checkTree
    ⟨-625000, -500000, 0, 250000, 862500, 948750, -750000, -500000⟩
    (.split 1 (125000)
      (.split 3 (-625000)
        (.split 2 (905625)
          (.split 0 (-562500) (.leaf false [(8, 0, 2)]) (.prune 3))
          (.split 0 (-562500) (.leaf false [(8, 0, 2)]) (.prune 3)))
        (.split 2 (905625)
          (.split 0 (-562500) (.leaf false [(8, 0, 2)]) (.prune 3))
          (.split 0 (-562500) (.leaf false [(8, 0, 2)]) (.prune 3))))
      (.split 3 (-625000) (.leaf false [(8, 2, 0)]) (.leaf false [(4, 2, 1), (8, 2, 1)])))
    = true := by
  decide +kernel

lemma sub_537 : checkTree
    ⟨-625000, -500000, 0, 250000, 862500, 948750, -500000, -250000⟩
    (.split 1 (125000)
      (.split 3 (-375000)
        (.split 2 (905625)
          (.split 0 (-562500) (.leaf false [(8, 0, 2)]) (.prune 3))
          (.split 0 (-562500) (.leaf false [(4, 2, 1), (8, 0, 2)]) (.prune 3)))
        (.split 2 (905625)
          (.split 0 (-562500) (.leaf false [(4, 2, 1), (8, 0, 2)]) (.prune 3))
          (.split 0 (-562500) (.leaf false [(4, 2, 1), (8, 0, 2)]) (.prune 3))))
      (.split 3 (-375000)
        (.leaf false [(4, 2, 1), (8, 2, 1)])
        (.leaf false [(4, 0, 2), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_646 : checkTree
    ⟨-1000000, -875000, 125000, 250000, 1207500, 1250625, -500000, -375000⟩
    (.split 0 (-937500)
      (.split 1 (187500)
        (.split 3 (-437500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.split 3 (-437500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
      (.split 1 (187500)
        (.leaf false [(4, 2, 1), (8, 2, 1)])
        (.leaf false [(4, 0, 2), (8, 2, 1)])))
    = true := by
  decide +kernel

lemma sub_706 : checkTree
    ⟨-625000, -500000, 500000, 750000, 1035000, 1121250, -500000, -250000⟩
    (.split 1 (625000)
      (.split 3 (-375000) (.leaf false [(4, 0, 2), (8, 0, 2)]) (.leaf false [(4, 0, 2)]))
      (.leaf false [(4, 0, 2), (8, 0, 2)]))
    = true := by
  decide +kernel

lemma sub_745 : checkTree
    ⟨-750000, -500000, 250000, 500000, 690000, 862500, 500000, 1000000⟩
    (.split 3 (750000)
      (.split 2 (776250)
        (.split 0 (-625000)
          (.prune 1)
          (.split 1 (375000)
            (.split 3 (625000)
              (.split 2 (733125) (.prune 1) (.leaf false [(9, 1, 2)]))
              (.leaf false []))
            (.prune 1)))
        (.split 0 (-625000)
          (.split 1 (375000)
            (.split 3 (625000)
              (.split 2 (819375) (.leaf false [(9, 1, 2)]) (.leaf false [(9, 1, 2)]))
              (.leaf false []))
            (.split 3 (625000) (.leaf false [(9, 1, 2)]) (.leaf false [])))
          (.split 1 (375000) (.leaf false [(9, 1, 2)]) (.leaf false []))))
      (.split 2 (776250)
        (.split 0 (-625000) (.prune 1) (.split 1 (375000) (.leaf false []) (.prune 1)))
        (.split 0 (-625000) (.leaf false [(6, 2, 0)]) (.leaf false [(6, 2, 0)]))))
    = true := by
  decide +kernel

end Depth1.Cover.S30
end
