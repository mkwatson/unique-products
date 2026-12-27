/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S02`

Verified subtrees (`12` subtrees, kernel weight `432`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S02

open Depth1.CoverCheck

lemma sub_63 : checkTree
    ⟨-1000000, -750000, -500000, -250000, 862500, 948750, -500000, -250000⟩
    (.split 0 (-875000)
      (.split 1 (-375000)
        (.prune 1)
        (.split 3 (-375000)
          (.split 2 (905625) (.prune 1) (.leaf false [(8, 2, 0)]))
          (.split 2 (905625) (.prune 1) (.leaf false [(8, 2, 1)]))))
      (.split 1 (-375000)
        (.split 3 (-375000)
          (.leaf false [(8, 2, 0)])
          (.split 2 (905625)
            (.prune 1)
            (.split 0 (-812500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)]))))
        (.split 3 (-375000)
          (.split 2 (905625) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)]))
          (.split 2 (905625)
            (.split 0 (-812500) (.prune 1) (.leaf false [(8, 2, 0)]))
            (.split 0 (-812500)
              (.leaf false [(8, 2, 1)])
              (.split 1 (-312500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)])))))))
    = true := by
  decide +kernel

lemma sub_139 : checkTree
    ⟨-750000, -500000, -1000000, -750000, 1207500, 1380000, -500000, -250000⟩
    (.split 2 (1293750)
      (.split 0 (-625000)
        (.split 1 (-875000)
          (.prune 0)
          (.split 3 (-375000) (.leaf true []) (.leaf true [(6, 1, 2)])))
        (.split 1 (-875000) (.prune 0) (.split 3 (-375000) (.leaf false []) (.leaf true []))))
      (.split 0 (-625000)
        (.split 1 (-875000)
          (.prune 0)
          (.split 3 (-375000) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 2, 1)])))
        (.split 1 (-875000)
          (.prune 0)
          (.split 3 (-375000) (.leaf true []) (.leaf false [(4, 2, 1)])))))
    = true := by
  decide +kernel

lemma sub_220 : checkTree
    ⟨-750000, -625000, -500000, -250000, 1035000, 1121250, -500000, -250000⟩
    (.split 1 (-375000)
      (.split 3 (-375000) (.leaf false [(8, 0, 2)]) (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 3 (-375000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_281 : checkTree
    ⟨-500000, -250000, -750000, -500000, 1035000, 1207500, -500000, -250000⟩
    (.split 2 (1121250)
      (.split 0 (-375000)
        (.split 1 (-625000)
          (.split 3 (-375000) (.leaf false []) (.leaf false []))
          (.leaf false [(4, 2, 1), (8, 0, 2)]))
        (.split 1 (-625000) (.leaf false [(4, 0, 1)]) (.prune 3)))
      (.split 0 (-375000)
        (.split 1 (-625000)
          (.leaf false [(4, 2, 1)])
          (.split 3 (-375000) (.leaf false [(4, 0, 1)]) (.leaf false [(4, 1, 2)])))
        (.split 1 (-625000) (.leaf false [(4, 1, 2)]) (.prune 3))))
    = true := by
  decide +kernel

lemma sub_349 : checkTree
    ⟨-625000, -500000, -375000, -250000, 776250, 862500, 500000, 750000⟩
    (.split 3 (625000)
      (.split 2 (819375)
        (.split 0 (-562500) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
        (.leaf false [(9, 0, 2)]))
      (.split 2 (819375)
        (.split 0 (-562500) (.leaf false [(9, 1, 2)]) (.leaf false [(9, 1, 2)]))
        (.leaf false [(9, 1, 2)])))
    = true := by
  decide +kernel

lemma sub_383 : checkTree
    ⟨-500000, 0, -500000, 0, 862500, 1035000, 0, 500000⟩
    (.split 0 (-250000)
      (.split 1 (-250000)
        (.split 3 (250000)
          (.split 2 (948750)
            (.split 0 (-375000)
              (.split 1 (-375000)
                (.split 3 (125000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
                (.split 3 (125000)
                  (.split 2 (905625)
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))
                  (.split 2 (905625)
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))))
              (.prune 3))
            (.split 0 (-375000)
              (.split 1 (-375000)
                (.leaf false [(4, 2, 1), (8, 0, 2)])
                (.split 3 (125000)
                  (.split 2 (991875)
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))
                  (.split 2 (991875)
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))))
              (.prune 3)))
          (.split 2 (948750)
            (.split 0 (-375000)
              (.split 1 (-375000)
                (.split 3 (375000)
                  (.leaf false [(9, 0, 2)])
                  (.leaf false [(9, 0, 2), (16, 0, 2)]))
                (.split 3 (375000)
                  (.split 2 (905625)
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))
                  (.split 2 (905625)
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))))
              (.prune 3))
            (.split 0 (-375000)
              (.split 1 (-375000)
                (.leaf false [(4, 1, 2), (9, 0, 2), (16, 0, 2)])
                (.split 3 (375000)
                  (.split 2 (991875)
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))
                  (.split 2 (991875)
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))))
              (.prune 3))))
        (.prune 3))
      (.prune 3))
    = true := by
  decide +kernel

lemma sub_429 : checkTree
    ⟨-750000, -500000, -250000, 0, 1121250, 1207500, 0, 250000⟩
    (.split 0 (-625000)
      (.split 1 (-125000)
        (.split 3 (125000) (.leaf false [(4, 1, 2)]) (.leaf false []))
        (.split 3 (125000) (.leaf false [(4, 1, 2)]) (.leaf false [])))
      (.split 1 (-125000) (.leaf false [(4, 1, 2)]) (.prune 2)))
    = true := by
  decide +kernel

lemma sub_438 : checkTree
    ⟨-1000000, -750000, -500000, -250000, 1293750, 1380000, 250000, 500000⟩
    (.split 0 (-875000)
      (.split 1 (-375000)
        (.split 3 (375000)
          (.split 2 (1336875) (.leaf true []) (.leaf true []))
          (.split 2 (1336875) (.leaf true []) (.leaf true [])))
        (.split 3 (375000)
          (.split 2 (1336875)
            (.split 0 (-937500)
              (.leaf true [])
              (.split 1 (-312500) (.leaf true []) (.leaf false [(16, 0, 2)])))
            (.split 0 (-937500)
              (.split 1 (-312500) (.leaf true []) (.leaf true []))
              (.leaf false [(16, 0, 2)])))
          (.split 2 (1336875)
            (.split 0 (-937500)
              (.leaf true [])
              (.split 1 (-312500) (.leaf false []) (.leaf false [])))
            (.split 0 (-937500) (.leaf true []) (.leaf false [(2, 2, 0)])))))
      (.split 1 (-375000)
        (.split 3 (375000)
          (.split 2 (1336875) (.leaf false [(16, 0, 2)]) (.leaf false [(152, 2, 0)]))
          (.leaf false [(2, 2, 0)]))
        (.split 3 (375000) (.leaf false []) (.leaf false [(2, 2, 0)]))))
    = true := by
  decide +kernel

lemma sub_578 : checkTree
    ⟨-625000, -500000, 0, 250000, 1035000, 1121250, -750000, -500000⟩
    (.split 1 (125000)
      (.split 3 (-625000)
        (.split 2 (1078125)
          (.split 0 (-562500) (.leaf false [(8, 0, 2)]) (.prune 3))
          (.split 0 (-562500) (.leaf false []) (.prune 2)))
        (.split 2 (1078125)
          (.split 0 (-562500) (.leaf false [(4, 0, 2), (8, 0, 2)]) (.prune 3))
          (.split 0 (-562500) (.leaf false [(4, 0, 2), (8, 0, 2)]) (.prune 2))))
      (.split 3 (-625000)
        (.leaf false [(4, 0, 2), (8, 0, 2)])
        (.leaf false [(4, 0, 2), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_583 : checkTree
    ⟨-625000, -500000, 250000, 500000, 1035000, 1121250, -750000, -500000⟩
    (.split 1 (375000)
      (.split 3 (-625000)
        (.leaf false [(4, 0, 2), (8, 0, 2)])
        (.leaf false [(4, 0, 2), (8, 0, 2)]))
      (.split 3 (-625000)
        (.leaf false [(4, 0, 2), (8, 0, 2)])
        (.leaf false [(4, 0, 2), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_597 : checkTree
    ⟨-875000, -750000, 250000, 375000, 1207500, 1293750, -750000, -500000⟩
    (.split 3 (-625000)
      (.leaf false [(4, 2, 1), (8, 0, 2)])
      (.split 2 (1250625)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_614 : checkTree
    ⟨-1000000, -875000, 125000, 250000, 1121250, 1207500, -500000, -375000⟩
    (.split 2 (1164375)
      (.split 0 (-937500)
        (.leaf false [(8, 2, 1)])
        (.split 1 (187500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))
      (.split 0 (-937500)
        (.split 1 (187500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
        (.split 1 (187500) (.leaf false [(4, 2, 1), (8, 2, 1)]) (.leaf false [(8, 2, 1)]))))
    = true := by
  decide +kernel

end Depth1.Cover.S02
end
