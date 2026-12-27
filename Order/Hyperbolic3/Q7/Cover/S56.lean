/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S56`

Verified subtrees (`13` subtrees, kernel weight `434`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S56

open Depth1.CoverCheck

lemma sub_23 : checkTree
    ⟨-625000, -500000, -750000, -500000, 948750, 1035000, -250000, 0⟩
    (.split 1 (-625000)
      (.split 3 (-125000)
        (.split 2 (991875) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 0, 2)]))
        (.leaf false [(8, 2, 0)]))
      (.split 3 (-125000)
        (.leaf false [(8, 0, 2)])
        (.split 2 (991875) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_108 : checkTree
    ⟨-500000, 0, -500000, 0, 690000, 862500, -1000000, -500000⟩
    (.split 0 (-250000)
      (.split 1 (-250000)
        (.split 3 (-750000)
          (.split 2 (776250)
            (.split 0 (-375000)
              (.split 1 (-375000)
                (.split 3 (-875000) (.leaf false [(7, 1, 2)]) (.leaf false []))
                (.split 3 (-875000)
                  (.split 2 (733125)
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))
                  (.split 2 (733125)
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))))
              (.prune 3))
            (.split 0 (-375000)
              (.split 1 (-375000)
                (.leaf false [])
                (.split 3 (-875000)
                  (.split 2 (819375)
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))
                  (.split 2 (819375)
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))))
              (.prune 3)))
          (.split 2 (776250)
            (.split 0 (-375000)
              (.split 1 (-375000)
                (.leaf false [])
                (.split 3 (-625000)
                  (.split 2 (733125)
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))
                  (.split 2 (733125)
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))))
              (.prune 3))
            (.split 0 (-375000)
              (.split 1 (-375000)
                (.leaf false [])
                (.split 3 (-625000)
                  (.split 2 (819375)
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))
                  (.split 2 (819375)
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))))
              (.prune 3))))
        (.prune 3))
      (.prune 3))
    = true := by
  decide +kernel

lemma sub_200 : checkTree
    ⟨-1000000, -875000, -125000, 0, 1035000, 1121250, -500000, -375000⟩
    (.split 2 (1078125)
      (.split 0 (-937500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
      (.split 0 (-937500)
        (.leaf false [(8, 2, 1)])
        (.split 1 (-62500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))))
    = true := by
  decide +kernel

lemma sub_317 : checkTree
    ⟨-750000, -625000, -250000, 0, 690000, 776250, 250000, 500000⟩
    (.split 1 (-125000)
      (.prune 1)
      (.split 3 (375000)
        (.split 2 (733125)
          (.prune 1)
          (.split 0 (-687500) (.prune 1) (.leaf false [(9, 0, 2)])))
        (.split 2 (733125)
          (.prune 1)
          (.split 0 (-687500) (.prune 1) (.leaf false [(9, 0, 2)])))))
    = true := by
  decide +kernel

lemma sub_367 : checkTree
    ⟨-750000, -500000, -500000, -250000, 948750, 1035000, 500000, 750000⟩
    (.split 0 (-625000)
      (.split 1 (-375000)
        (.split 3 (625000) (.leaf false [(9, 0, 2)]) (.leaf true []))
        (.split 3 (625000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 1)])))
      (.split 1 (-375000)
        (.split 3 (625000) (.leaf false [(9, 0, 2)]) (.leaf true []))
        (.leaf false [(2, 2, 0), (9, 1, 2), (16, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_519 : checkTree
    ⟨-625000, -500000, 0, 250000, 776250, 862500, -250000, 0⟩
    (.split 1 (125000)
      (.split 3 (-125000)
        (.split 2 (819375)
          (.split 0 (-562500) (.leaf false [(8, 0, 2)]) (.prune 3))
          (.split 0 (-562500) (.leaf false [(8, 0, 2)]) (.prune 3)))
        (.split 2 (819375)
          (.split 0 (-562500) (.leaf false [(8, 0, 2)]) (.prune 3))
          (.split 0 (-562500) (.leaf false [(8, 0, 2)]) (.prune 3))))
      (.split 3 (-125000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 1, 2), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_589 : checkTree
    ⟨-1000000, -875000, 125000, 250000, 1207500, 1293750, -750000, -500000⟩
    (.split 3 (-625000)
      (.leaf false [(8, 0, 2)])
      (.split 2 (1250625)
        (.split 0 (-937500)
          (.split 1 (187500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 2, 1)]))
          (.leaf false [(4, 2, 1), (8, 0, 2)]))
        (.split 0 (-937500)
          (.split 1 (187500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
          (.leaf false [(4, 2, 1), (8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_642 : checkTree
    ⟨-750000, -500000, 250000, 500000, 1121250, 1207500, -250000, 0⟩
    (.split 0 (-625000)
      (.split 1 (375000)
        (.split 3 (-125000)
          (.split 2 (1164375) (.leaf false [(4, 1, 2)]) (.leaf false [(4, 2, 1)]))
          (.leaf false [(4, 1, 2)]))
        (.split 3 (-125000) (.leaf false [(4, 1, 2)]) (.leaf false [])))
      (.split 1 (375000)
        (.split 3 (-125000) (.leaf false [(4, 1, 2)]) (.leaf false []))
        (.leaf false [(4, 1, 2)])))
    = true := by
  decide +kernel

lemma sub_655 : checkTree
    ⟨-1000000, -875000, 125000, 250000, 1293750, 1336875, -500000, -375000⟩
    (.split 0 (-937500)
      (.split 1 (187500)
        (.split 3 (-437500) (.leaf false [(8, 0, 2)]) (.leaf false [(4, 0, 2), (8, 0, 2)]))
        (.split 3 (-437500) (.leaf false [(8, 0, 2)]) (.leaf false [(4, 0, 2), (8, 0, 2)])))
      (.leaf false [(4, 2, 1), (8, 0, 2)]))
    = true := by
  decide +kernel

lemma sub_672 : checkTree
    ⟨-1000000, -875000, 375000, 500000, 1293750, 1380000, -500000, -250000⟩
    (.split 3 (-375000)
      (.split 2 (1336875)
        (.split 0 (-937500)
          (.split 1 (437500) (.prune 0) (.prune 0))
          (.leaf false [(4, 0, 2), (8, 0, 2)]))
        (.split 0 (-937500)
          (.split 1 (437500) (.prune 0) (.prune 0))
          (.leaf false [(4, 0, 2), (8, 0, 2)])))
      (.leaf false [(4, 0, 2), (8, 0, 2)]))
    = true := by
  decide +kernel

lemma sub_681 : checkTree
    ⟨-1000000, -750000, 500000, 750000, 1035000, 1207500, -750000, -500000⟩
    (.split 2 (1121250)
      (.split 0 (-875000)
        (.split 1 (625000) (.prune 0) (.prune 0))
        (.split 1 (625000)
          (.split 3 (-625000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
          (.split 3 (-625000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))))
      (.split 0 (-875000)
        (.split 1 (625000) (.prune 0) (.prune 0))
        (.split 1 (625000)
          (.split 3 (-625000) (.leaf false [(8, 2, 1)]) (.leaf false [(4, 0, 2), (8, 2, 1)]))
          (.split 3 (-625000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))))
    = true := by
  decide +kernel

lemma sub_773 : checkTree
    ⟨-1000000, -750000, 250000, 500000, 1035000, 1207500, 250000, 500000⟩
    (.split 2 (1121250)
      (.split 0 (-875000)
        (.split 1 (375000)
          (.split 3 (375000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
          (.split 3 (375000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)])))
        (.split 1 (375000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)])))
      (.split 0 (-875000)
        (.split 1 (375000)
          (.split 3 (375000)
            (.split 2 (1164375) (.leaf false []) (.leaf false []))
            (.leaf false []))
          (.leaf false [(9, 0, 2)]))
        (.split 1 (375000) (.leaf false [(2, 2, 1), (9, 0, 2)]) (.leaf false [(9, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_812 : checkTree
    ⟨-750000, -500000, 500000, 1000000, 1207500, 1380000, 500000, 1000000⟩
    (.split 1 (750000)
      (.split 3 (750000)
        (.split 2 (1293750)
          (.split 0 (-625000) (.leaf false []) (.leaf false []))
          (.split 0 (-625000)
            (.split 1 (625000) (.leaf false []) (.leaf false []))
            (.leaf false [(2, 2, 1)])))
        (.split 2 (1293750)
          (.split 0 (-625000)
            (.split 1 (625000) (.leaf false [(6, 2, 0)]) (.leaf false [(6, 2, 0)]))
            (.split 1 (625000) (.leaf false [(6, 2, 0)]) (.leaf false [(6, 2, 0)])))
          (.split 0 (-625000)
            (.split 1 (625000)
              (.leaf false [(6, 2, 0)])
              (.split 3 (875000) (.leaf false []) (.leaf false [(6, 0, 2)])))
            (.split 1 (625000)
              (.prune 2)
              (.split 3 (875000) (.leaf false []) (.leaf false []))))))
      (.split 3 (750000)
        (.split 2 (1293750)
          (.leaf false [])
          (.split 0 (-625000) (.leaf false []) (.leaf false [])))
        (.split 2 (1293750)
          (.split 0 (-625000)
            (.split 1 (875000)
              (.split 3 (875000) (.leaf false []) (.leaf false []))
              (.prune 0))
            (.split 1 (875000) (.leaf false []) (.prune 0)))
          (.split 0 (-625000)
            (.split 1 (875000)
              (.split 3 (875000) (.leaf false []) (.leaf false []))
              (.prune 0))
            (.split 1 (875000)
              (.split 3 (875000) (.leaf false []) (.leaf false []))
              (.prune 0))))))
    = true := by
  decide +kernel

end Depth1.Cover.S56
end
