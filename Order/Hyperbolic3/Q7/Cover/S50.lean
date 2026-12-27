/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S50`

Verified subtrees (`13` subtrees, kernel weight `429`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S50

open Depth1.CoverCheck

lemma sub_30 : checkTree
    ⟨-1000000, -750000, -500000, -250000, 862500, 948750, -750000, -500000⟩
    (.split 0 (-875000)
      (.split 1 (-375000)
        (.prune 1)
        (.split 3 (-625000) (.leaf false [(8, 0, 1)]) (.leaf false [(8, 0, 1)])))
      (.split 1 (-375000)
        (.split 3 (-625000) (.leaf false [(8, 0, 1)]) (.leaf false [(8, 0, 1)]))
        (.leaf false [(8, 2, 0)])))
    = true := by
  decide +kernel

lemma sub_38 : checkTree
    ⟨-750000, -500000, -250000, 0, 862500, 948750, -750000, -500000⟩
    (.split 0 (-625000)
      (.split 1 (-125000)
        (.split 3 (-625000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.split 3 (-625000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 2, 0)])))
      (.split 1 (-125000)
        (.split 3 (-625000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.split 3 (-625000)
          (.split 2 (905625)
            (.split 0 (-562500)
              (.leaf false [(8, 0, 2)])
              (.split 1 (-62500) (.prune 3) (.prune 3)))
            (.split 0 (-562500)
              (.leaf false [(8, 0, 2)])
              (.split 1 (-62500) (.prune 3) (.prune 3))))
          (.split 2 (905625)
            (.split 0 (-562500)
              (.leaf false [(8, 0, 2)])
              (.split 1 (-62500) (.prune 3) (.prune 3)))
            (.split 0 (-562500)
              (.leaf false [(8, 0, 2)])
              (.split 1 (-62500) (.prune 3) (.prune 3)))))))
    = true := by
  decide +kernel

lemma sub_124 : checkTree
    ⟨-750000, -500000, -750000, -500000, 1035000, 1121250, -500000, -250000⟩
    (.split 0 (-625000)
      (.split 1 (-625000)
        (.split 3 (-375000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.split 3 (-375000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
      (.split 1 (-625000)
        (.split 3 (-375000) (.leaf false []) (.leaf false [(8, 0, 2)]))
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_143 : checkTree
    ⟨-750000, -500000, -750000, -500000, 1293750, 1380000, -500000, -250000⟩
    (.split 0 (-625000)
      (.split 1 (-625000)
        (.split 3 (-375000) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 2, 1)]))
        (.split 3 (-375000) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 2, 1)])))
      (.split 1 (-625000)
        (.split 3 (-375000) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 2, 1)]))
        (.prune 2)))
    = true := by
  decide +kernel

lemma sub_232 : checkTree
    ⟨-625000, -500000, -250000, 0, 1035000, 1121250, -250000, 0⟩
    (.split 1 (-125000)
      (.split 3 (-125000) (.leaf false [(4, 2, 1), (8, 0, 2)]) (.leaf false [(4, 2, 1)]))
      (.split 3 (-125000)
        (.split 2 (1078125)
          (.split 0 (-562500)
            (.leaf false [(4, 2, 1), (8, 0, 2)])
            (.split 1 (-62500) (.prune 3) (.prune 3)))
          (.split 0 (-562500) (.leaf false [(4, 2, 1)]) (.prune 2)))
        (.split 2 (1078125)
          (.split 0 (-562500)
            (.leaf false [(4, 1, 2)])
            (.split 1 (-62500) (.prune 3) (.prune 3)))
          (.split 0 (-562500) (.leaf false [(4, 1, 2)]) (.prune 2)))))
    = true := by
  decide +kernel

lemma sub_278 : checkTree
    ⟨-250000, 0, -1000000, -500000, 1035000, 1207500, -1000000, -500000⟩
    (.split 1 (-750000) (.split 3 (-750000) (.leaf true []) (.leaf true [])) (.prune 3))
    = true := by
  decide +kernel

lemma sub_437 : checkTree
    ⟨-875000, -750000, -500000, -250000, 1207500, 1293750, 250000, 500000⟩
    (.split 1 (-375000)
      (.split 3 (375000)
        (.split 2 (1250625) (.leaf true []) (.leaf false [(16, 0, 2), (29, 0, 2)]))
        (.split 2 (1250625)
          (.leaf false [(16, 2, 1)])
          (.split 0 (-812500) (.leaf true []) (.leaf false []))))
      (.split 3 (375000)
        (.split 2 (1250625)
          (.split 0 (-812500) (.leaf true [(15, 1, 2)]) (.leaf false [(16, 0, 2)]))
          (.leaf false [(16, 0, 2)]))
        (.split 2 (1250625)
          (.split 0 (-812500) (.leaf false [(16, 0, 2)]) (.leaf false []))
          (.leaf false [(2, 2, 0)]))))
    = true := by
  decide +kernel

lemma sub_448 : checkTree
    ⟨-875000, -750000, -250000, 0, 1293750, 1380000, 0, 250000⟩
    (.split 1 (-125000)
      (.split 3 (125000) (.leaf false [(4, 2, 1)]) (.leaf false []))
      (.split 3 (125000) (.leaf false [(4, 1, 2)]) (.leaf false [])))
    = true := by
  decide +kernel

lemma sub_475 : checkTree
    ⟨-1000000, -750000, -250000, 0, 1207500, 1293750, 750000, 1000000⟩
    (.split 0 (-875000)
      (.split 1 (-125000)
        (.split 3 (875000)
          (.split 2 (1250625)
            (.leaf false [(9, 1, 2)])
            (.split 0 (-937500) (.leaf false []) (.leaf false [])))
          (.split 2 (1250625) (.leaf false [(150, 0, 2)]) (.leaf false [(17, 0, 2)])))
        (.split 3 (875000)
          (.split 2 (1250625)
            (.leaf false [(17, 2, 1)])
            (.split 0 (-937500) (.leaf false []) (.leaf false [(17, 0, 2)])))
          (.leaf false [(17, 0, 2), (150, 0, 2)])))
      (.split 1 (-125000)
        (.split 3 (875000) (.leaf false [(17, 0, 2)]) (.leaf false [(17, 0, 2)]))
        (.split 3 (875000) (.leaf false [(17, 0, 2)]) (.leaf false []))))
    = true := by
  decide +kernel

lemma sub_480 : checkTree
    ⟨-500000, -250000, -1000000, -750000, 1035000, 1207500, 0, 500000⟩
    (.split 3 (250000)
      (.split 2 (1121250)
        (.split 0 (-375000)
          (.split 1 (-875000) (.prune 4) (.leaf false [(8, 2, 0), (47, 2, 1)]))
          (.split 1 (-875000) (.prune 4) (.leaf false [(8, 2, 0)])))
        (.split 0 (-375000)
          (.split 1 (-875000)
            (.prune 4)
            (.split 3 (125000) (.leaf false [(8, 0, 2)]) (.leaf true [])))
          (.split 1 (-875000) (.prune 4) (.leaf false [(8, 2, 0)]))))
      (.split 2 (1121250)
        (.split 0 (-375000)
          (.leaf true [(3, 2, 1), (7, 2, 0)])
          (.split 1 (-875000) (.prune 4) (.leaf true [(3, 1, 0)])))
        (.split 0 (-375000)
          (.split 1 (-875000) (.prune 4) (.leaf true []))
          (.split 1 (-875000) (.prune 4) (.leaf true [(3, 1, 0)])))))
    = true := by
  decide +kernel

lemma sub_496 : checkTree
    ⟨-750000, -500000, 250000, 500000, 690000, 862500, -1000000, -750000⟩
    (.split 2 (776250)
      (.split 0 (-625000)
        (.prune 1)
        (.split 1 (375000)
          (.split 3 (-875000) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 1)]))
          (.prune 1)))
      (.split 0 (-625000)
        (.split 1 (375000)
          (.split 3 (-875000) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)]))
          (.split 3 (-875000) (.leaf false []) (.leaf false [])))
        (.split 1 (375000) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 1)]))))
    = true := by
  decide +kernel

lemma sub_741 : checkTree
    ⟨-750000, -500000, 0, 250000, 690000, 776250, 500000, 750000⟩
    (.split 0 (-625000)
      (.split 1 (125000)
        (.split 3 (625000)
          (.split 2 (733125)
            (.prune 1)
            (.split 0 (-687500) (.prune 1) (.split 1 (62500) (.prune 1) (.prune 1))))
          (.split 2 (733125) (.prune 1) (.leaf false [(9, 1, 2)])))
        (.prune 1))
      (.split 1 (125000)
        (.split 3 (625000)
          (.split 2 (733125)
            (.split 0 (-562500) (.split 1 (62500) (.prune 1) (.prune 1)) (.prune 3))
            (.split 0 (-562500)
              (.split 1 (62500) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 1, 2)]))
              (.prune 3)))
          (.split 2 (733125)
            (.split 0 (-562500) (.leaf false [(9, 1, 2)]) (.prune 3))
            (.split 0 (-562500) (.leaf false []) (.prune 3))))
        (.split 3 (625000)
          (.split 2 (733125)
            (.split 0 (-562500) (.prune 1) (.prune 3))
            (.leaf false [(9, 1, 2)]))
          (.leaf false []))))
    = true := by
  decide +kernel

lemma sub_802 : checkTree
    ⟨-1000000, -750000, 250000, 500000, 1207500, 1380000, 750000, 1000000⟩
    (.split 2 (1293750)
      (.split 0 (-875000)
        (.split 1 (375000) (.leaf false [(17, 0, 2)]) (.leaf false [(6, 2, 0)]))
        (.split 1 (375000) (.leaf false [(22, 1, 2)]) (.leaf false [(6, 2, 0)])))
      (.split 0 (-875000)
        (.split 1 (375000)
          (.split 3 (875000) (.leaf false []) (.leaf false []))
          (.split 3 (875000) (.leaf false []) (.leaf false [(6, 0, 2)])))
        (.leaf false [(2, 2, 1), (6, 2, 0)])))
    = true := by
  decide +kernel

end Depth1.Cover.S50
end
