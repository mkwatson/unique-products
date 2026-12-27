/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S09`

Verified subtrees (`12` subtrees, kernel weight `431`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S09

open Depth1.CoverCheck

lemma sub_148 : checkTree
    ⟨-1000000, -750000, -500000, -250000, 1035000, 1121250, -750000, -500000⟩
    (.split 0 (-875000)
      (.split 1 (-375000)
        (.split 3 (-625000)
          (.leaf true [(6, 0, 2)])
          (.split 2 (1078125) (.leaf true [(6, 0, 2)]) (.leaf true [(6, 1, 0)])))
        (.split 3 (-625000)
          (.leaf true [(6, 0, 2)])
          (.split 2 (1078125) (.leaf true [(6, 1, 2)]) (.leaf true [(6, 1, 2)]))))
      (.split 1 (-375000)
        (.split 3 (-625000)
          (.leaf true [(6, 0, 2)])
          (.split 2 (1078125) (.leaf true [(6, 1, 0)]) (.leaf true [(6, 2, 0)])))
        (.split 3 (-625000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_316 : checkTree
    ⟨-625000, -500000, -250000, 0, 776250, 862500, 0, 250000⟩
    (.split 1 (-125000)
      (.split 3 (125000)
        (.leaf false [(8, 0, 2), (16, 2, 1)])
        (.leaf false [(8, 0, 2), (9, 0, 2)]))
      (.split 3 (125000)
        (.split 2 (819375)
          (.split 0 (-562500)
            (.leaf false [(8, 0, 2)])
            (.split 1 (-62500) (.prune 3) (.prune 3)))
          (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3))))
        (.split 2 (819375)
          (.split 0 (-562500)
            (.leaf false [(9, 0, 2)])
            (.split 1 (-62500) (.prune 3) (.prune 3)))
          (.split 0 (-562500)
            (.leaf false [(9, 0, 2)])
            (.split 1 (-62500) (.prune 3) (.prune 3))))))
    = true := by
  decide +kernel

lemma sub_403 : checkTree
    ⟨-1000000, -750000, -1000000, -500000, 1035000, 1207500, 500000, 1000000⟩
    (.split 1 (-750000)
      (.prune 0)
      (.split 3 (750000)
        (.split 2 (1121250)
          (.split 0 (-875000)
            (.leaf true [(7, 2, 0)])
            (.split 1 (-625000)
              (.leaf true [(7, 2, 0)])
              (.split 3 (625000) (.leaf true []) (.leaf true []))))
          (.split 0 (-875000)
            (.split 1 (-625000) (.prune 0) (.prune 0))
            (.split 1 (-625000) (.leaf true []) (.leaf true []))))
        (.split 2 (1121250)
          (.leaf true [(7, 2, 0)])
          (.split 0 (-875000) (.leaf true [(7, 2, 0)]) (.leaf true [])))))
    = true := by
  decide +kernel

lemma sub_412 : checkTree
    ⟨-1000000, -875000, -500000, -250000, 1121250, 1207500, 250000, 500000⟩
    (.split 1 (-375000)
      (.split 3 (375000) (.leaf true []) (.leaf true []))
      (.split 3 (375000) (.leaf true [(7, 2, 0), (151, 2, 0)]) (.leaf true [(15, 1, 2)])))
    = true := by
  decide +kernel

lemma sub_445 : checkTree
    ⟨-1000000, -875000, -250000, -125000, 1293750, 1380000, 125000, 250000⟩
    (.split 2 (1336875)
      (.split 0 (-937500)
        (.split 1 (-187500) (.leaf true [(151, 0, 2)]) (.leaf false [(16, 0, 2)]))
        (.leaf false [(16, 0, 2), (152, 2, 0)]))
      (.split 0 (-937500)
        (.leaf false [(16, 0, 2), (152, 2, 0)])
        (.split 1 (-187500) (.leaf false [(152, 2, 0)]) (.leaf false []))))
    = true := by
  decide +kernel

lemma sub_487 : checkTree
    ⟨-500000, 0, -1000000, -500000, 1035000, 1207500, 500000, 1000000⟩
    (.split 0 (-250000)
      (.split 1 (-750000)
        (.split 3 (750000)
          (.split 2 (1121250) (.leaf true []) (.leaf true []))
          (.leaf true []))
        (.split 3 (750000)
          (.split 2 (1121250)
            (.split 0 (-375000)
              (.split 1 (-625000) (.leaf true [(15, 2, 0)]) (.leaf true [(15, 2, 0)]))
              (.split 1 (-625000) (.leaf true []) (.prune 3)))
            (.split 0 (-375000)
              (.split 1 (-625000) (.leaf true [(15, 2, 0)]) (.leaf false [(9, 1, 2)]))
              (.leaf false [])))
          (.split 2 (1121250)
            (.split 0 (-375000) (.leaf true []) (.leaf true []))
            (.leaf false [(2, 2, 0), (16, 0, 2)]))))
      (.split 1 (-750000) (.split 3 (750000) (.leaf true []) (.leaf true [])) (.prune 3)))
    = true := by
  decide +kernel

lemma sub_497 : checkTree
    ⟨-750000, -500000, 250000, 500000, 690000, 862500, -750000, -500000⟩
    (.split 2 (776250)
      (.split 0 (-625000)
        (.prune 1)
        (.split 1 (375000)
          (.split 3 (-625000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
          (.prune 1)))
      (.split 0 (-625000)
        (.split 1 (375000)
          (.split 3 (-625000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
          (.split 3 (-625000) (.leaf false []) (.leaf false [(8, 2, 1)])))
        (.split 1 (375000)
          (.split 3 (-625000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
          (.split 3 (-625000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))))
    = true := by
  decide +kernel

lemma sub_526 : checkTree
    ⟨-875000, -750000, 0, 250000, 948750, 1035000, -500000, -250000⟩
    (.split 1 (125000)
      (.split 3 (-375000)
        (.leaf false [(8, 2, 1)])
        (.split 2 (991875) (.leaf false [(8, 2, 1)]) (.leaf false [(4, 2, 1), (8, 2, 1)])))
      (.split 3 (-375000)
        (.split 2 (991875) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
        (.leaf false [(4, 2, 1), (8, 2, 1)])))
    = true := by
  decide +kernel

lemma sub_560 : checkTree
    ⟨-750000, -500000, 500000, 750000, 862500, 948750, -500000, -250000⟩
    (.split 0 (-625000)
      (.split 1 (625000)
        (.split 3 (-375000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 0, 2)]))
        (.leaf false [(4, 0, 2), (8, 2, 1)]))
      (.split 1 (625000)
        (.split 3 (-375000) (.leaf false [(8, 2, 1)]) (.leaf false [(4, 0, 2), (8, 0, 2)]))
        (.leaf false [(4, 0, 2), (8, 2, 1)])))
    = true := by
  decide +kernel

lemma sub_604 : checkTree
    ⟨-750000, -500000, 250000, 500000, 1207500, 1380000, -1000000, -750000⟩
    (.split 2 (1293750)
      (.split 0 (-625000)
        (.split 1 (375000)
          (.split 3 (-875000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
          (.split 3 (-875000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
        (.split 1 (375000)
          (.prune 2)
          (.split 3 (-875000) (.leaf false [(8, 0, 2)]) (.leaf false [(4, 0, 2), (8, 0, 2)]))))
      (.split 0 (-625000)
        (.split 1 (375000)
          (.prune 2)
          (.split 3 (-875000) (.leaf false [(8, 0, 2)]) (.leaf false [(4, 0, 2), (8, 0, 2)])))
        (.prune 2)))
    = true := by
  decide +kernel

lemma sub_669 : checkTree
    ⟨-1000000, -875000, 250000, 375000, 1293750, 1336875, -500000, -375000⟩
    (.split 0 (-937500)
      (.split 1 (312500)
        (.split 3 (-437500) (.leaf false [(8, 0, 2)]) (.leaf true [(6, 2, 0)]))
        (.split 3 (-437500) (.leaf false [(8, 0, 2)]) (.leaf true [(6, 2, 0)])))
      (.leaf false [(4, 0, 2), (8, 0, 2)]))
    = true := by
  decide +kernel

lemma sub_755 : checkTree
    ⟨-750000, -500000, 0, 250000, 862500, 1035000, 750000, 1000000⟩
    (.split 2 (948750)
      (.split 0 (-625000)
        (.split 1 (125000) (.leaf false []) (.leaf false [(17, 0, 2)]))
        (.split 1 (125000)
          (.split 3 (875000)
            (.split 2 (905625)
              (.split 0 (-562500) (.leaf false []) (.prune 3))
              (.split 0 (-562500) (.leaf false []) (.prune 3)))
            (.split 2 (905625)
              (.split 0 (-562500) (.leaf false []) (.prune 3))
              (.split 0 (-562500) (.leaf false []) (.prune 3))))
          (.leaf false [])))
      (.split 0 (-625000)
        (.split 1 (125000) (.leaf false [(17, 0, 2)]) (.leaf false [(17, 0, 2)]))
        (.split 1 (125000)
          (.split 3 (875000)
            (.split 2 (991875)
              (.split 0 (-562500) (.leaf false []) (.prune 3))
              (.split 0 (-562500) (.leaf false []) (.prune 3)))
            (.split 2 (991875)
              (.split 0 (-562500) (.leaf false []) (.prune 3))
              (.split 0 (-562500) (.leaf false []) (.prune 3))))
          (.leaf false []))))
    = true := by
  decide +kernel

end Depth1.Cover.S09
end
