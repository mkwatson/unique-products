/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S41`

Verified subtrees (`12` subtrees, kernel weight `431`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S41

open Depth1.CoverCheck

lemma sub_20 : checkTree
    ⟨-750000, -500000, -750000, -500000, 948750, 1035000, -500000, -250000⟩
    (.split 0 (-625000)
      (.split 1 (-625000)
        (.split 3 (-375000)
          (.leaf true [])
          (.split 2 (991875) (.leaf true []) (.leaf true [])))
        (.split 3 (-375000)
          (.leaf false [(8, 0, 2)])
          (.split 2 (991875)
            (.split 0 (-687500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 0, 2)]))
            (.leaf false [(8, 0, 2)]))))
      (.split 1 (-625000)
        (.split 3 (-375000) (.leaf true []) (.leaf true []))
        (.split 3 (-375000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_28 : checkTree
    ⟨-750000, -500000, -250000, 0, 776250, 862500, -750000, -500000⟩
    (.split 0 (-625000)
      (.split 1 (-125000)
        (.leaf false [(8, 2, 0)])
        (.split 3 (-625000) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)])))
      (.split 1 (-125000)
        (.split 3 (-625000) (.leaf false []) (.leaf false [(8, 2, 0)]))
        (.split 3 (-625000)
          (.split 2 (819375)
            (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3)))
            (.split 0 (-562500)
              (.leaf false [(8, 0, 2)])
              (.split 1 (-62500) (.prune 3) (.prune 3))))
          (.split 2 (819375)
            (.split 0 (-562500)
              (.leaf false [(8, 0, 2)])
              (.split 1 (-62500) (.prune 3) (.prune 3)))
            (.split 0 (-562500)
              (.leaf false [(8, 0, 2)])
              (.split 1 (-62500) (.prune 3) (.prune 3)))))))
    = true := by
  decide +kernel

lemma sub_57 : checkTree
    ⟨-625000, -500000, -125000, 0, 690000, 776250, -250000, 0⟩
    (.split 3 (-125000)
      (.split 2 (733125)
        (.split 0 (-562500)
          (.leaf false [(8, 2, 1)])
          (.split 1 (-62500) (.prune 3) (.prune 3)))
        (.split 0 (-562500)
          (.leaf false [(8, 2, 1)])
          (.split 1 (-62500) (.prune 3) (.prune 3))))
      (.split 2 (733125)
        (.split 0 (-562500)
          (.leaf false [(8, 2, 1)])
          (.split 1 (-62500) (.prune 3) (.prune 3)))
        (.split 0 (-562500)
          (.leaf false [(8, 0, 2)])
          (.split 1 (-62500) (.prune 3) (.prune 3)))))
    = true := by
  decide +kernel

lemma sub_74 : checkTree
    ⟨-875000, -750000, -125000, 0, 862500, 948750, -500000, -250000⟩
    (.split 3 (-375000)
      (.split 2 (905625) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
      (.split 2 (905625) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))
    = true := by
  decide +kernel

lemma sub_79 : checkTree
    ⟨-875000, -750000, -250000, 0, 862500, 948750, -250000, 0⟩
    (.split 1 (-125000)
      (.split 3 (-125000)
        (.split 2 (905625)
          (.split 0 (-812500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
          (.split 0 (-812500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))
        (.split 2 (905625) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))
      (.split 3 (-125000)
        (.split 2 (905625) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
        (.leaf false [(8, 2, 1), (9, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_149 : checkTree
    ⟨-1000000, -875000, -500000, -250000, 1121250, 1207500, -750000, -500000⟩
    (.split 1 (-375000)
      (.split 3 (-625000)
        (.leaf true [(6, 0, 2)])
        (.split 2 (1164375) (.leaf true [(6, 1, 2)]) (.leaf true [(6, 2, 0)])))
      (.split 3 (-625000)
        (.split 2 (1164375) (.leaf true [(6, 0, 2)]) (.leaf true [(6, 0, 2)]))
        (.split 2 (1164375)
          (.split 0 (-937500) (.leaf true [(6, 1, 2)]) (.leaf true [(6, 1, 2)]))
          (.leaf true [(6, 2, 0)]))))
    = true := by
  decide +kernel

lemma sub_418 : checkTree
    ⟨-875000, -750000, -250000, 0, 1121250, 1207500, 0, 250000⟩
    (.split 1 (-125000)
      (.split 3 (125000)
        (.leaf false [(4, 2, 1), (16, 0, 2)])
        (.split 2 (1164375)
          (.leaf false [(16, 2, 1), (29, 2, 0)])
          (.leaf false [(16, 0, 2), (29, 0, 2)])))
      (.split 3 (125000)
        (.leaf false [(4, 1, 2), (16, 0, 2)])
        (.split 2 (1164375) (.leaf false [(16, 2, 1)]) (.leaf false [(16, 2, 1)]))))
    = true := by
  decide +kernel

lemma sub_602 : checkTree
    ⟨-875000, -750000, 250000, 500000, 1293750, 1380000, -750000, -500000⟩
    (.split 1 (375000)
      (.split 3 (-625000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 0, 2), (8, 0, 2)]))
      (.split 3 (-625000)
        (.split 2 (1336875)
          (.leaf false [(4, 0, 2), (8, 0, 2)])
          (.leaf false [(4, 0, 2), (8, 0, 2)]))
        (.split 2 (1336875)
          (.leaf false [(4, 0, 2), (8, 0, 2)])
          (.leaf false [(4, 0, 2), (8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_624 : checkTree
    ⟨-1000000, -875000, 250000, 375000, 1121250, 1207500, -500000, -375000⟩
    (.split 2 (1164375)
      (.split 0 (-937500) (.leaf false [(8, 2, 1)]) (.leaf false [(4, 0, 2), (8, 2, 1)]))
      (.split 0 (-937500)
        (.split 1 (312500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
        (.leaf false [(4, 0, 2), (8, 2, 1)])))
    = true := by
  decide +kernel

lemma sub_625 : checkTree
    ⟨-1000000, -875000, 250000, 375000, 1121250, 1207500, -375000, -250000⟩
    (.split 2 (1164375)
      (.split 0 (-937500)
        (.split 1 (312500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.leaf false [(4, 0, 2), (8, 0, 2)]))
      (.leaf false [(4, 0, 2), (8, 0, 2)]))
    = true := by
  decide +kernel

lemma sub_644 : checkTree
    ⟨-1000000, -875000, 0, 125000, 1250625, 1293750, -500000, -375000⟩
    (.split 0 (-937500)
      (.split 1 (62500)
        (.split 3 (-437500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.split 3 (-437500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
      (.leaf false [(4, 2, 1), (8, 0, 2)]))
    = true := by
  decide +kernel

lemma sub_709 : checkTree
    ⟨-750000, -500000, 750000, 1000000, 1035000, 1207500, -500000, -250000⟩
    (.split 2 (1121250)
      (.split 0 (-625000)
        (.split 1 (875000)
          (.split 3 (-375000) (.leaf false [(8, 0, 2)]) (.leaf false [(4, 0, 2)]))
          (.prune 0))
        (.split 1 (875000)
          (.split 3 (-375000) (.leaf true [(6, 0, 2)]) (.leaf false []))
          (.prune 0)))
      (.split 0 (-625000)
        (.split 1 (875000)
          (.split 3 (-375000)
            (.split 2 (1164375) (.leaf false [(8, 0, 2)]) (.leaf true [(6, 0, 2)]))
            (.leaf false [(4, 0, 2)]))
          (.prune 0))
        (.split 1 (875000) (.leaf false [(4, 0, 2), (8, 0, 2)]) (.prune 0))))
    = true := by
  decide +kernel

end Depth1.Cover.S41
end
