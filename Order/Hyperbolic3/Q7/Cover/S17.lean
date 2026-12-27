/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S17`

Verified subtrees (`12` subtrees, kernel weight `429`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S17

open Depth1.CoverCheck

lemma sub_29 : checkTree
    ⟨-1000000, -750000, -500000, -250000, 862500, 1035000, -1000000, -750000⟩
    (.split 2 (948750)
      (.split 0 (-875000)
        (.split 1 (-375000) (.prune 1) (.leaf true [(9, 2, 1), (50, 2, 0)]))
        (.split 1 (-375000)
          (.split 3 (-875000) (.leaf false [(7, 0, 1)]) (.leaf false [(7, 0, 1)]))
          (.leaf false [(7, 1, 2)])))
      (.split 0 (-875000)
        (.split 1 (-375000) (.leaf true [(9, 2, 1)]) (.leaf true [(6, 0, 2), (9, 2, 1)]))
        (.split 1 (-375000)
          (.split 3 (-875000) (.leaf true []) (.leaf false []))
          (.leaf false []))))
    = true := by
  decide +kernel

lemma sub_95 : checkTree
    ⟨-750000, -625000, -250000, 0, 948750, 1035000, -500000, -250000⟩
    (.split 1 (-125000)
      (.split 3 (-375000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 3 (-375000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_127 : checkTree
    ⟨-625000, -500000, -750000, -500000, 1035000, 1121250, -250000, 0⟩
    (.split 1 (-625000)
      (.split 3 (-125000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
      (.split 3 (-125000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_140 : checkTree
    ⟨-750000, -500000, -1000000, -750000, 1207500, 1293750, -250000, 0⟩
    (.split 0 (-625000)
      (.split 1 (-875000)
        (.prune 0)
        (.split 3 (-125000)
          (.leaf true [(6, 1, 2)])
          (.split 2 (1250625) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))))
      (.split 1 (-875000)
        (.prune 0)
        (.split 3 (-125000) (.leaf true [(6, 1, 2)]) (.leaf false [(4, 2, 1), (8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_285 : checkTree
    ⟨-500000, -250000, -1000000, -750000, 1207500, 1380000, -500000, 0⟩
    (.split 3 (-250000)
      (.split 2 (1293750)
        (.split 0 (-375000)
          (.split 1 (-875000)
            (.prune 4)
            (.split 3 (-375000) (.leaf false []) (.leaf true [])))
          (.split 1 (-875000) (.prune 4) (.leaf false [(4, 0, 1)])))
        (.split 0 (-375000)
          (.split 1 (-875000) (.prune 4) (.split 3 (-375000) (.leaf true []) (.leaf true [])))
          (.split 1 (-875000)
            (.prune 4)
            (.split 3 (-375000) (.leaf false []) (.leaf false [])))))
      (.split 2 (1293750)
        (.split 0 (-375000)
          (.split 1 (-875000)
            (.prune 4)
            (.split 3 (-125000)
              (.leaf false [(4, 2, 1)])
              (.leaf false [(4, 2, 1), (8, 0, 2)])))
          (.split 1 (-875000)
            (.prune 4)
            (.split 3 (-125000) (.leaf true []) (.leaf false [(4, 2, 1)]))))
        (.split 0 (-375000)
          (.split 1 (-875000)
            (.prune 4)
            (.split 3 (-125000) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 2, 1)])))
          (.split 1 (-875000)
            (.prune 4)
            (.split 3 (-125000) (.leaf true []) (.leaf false [(4, 2, 1)]))))))
    = true := by
  decide +kernel

lemma sub_312 : checkTree
    ⟨-750000, -625000, -250000, 0, 690000, 776250, 0, 250000⟩
    (.split 1 (-125000)
      (.prune 1)
      (.split 3 (125000)
        (.split 2 (733125) (.prune 1) (.leaf false [(8, 0, 2), (9, 0, 2)]))
        (.split 2 (733125) (.prune 1) (.leaf false [(9, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_392 : checkTree
    ⟨-750000, -500000, -1000000, -750000, 1035000, 1207500, 250000, 500000⟩
    (.split 2 (1121250)
      (.split 0 (-625000) (.leaf true [(7, 2, 0)]) (.leaf true [(7, 2, 0)]))
      (.split 0 (-625000) (.leaf true [(7, 2, 0)]) (.leaf true [(3, 2, 1), (7, 2, 0)])))
    = true := by
  decide +kernel

lemma sub_426 : checkTree
    ⟨-750000, -500000, -500000, -250000, 1035000, 1121250, 250000, 500000⟩
    (.split 0 (-625000)
      (.split 1 (-375000)
        (.split 3 (375000)
          (.leaf false [(9, 0, 2), (16, 2, 1)])
          (.leaf false [(9, 0, 2), (16, 2, 1)]))
        (.split 3 (375000) (.leaf false [(16, 0, 2)]) (.leaf false [(9, 0, 2), (16, 0, 2)])))
      (.split 1 (-375000)
        (.split 3 (375000) (.leaf false []) (.leaf false [(9, 0, 2)]))
        (.split 3 (375000) (.leaf false []) (.leaf false []))))
    = true := by
  decide +kernel

lemma sub_633 : checkTree
    ⟨-750000, -500000, 0, 250000, 1121250, 1207500, -500000, -250000⟩
    (.split 0 (-625000)
      (.split 1 (125000)
        (.split 3 (-375000)
          (.leaf false [(4, 2, 1), (8, 0, 2)])
          (.split 2 (1164375)
            (.leaf false [(4, 0, 2), (8, 0, 2)])
            (.leaf false [(4, 0, 2), (8, 0, 2)])))
        (.split 3 (-375000)
          (.leaf false [(4, 0, 2), (8, 0, 2)])
          (.leaf false [(4, 0, 2), (8, 0, 2)])))
      (.split 1 (125000)
        (.prune 2)
        (.split 3 (-375000) (.leaf false [(4, 0, 2)]) (.leaf false [(4, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_639 : checkTree
    ⟨-750000, -625000, 250000, 500000, 1121250, 1207500, -500000, -250000⟩
    (.split 1 (375000)
      (.split 3 (-375000)
        (.leaf false [(4, 0, 2), (8, 0, 2)])
        (.leaf false [(4, 0, 2), (8, 0, 2)]))
      (.split 3 (-375000)
        (.leaf false [(4, 0, 2), (8, 0, 2)])
        (.leaf false [(4, 0, 2), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_651 : checkTree
    ⟨-1000000, -875000, 0, 125000, 1293750, 1336875, -500000, -375000⟩
    (.split 0 (-937500)
      (.split 1 (62500)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.split 3 (-437500) (.leaf false [(8, 0, 2)]) (.leaf false [(4, 0, 2), (8, 0, 2)])))
      (.leaf false [(4, 2, 1), (8, 0, 2)]))
    = true := by
  decide +kernel

lemma sub_678 : checkTree
    ⟨-750000, -500000, 250000, 500000, 1207500, 1380000, -500000, -250000⟩
    (.split 2 (1293750)
      (.split 0 (-625000)
        (.split 1 (375000)
          (.split 3 (-375000) (.leaf false [(4, 0, 2), (8, 0, 2)]) (.leaf false [(4, 0, 2)]))
          (.split 3 (-375000) (.leaf false [(4, 0, 2), (8, 0, 2)]) (.leaf false [(4, 0, 2)])))
        (.split 1 (375000) (.prune 2) (.leaf false [(4, 0, 2), (8, 0, 2)])))
      (.split 0 (-625000)
        (.split 1 (375000)
          (.prune 2)
          (.split 3 (-375000) (.leaf false [(4, 0, 2)]) (.leaf false [(4, 0, 2)])))
        (.prune 2)))
    = true := by
  decide +kernel

end Depth1.Cover.S17
end
