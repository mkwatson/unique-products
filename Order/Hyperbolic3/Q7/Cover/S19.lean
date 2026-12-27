/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S19`

Verified subtrees (`12` subtrees, kernel weight `429`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S19

open Depth1.CoverCheck

lemma sub_16 : checkTree
    ⟨-1000000, -750000, -750000, -500000, 862500, 1035000, -500000, -250000⟩
    (.split 2 (948750)
      (.split 0 (-875000)
        (.prune 1)
        (.split 1 (-625000)
          (.prune 1)
          (.split 3 (-375000) (.leaf false [(8, 0, 1)]) (.leaf false [(8, 2, 0)]))))
      (.split 0 (-875000)
        (.split 1 (-625000) (.prune 0) (.prune 0))
        (.split 1 (-625000)
          (.leaf true [(6, 1, 2)])
          (.split 3 (-375000) (.leaf false [(8, 2, 0)]) (.leaf true [(6, 1, 2)])))))
    = true := by
  decide +kernel

lemma sub_135 : checkTree
    ⟨-875000, -750000, -625000, -500000, 1207500, 1293750, -250000, 0⟩
    (.split 3 (-125000)
      (.split 2 (1250625)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 2 (1250625)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_236 : checkTree
    ⟨-1000000, -875000, -375000, -250000, 1207500, 1293750, -375000, -250000⟩
    (.split 2 (1250625)
      (.split 0 (-937500)
        (.split 1 (-312500)
          (.split 3 (-312500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
          (.leaf true [(6, 1, 2)]))
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 0 (-937500)
        (.split 1 (-312500) (.leaf true [(6, 1, 2)]) (.leaf false [(4, 2, 1), (8, 0, 2)]))
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_245 : checkTree
    ⟨-1000000, -875000, -500000, -375000, 1293750, 1380000, -250000, 0⟩
    (.split 3 (-125000)
      (.split 2 (1336875)
        (.split 0 (-937500)
          (.split 1 (-437500) (.prune 0) (.prune 0))
          (.leaf false [(4, 2, 1), (8, 0, 2)]))
        (.split 0 (-937500)
          (.split 1 (-437500) (.prune 0) (.prune 0))
          (.split 1 (-437500)
            (.leaf false [(4, 2, 1), (8, 0, 2)])
            (.leaf false [(4, 2, 1), (8, 0, 2)]))))
      (.split 2 (1336875) (.leaf true [(3, 1, 2), (6, 2, 0)]) (.leaf true [(3, 2, 0)])))
    = true := by
  decide +kernel

lemma sub_293 : checkTree
    ⟨-1000000, -750000, -750000, -500000, 862500, 1035000, 0, 250000⟩
    (.split 2 (948750)
      (.split 0 (-875000)
        (.prune 1)
        (.split 1 (-625000)
          (.prune 1)
          (.split 3 (125000) (.leaf true [(6, 1, 2)]) (.leaf true [(7, 1, 2)]))))
      (.split 0 (-875000)
        (.split 1 (-625000) (.prune 0) (.prune 0))
        (.split 1 (-625000)
          (.split 3 (125000) (.leaf false [(8, 2, 0)]) (.leaf true []))
          (.split 3 (125000) (.leaf true [(6, 1, 2)]) (.leaf true [(7, 1, 2)])))))
    = true := by
  decide +kernel

lemma sub_371 : checkTree
    ⟨-750000, -500000, -250000, 0, 862500, 1035000, 750000, 1000000⟩
    (.split 2 (948750)
      (.split 0 (-625000)
        (.split 1 (-125000) (.leaf false [(9, 1, 2)]) (.leaf false []))
        (.split 1 (-125000)
          (.leaf false [])
          (.split 3 (875000)
            (.split 2 (905625)
              (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3)))
              (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3))))
            (.split 2 (905625)
              (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3)))
              (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3)))))))
      (.split 0 (-625000)
        (.split 1 (-125000)
          (.leaf false [(9, 1, 2)])
          (.split 3 (875000) (.leaf false []) (.leaf false [])))
        (.split 1 (-125000)
          (.leaf false [(2, 2, 1), (17, 0, 2)])
          (.split 3 (875000)
            (.split 2 (991875)
              (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3)))
              (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3))))
            (.split 2 (991875)
              (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3)))
              (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3))))))))
    = true := by
  decide +kernel

lemma sub_373 : checkTree
    ⟨-500000, -250000, -1000000, -750000, 862500, 1035000, 0, 500000⟩
    (.split 3 (250000)
      (.split 2 (948750)
        (.split 0 (-375000)
          (.split 1 (-875000) (.prune 1) (.split 3 (125000) (.leaf true []) (.leaf true [])))
          (.split 1 (-875000) (.prune 4) (.split 3 (125000) (.leaf true []) (.leaf false []))))
        (.split 0 (-375000)
          (.split 1 (-875000) (.prune 4) (.leaf false [(8, 2, 0), (52, 0, 2)]))
          (.split 1 (-875000) (.prune 4) (.leaf false [(8, 2, 0)]))))
      (.split 2 (948750)
        (.split 0 (-375000)
          (.split 1 (-875000)
            (.prune 1)
            (.split 3 (375000) (.leaf true []) (.leaf false [(9, 1, 2)])))
          (.split 1 (-875000) (.prune 4) (.leaf false [(8, 2, 0), (9, 1, 2)])))
        (.split 0 (-375000)
          (.split 1 (-875000) (.prune 4) (.leaf true [(7, 1, 2)]))
          (.leaf true [(3, 2, 1), (7, 1, 2)]))))
    = true := by
  decide +kernel

lemma sub_417 : checkTree
    ⟨-1000000, -875000, -125000, 0, 1121250, 1207500, 0, 250000⟩
    (.split 3 (125000)
      (.leaf false [(4, 1, 2), (16, 2, 1)])
      (.split 2 (1164375)
        (.leaf false [(9, 0, 2), (16, 2, 1), (29, 2, 0)])
        (.leaf false [(16, 2, 1), (29, 2, 0)])))
    = true := by
  decide +kernel

lemma sub_548 : checkTree
    ⟨-750000, -500000, 250000, 500000, 862500, 948750, -250000, 0⟩
    (.split 0 (-625000)
      (.split 1 (375000)
        (.split 3 (-125000)
          (.leaf false [(4, 2, 1), (8, 0, 2)])
          (.leaf false [(4, 1, 2), (9, 0, 2)]))
        (.split 3 (-125000) (.leaf false [(4, 0, 2), (8, 0, 2)]) (.leaf false [(9, 0, 2)])))
      (.split 1 (375000)
        (.split 3 (-125000) (.leaf false [(4, 1, 2), (8, 0, 2)]) (.leaf false []))
        (.leaf false [(4, 1, 2), (8, 0, 2), (9, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_572 : checkTree
    ⟨-1000000, -750000, 250000, 500000, 1121250, 1207500, -1000000, -750000⟩
    (.split 0 (-875000)
      (.split 1 (375000)
        (.split 3 (-875000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.split 3 (-875000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 2, 1)])))
      (.split 1 (375000)
        (.split 3 (-875000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.split 3 (-875000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 2, 1)]))))
    = true := by
  decide +kernel

lemma sub_599 : checkTree
    ⟨-1000000, -875000, 250000, 375000, 1293750, 1380000, -750000, -625000⟩
    (.split 2 (1336875) (.leaf false [(8, 0, 2)]) (.leaf false [(4, 2, 1), (8, 0, 2)]))
    = true := by
  decide +kernel

lemma sub_650 : checkTree
    ⟨-875000, -750000, 125000, 250000, 1207500, 1293750, -500000, -250000⟩
    (.split 3 (-375000)
      (.split 2 (1250625)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 0, 2), (8, 0, 2)]))
      (.split 2 (1250625)
        (.leaf false [(4, 0, 2), (8, 0, 2)])
        (.leaf false [(4, 0, 2), (8, 0, 2)])))
    = true := by
  decide +kernel

end Depth1.Cover.S19
end
