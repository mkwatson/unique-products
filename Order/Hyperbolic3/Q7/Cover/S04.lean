/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S04`

Verified subtrees (`12` subtrees, kernel weight `431`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S04

open Depth1.CoverCheck

lemma sub_14 : checkTree
    ⟨-1000000, -500000, -1000000, -500000, 690000, 862500, -500000, 0⟩
    (.split 0 (-750000)
      (.prune 1)
      (.split 1 (-750000)
        (.prune 1)
        (.split 3 (-250000)
          (.split 2 (776250)
            (.prune 1)
            (.split 0 (-625000)
              (.prune 1)
              (.split 1 (-625000)
                (.prune 1)
                (.split 3 (-375000) (.leaf true []) (.leaf false [(8, 2, 0)])))))
          (.split 2 (776250)
            (.prune 1)
            (.split 0 (-625000)
              (.prune 1)
              (.split 1 (-625000)
                (.prune 1)
                (.split 3 (-125000) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)]))))))))
    = true := by
  decide +kernel

lemma sub_122 : checkTree
    ⟨-875000, -750000, -625000, -500000, 1121250, 1207500, -125000, 0⟩
    (.split 2 (1164375)
      (.split 0 (-812500)
        (.split 1 (-562500)
          (.split 3 (-62500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
          (.split 3 (-62500) (.leaf false [(8, 0, 2)]) (.leaf true [])))
        (.leaf false [(8, 0, 2)]))
      (.split 0 (-812500)
        (.split 1 (-562500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.leaf false [(8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_270 : checkTree
    ⟨-875000, -750000, -250000, 0, 1293750, 1380000, -250000, 0⟩
    (.split 1 (-125000)
      (.split 3 (-125000)
        (.split 2 (1336875) (.leaf false [(4, 2, 1), (8, 0, 2)]) (.prune 2))
        (.split 2 (1336875) (.leaf false [(4, 2, 1)]) (.prune 2)))
      (.split 3 (-125000)
        (.split 2 (1336875)
          (.split 0 (-812500) (.leaf false [(4, 2, 1)]) (.prune 2))
          (.prune 2))
        (.split 2 (1336875) (.leaf false [(4, 2, 1)]) (.prune 2))))
    = true := by
  decide +kernel

lemma sub_334 : checkTree
    ⟨-625000, -500000, -500000, -250000, 862500, 948750, 0, 250000⟩
    (.split 1 (-375000)
      (.split 3 (125000)
        (.leaf false [(8, 2, 0)])
        (.leaf false [(8, 0, 2), (9, 0, 2), (16, 0, 2)]))
      (.split 3 (125000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2), (16, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_343 : checkTree
    ⟨-750000, -500000, -250000, 0, 862500, 948750, 250000, 500000⟩
    (.split 0 (-625000)
      (.split 1 (-125000)
        (.split 3 (375000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
        (.split 3 (375000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)])))
      (.split 1 (-125000)
        (.split 3 (375000) (.leaf false [(9, 0, 2), (16, 2, 1)]) (.leaf false [(9, 0, 2)]))
        (.split 3 (375000)
          (.split 2 (905625)
            (.split 0 (-562500)
              (.leaf false [(9, 0, 2)])
              (.split 1 (-62500) (.prune 3) (.prune 3)))
            (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3))))
          (.split 2 (905625)
            (.split 0 (-562500)
              (.leaf false [(9, 0, 2)])
              (.split 1 (-62500) (.prune 3) (.prune 3)))
            (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3)))))))
    = true := by
  decide +kernel

lemma sub_408 : checkTree
    ⟨-1000000, -875000, -500000, -250000, 1121250, 1207500, 0, 250000⟩
    (.split 1 (-375000)
      (.split 3 (125000) (.leaf true [(3, 1, 2)]) (.leaf true [(3, 1, 2)]))
      (.split 3 (125000)
        (.leaf true [(3, 1, 2)])
        (.split 2 (1164375)
          (.leaf false [(9, 0, 2), (16, 2, 1)])
          (.split 0 (-937500) (.leaf true []) (.leaf false [(16, 2, 1)])))))
    = true := by
  decide +kernel

lemma sub_482 : checkTree
    ⟨-500000, -250000, -750000, -500000, 1035000, 1207500, 250000, 500000⟩
    (.split 2 (1121250)
      (.split 0 (-375000)
        (.split 1 (-625000)
          (.leaf true [(3, 2, 1), (7, 2, 0)])
          (.leaf false [(8, 0, 2), (9, 0, 2)]))
        (.split 1 (-625000) (.leaf false [(8, 0, 2), (9, 0, 2)]) (.prune 3)))
      (.split 0 (-375000)
        (.split 1 (-625000) (.leaf true [(3, 2, 1)]) (.leaf false [(9, 0, 2)]))
        (.split 1 (-625000) (.leaf false [(8, 0, 1)]) (.prune 3))))
    = true := by
  decide +kernel

lemma sub_585 : checkTree
    ⟨-625000, -500000, 250000, 500000, 1121250, 1207500, -750000, -500000⟩
    (.split 1 (375000)
      (.split 3 (-625000)
        (.leaf false [(4, 0, 2), (8, 0, 2)])
        (.leaf false [(4, 0, 2), (8, 0, 2)]))
      (.split 3 (-625000)
        (.leaf false [(4, 0, 2), (8, 0, 2)])
        (.leaf false [(4, 0, 2), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_652 : checkTree
    ⟨-1000000, -875000, 0, 125000, 1336875, 1380000, -500000, -375000⟩
    (.split 0 (-937500)
      (.split 1 (62500)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.leaf false [(4, 2, 1), (8, 0, 2)]))
    = true := by
  decide +kernel

lemma sub_677 : checkTree
    ⟨-750000, -500000, 0, 250000, 1207500, 1380000, -500000, 0⟩
    (.split 3 (-250000)
      (.split 2 (1293750)
        (.split 0 (-625000)
          (.split 1 (125000)
            (.split 3 (-375000)
              (.split 2 (1250625) (.leaf false [(4, 0, 2), (8, 0, 2)]) (.prune 2))
              (.split 2 (1250625) (.leaf false [(4, 0, 2)]) (.prune 2)))
            (.split 3 (-375000)
              (.leaf false [(4, 0, 2), (8, 0, 2)])
              (.leaf false [(4, 0, 2)])))
          (.prune 2))
        (.prune 2))
      (.split 2 (1293750)
        (.split 0 (-625000)
          (.split 1 (125000)
            (.split 3 (-125000)
              (.split 2 (1250625)
                (.split 0 (-687500) (.leaf false [(4, 0, 2)]) (.prune 2))
                (.prune 2))
              (.split 2 (1250625) (.leaf false [(4, 1, 2)]) (.prune 2)))
            (.split 3 (-125000)
              (.split 2 (1250625)
                (.split 0 (-687500) (.leaf false [(4, 2, 1)]) (.prune 2))
                (.prune 2))
              (.leaf false [(4, 1, 2)])))
          (.prune 2))
        (.prune 2)))
    = true := by
  decide +kernel

lemma sub_756 : checkTree
    ⟨-750000, -500000, 250000, 500000, 862500, 1035000, 500000, 750000⟩
    (.split 2 (948750)
      (.split 0 (-625000)
        (.split 1 (375000) (.leaf false [(9, 1, 2)]) (.leaf false [(9, 1, 2)]))
        (.split 1 (375000) (.leaf false [(17, 0, 2)]) (.leaf false [])))
      (.split 0 (-625000)
        (.split 1 (375000)
          (.leaf false [(9, 1, 2), (17, 2, 0)])
          (.leaf false [(9, 1, 2), (17, 2, 0)]))
        (.leaf false [(17, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_800 : checkTree
    ⟨-1000000, -750000, 0, 250000, 1207500, 1380000, 750000, 1000000⟩
    (.split 2 (1293750)
      (.split 0 (-875000)
        (.split 1 (125000)
          (.split 3 (875000)
            (.split 2 (1250625)
              (.leaf false [(17, 0, 2), (150, 0, 2)])
              (.leaf false [(17, 0, 2), (150, 0, 2)]))
            (.leaf false [(17, 0, 2), (150, 0, 2)]))
          (.split 3 (875000) (.leaf false [(17, 0, 2)]) (.leaf false [])))
        (.split 1 (125000)
          (.split 3 (875000) (.leaf false []) (.leaf false []))
          (.leaf false [(22, 1, 2)])))
      (.split 0 (-875000)
        (.split 1 (125000)
          (.split 3 (875000) (.leaf false [(17, 0, 2), (150, 0, 2)]) (.leaf false []))
          (.split 3 (875000) (.leaf false []) (.leaf false [])))
        (.split 1 (125000)
          (.split 3 (875000) (.leaf false []) (.leaf false []))
          (.leaf false []))))
    = true := by
  decide +kernel

end Depth1.Cover.S04
end
