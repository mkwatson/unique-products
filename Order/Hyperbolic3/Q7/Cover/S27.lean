/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S27`

Verified subtrees (`12` subtrees, kernel weight `432`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S27

open Depth1.CoverCheck

lemma sub_39 : checkTree
    ⟨-750000, -625000, -250000, 0, 948750, 1035000, -750000, -500000⟩
    (.split 1 (-125000)
      (.leaf false [(4, 2, 1), (8, 0, 2), (14, 2, 0)])
      (.split 3 (-625000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_83 : checkTree
    ⟨-750000, -625000, -500000, -250000, 862500, 948750, -500000, -250000⟩
    (.split 1 (-375000)
      (.split 3 (-375000)
        (.leaf false [(8, 0, 2)])
        (.split 2 (905625)
          (.leaf false [(8, 2, 0)])
          (.split 0 (-687500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 0, 2)]))))
      (.split 3 (-375000)
        (.leaf false [(8, 0, 2)])
        (.split 2 (905625)
          (.split 0 (-687500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 0, 2)]))
          (.split 0 (-687500)
            (.split 1 (-312500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
            (.leaf false [(8, 0, 2)])))))
    = true := by
  decide +kernel

lemma sub_211 : checkTree
    ⟨-875000, -750000, -250000, 0, 1121250, 1207500, -500000, -250000⟩
    (.split 1 (-125000)
      (.split 3 (-375000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 3 (-375000)
        (.split 2 (1164375)
          (.leaf false [(4, 2, 1), (8, 0, 2)])
          (.leaf false [(4, 2, 1), (8, 0, 2)]))
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_229 : checkTree
    ⟨-625000, -500000, -250000, 0, 1035000, 1121250, -500000, -250000⟩
    (.split 1 (-125000)
      (.split 3 (-375000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 3 (-375000)
        (.split 2 (1078125)
          (.split 0 (-562500)
            (.leaf false [(4, 0, 2), (8, 0, 2)])
            (.split 1 (-62500) (.prune 3) (.prune 3)))
          (.split 0 (-562500) (.leaf false [(4, 0, 2), (8, 0, 2)]) (.prune 2)))
        (.split 2 (1078125)
          (.split 0 (-562500)
            (.leaf false [(4, 0, 2), (8, 0, 2)])
            (.split 1 (-62500) (.prune 3) (.prune 3)))
          (.split 0 (-562500) (.leaf false [(4, 0, 2), (8, 0, 2)]) (.prune 2)))))
    = true := by
  decide +kernel

lemma sub_231 : checkTree
    ⟨-750000, -625000, -250000, 0, 1035000, 1121250, -250000, 0⟩
    (.split 1 (-125000)
      (.split 3 (-125000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 3 (-125000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2), (16, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_240 : checkTree
    ⟨-1000000, -875000, -375000, -250000, 1293750, 1380000, -375000, -250000⟩
    (.split 2 (1336875)
      (.leaf false [(4, 2, 1), (8, 0, 2)])
      (.split 0 (-937500)
        (.split 1 (-312500)
          (.leaf false [(4, 2, 1), (8, 0, 2)])
          (.leaf false [(4, 2, 1), (8, 0, 2)]))
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_279 : checkTree
    ⟨-500000, 0, -1000000, -500000, 1207500, 1380000, -1000000, -500000⟩
    (.split 0 (-250000)
      (.split 1 (-750000)
        (.split 3 (-750000)
          (.split 2 (1293750) (.leaf true []) (.leaf true []))
          (.split 2 (1293750)
            (.leaf true [])
            (.split 0 (-375000) (.leaf true []) (.leaf true []))))
        (.split 3 (-750000)
          (.split 2 (1293750)
            (.split 0 (-375000)
              (.split 1 (-625000) (.leaf true []) (.leaf true [(2, 1, 2)]))
              (.leaf false [(5, 2, 0)]))
            (.split 0 (-375000) (.split 1 (-625000) (.leaf true []) (.prune 2)) (.prune 2)))
          (.split 2 (1293750)
            (.split 0 (-375000)
              (.split 1 (-625000) (.leaf true []) (.leaf false [(4, 0, 2), (5, 2, 0)]))
              (.split 1 (-625000) (.leaf false []) (.prune 2)))
            (.split 0 (-375000)
              (.split 1 (-625000) (.leaf true [(2, 1, 2)]) (.prune 2))
              (.prune 2)))))
      (.split 1 (-750000) (.split 3 (-750000) (.leaf false []) (.leaf true [])) (.prune 3)))
    = true := by
  decide +kernel

lemma sub_328 : checkTree
    ⟨-1000000, -875000, -250000, 0, 948750, 1035000, 0, 250000⟩
    (.split 1 (-125000)
      (.split 3 (125000) (.leaf false [(8, 0, 2), (9, 0, 2)]) (.leaf false [(9, 0, 2)]))
      (.split 3 (125000) (.leaf false [(8, 0, 2), (9, 0, 2)]) (.leaf false [(9, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_395 : checkTree
    ⟨-750000, -500000, -750000, -500000, 1035000, 1207500, 250000, 500000⟩
    (.split 2 (1121250)
      (.split 0 (-625000)
        (.split 1 (-625000)
          (.leaf true [(7, 2, 0)])
          (.split 3 (375000) (.leaf true []) (.leaf true [])))
        (.split 1 (-625000)
          (.leaf true [(7, 2, 0)])
          (.split 3 (375000) (.leaf false []) (.leaf true [(141, 1, 2)]))))
      (.split 0 (-625000)
        (.split 1 (-625000)
          (.leaf true [(7, 2, 0)])
          (.split 3 (375000) (.leaf true []) (.leaf true [])))
        (.split 1 (-625000)
          (.leaf true [])
          (.split 3 (375000) (.leaf false []) (.leaf false [])))))
    = true := by
  decide +kernel

lemma sub_549 : checkTree
    ⟨-750000, -500000, 250000, 500000, 948750, 1035000, -250000, 0⟩
    (.split 0 (-625000)
      (.split 1 (375000)
        (.split 3 (-125000) (.leaf false [(4, 1, 2), (8, 0, 2)]) (.leaf false [(4, 1, 2)]))
        (.leaf false [(4, 1, 2), (8, 0, 2), (9, 0, 2)]))
      (.split 1 (375000) (.leaf false [(4, 1, 2), (8, 0, 2)]) (.leaf false [(4, 1, 2)])))
    = true := by
  decide +kernel

lemma sub_581 : checkTree
    ⟨-750000, -500000, 250000, 500000, 1121250, 1207500, -1000000, -750000⟩
    (.split 0 (-625000)
      (.split 1 (375000)
        (.leaf false [(8, 2, 0)])
        (.split 3 (-875000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
      (.split 1 (375000)
        (.leaf false [(4, 0, 2), (8, 2, 0)])
        (.split 3 (-875000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_699 : checkTree
    ⟨-750000, -500000, 750000, 1000000, 1207500, 1380000, -1000000, -750000⟩
    (.split 2 (1293750)
      (.split 0 (-625000)
        (.split 1 (875000) (.leaf false [(8, 2, 1)]) (.prune 0))
        (.split 1 (875000) (.leaf false [(8, 2, 1)]) (.prune 0)))
      (.split 0 (-625000)
        (.split 1 (875000)
          (.split 3 (-875000) (.leaf false []) (.leaf false [(8, 2, 1)]))
          (.prune 0))
        (.split 1 (875000) (.split 3 (-875000) (.leaf false []) (.leaf false [])) (.prune 0))))
    = true := by
  decide +kernel

end Depth1.Cover.S27
end
