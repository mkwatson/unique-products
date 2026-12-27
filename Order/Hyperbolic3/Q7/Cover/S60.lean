/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S60`

Verified subtrees (`13` subtrees, kernel weight `432`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S60

open Depth1.CoverCheck

lemma sub_81 : checkTree
    ⟨-875000, -750000, -250000, -125000, 948750, 1035000, -250000, 0⟩
    (.split 3 (-125000)
      (.split 2 (991875)
        (.split 0 (-812500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
        (.split 0 (-812500)
          (.split 1 (-187500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 0, 2)]))
          (.leaf false [(8, 0, 2)])))
      (.leaf false [(8, 0, 2)]))
    = true := by
  decide +kernel

lemma sub_94 : checkTree
    ⟨-625000, -500000, -250000, 0, 862500, 948750, -500000, -250000⟩
    (.split 1 (-125000)
      (.split 3 (-375000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 3 (-375000)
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
            (.leaf false [(4, 2, 1), (8, 0, 2)])
            (.split 1 (-62500) (.prune 3) (.prune 3))))))
    = true := by
  decide +kernel

lemma sub_115 : checkTree
    ⟨-750000, -500000, -1000000, -500000, 1207500, 1380000, -1000000, -500000⟩
    (.split 1 (-750000)
      (.split 3 (-750000)
        (.split 2 (1293750)
          (.split 0 (-625000) (.leaf true []) (.leaf true []))
          (.leaf true []))
        (.split 2 (1293750)
          (.split 0 (-625000) (.leaf true []) (.leaf true []))
          (.split 0 (-625000) (.leaf true []) (.leaf true []))))
      (.split 3 (-750000)
        (.split 2 (1293750)
          (.split 0 (-625000)
            (.split 1 (-625000) (.leaf true []) (.leaf true []))
            (.split 1 (-625000) (.leaf true []) (.leaf true [])))
          (.split 0 (-625000)
            (.split 1 (-625000)
              (.leaf true [])
              (.split 3 (-875000) (.leaf true []) (.leaf true [])))
            (.split 1 (-625000) (.leaf true []) (.prune 2))))
        (.split 2 (1293750)
          (.split 0 (-625000)
            (.split 1 (-625000)
              (.split 3 (-625000) (.leaf false []) (.leaf false []))
              (.split 3 (-625000) (.leaf false []) (.leaf false [])))
            (.split 1 (-625000)
              (.split 3 (-625000) (.leaf false []) (.leaf false []))
              (.split 3 (-625000) (.leaf false []) (.leaf false [(4, 0, 1)]))))
          (.split 0 (-625000)
            (.split 1 (-625000)
              (.split 3 (-625000) (.leaf true []) (.leaf false []))
              (.split 3 (-625000) (.leaf false []) (.leaf false [(4, 2, 1)])))
            (.split 1 (-625000) (.leaf true []) (.prune 2))))))
    = true := by
  decide +kernel

lemma sub_126 : checkTree
    ⟨-750000, -625000, -750000, -500000, 1035000, 1121250, -250000, 0⟩
    (.split 1 (-625000)
      (.split 3 (-125000)
        (.split 2 (1078125)
          (.split 0 (-687500)
            (.split 1 (-687500)
              (.leaf true [])
              (.split 3 (-187500) (.leaf true []) (.leaf true [])))
            (.leaf false [(8, 0, 2)]))
          (.leaf false [(8, 0, 2)]))
        (.split 2 (1078125)
          (.leaf false [(8, 2, 0)])
          (.split 0 (-687500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 0, 2)]))))
      (.split 3 (-125000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.split 2 (1078125)
          (.split 0 (-687500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 0, 2)]))
          (.leaf false [(8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_141 : checkTree
    ⟨-750000, -500000, -1000000, -750000, 1293750, 1380000, -250000, 0⟩
    (.split 0 (-625000)
      (.split 1 (-875000)
        (.prune 0)
        (.split 3 (-125000)
          (.leaf false [(4, 2, 1), (8, 0, 2)])
          (.leaf false [(4, 2, 1), (8, 0, 2)])))
      (.split 1 (-875000)
        (.prune 0)
        (.split 3 (-125000) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 2, 1), (8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_218 : checkTree
    ⟨-1000000, -875000, -125000, 0, 1121250, 1207500, -250000, 0⟩
    (.split 3 (-125000)
      (.split 2 (1164375)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.leaf false [(4, 2, 1), (8, 0, 2)]))
    = true := by
  decide +kernel

lemma sub_273 : checkTree
    ⟨-750000, -500000, -500000, -250000, 1293750, 1380000, -250000, 0⟩
    (.split 0 (-625000)
      (.split 1 (-375000)
        (.split 3 (-125000)
          (.split 2 (1336875) (.leaf false [(4, 2, 1)]) (.prune 2))
          (.leaf false [(4, 2, 1)]))
        (.prune 2))
      (.prune 2))
    = true := by
  decide +kernel

lemma sub_425 : checkTree
    ⟨-750000, -500000, -500000, -250000, 1121250, 1207500, 0, 250000⟩
    (.split 0 (-625000)
      (.split 1 (-375000)
        (.split 3 (125000) (.leaf false [(4, 2, 1), (8, 0, 2)]) (.leaf false []))
        (.split 3 (125000) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 1, 2)])))
      (.split 1 (-375000)
        (.split 3 (125000) (.leaf false [(4, 2, 1), (8, 0, 2)]) (.leaf false [(4, 2, 1)]))
        (.split 3 (125000) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 1, 2)]))))
    = true := by
  decide +kernel

lemma sub_478 : checkTree
    ⟨-750000, -500000, -500000, -250000, 1207500, 1380000, 750000, 1000000⟩
    (.split 2 (1293750)
      (.split 0 (-625000)
        (.split 1 (-375000)
          (.split 3 (875000) (.leaf false [(2, 2, 0)]) (.leaf false [(2, 2, 0), (17, 0, 2)]))
          (.split 3 (875000) (.leaf false [(2, 2, 0)]) (.leaf false [(2, 2, 1)])))
        (.split 1 (-375000) (.leaf false [(2, 2, 0)]) (.prune 2)))
      (.split 0 (-625000)
        (.split 1 (-375000)
          (.split 3 (875000) (.leaf false [(2, 2, 0)]) (.leaf false [(2, 2, 0)]))
          (.prune 2))
        (.prune 2)))
    = true := by
  decide +kernel

lemma sub_486 : checkTree
    ⟨-250000, 0, -1000000, -500000, 1207500, 1380000, 0, 500000⟩
    (.split 1 (-750000)
      (.split 3 (250000)
        (.split 2 (1293750)
          (.split 0 (-125000) (.split 1 (-875000) (.prune 4) (.prune 3)) (.prune 3))
          (.split 0 (-125000) (.leaf true [(3, 2, 0)]) (.prune 3)))
        (.split 2 (1293750) (.leaf true []) (.leaf true [])))
      (.prune 3))
    = true := by
  decide +kernel

lemma sub_505 : checkTree
    ⟨-750000, -625000, 0, 250000, 862500, 948750, -750000, -500000⟩
    (.split 1 (125000)
      (.split 3 (-625000)
        (.leaf false [(8, 2, 0)])
        (.split 2 (905625) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 0, 2)])))
      (.split 3 (-625000) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 1)])))
    = true := by
  decide +kernel

lemma sub_530 : checkTree
    ⟨-875000, -750000, 0, 250000, 948750, 1035000, -250000, 0⟩
    (.split 1 (125000)
      (.split 3 (-125000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 3 (-125000)
        (.leaf false [(4, 0, 2), (8, 0, 2)])
        (.leaf false [(4, 1, 2), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_727 : checkTree
    ⟨-1000000, -750000, 0, 250000, 862500, 948750, 0, 250000⟩
    (.split 0 (-875000)
      (.split 1 (125000)
        (.split 3 (125000)
          (.leaf false [(8, 0, 2), (9, 0, 2), (138, 1, 2)])
          (.leaf false [(9, 0, 2), (138, 1, 2)]))
        (.split 3 (125000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)])))
      (.split 1 (125000)
        (.split 3 (125000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
        (.split 3 (125000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))))
    = true := by
  decide +kernel

end Depth1.Cover.S60
end
