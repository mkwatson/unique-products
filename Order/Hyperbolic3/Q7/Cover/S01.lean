/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S01`

Verified subtrees (`12` subtrees, kernel weight `432`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S01

open Depth1.CoverCheck

lemma sub_173 : checkTree
    ⟨-1000000, -875000, -250000, 0, 1207500, 1293750, -750000, -500000⟩
    (.split 1 (-125000)
      (.split 3 (-625000)
        (.leaf false [(8, 0, 2), (153, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 3 (-625000) (.leaf false [(8, 0, 2)]) (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_260 : checkTree
    ⟨-875000, -750000, -250000, 0, 1293750, 1380000, -500000, -250000⟩
    (.split 1 (-125000)
      (.split 3 (-375000)
        (.split 2 (1336875) (.leaf false [(4, 2, 1), (8, 0, 2)]) (.prune 2))
        (.split 2 (1336875)
          (.split 0 (-812500) (.leaf false [(4, 2, 1), (8, 0, 2)]) (.prune 2))
          (.prune 2)))
      (.split 3 (-375000)
        (.split 2 (1336875) (.leaf false [(4, 2, 1), (8, 0, 2)]) (.prune 2))
        (.split 2 (1336875)
          (.split 0 (-812500) (.leaf false [(4, 2, 1), (8, 0, 2)]) (.prune 2))
          (.prune 2))))
    = true := by
  decide +kernel

lemma sub_297 : checkTree
    ⟨-750000, -500000, -750000, -500000, 948750, 1035000, 0, 250000⟩
    (.split 0 (-625000)
      (.split 1 (-625000)
        (.split 3 (125000) (.leaf false [(8, 2, 0)]) (.leaf true []))
        (.split 3 (125000) (.leaf false [(8, 2, 0)]) (.leaf true [(3, 1, 2), (7, 1, 2)])))
      (.split 1 (-625000)
        (.split 3 (125000) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 0, 2)]))
        (.split 3 (125000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_299 : checkTree
    ⟨-750000, -500000, -750000, -500000, 948750, 1035000, 250000, 500000⟩
    (.split 0 (-625000)
      (.split 1 (-625000)
        (.leaf true [(7, 2, 0)])
        (.split 3 (375000) (.leaf true [(7, 1, 2)]) (.leaf false [(9, 0, 2)])))
      (.split 1 (-625000)
        (.leaf true [(7, 2, 0)])
        (.split 3 (375000) (.leaf true [(7, 1, 2)]) (.leaf true [(7, 2, 0)]))))
    = true := by
  decide +kernel

lemma sub_311 : checkTree
    ⟨-625000, -500000, -500000, -250000, 776250, 862500, 250000, 500000⟩
    (.split 1 (-375000)
      (.split 3 (375000)
        (.split 2 (819375) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
        (.split 2 (819375)
          (.split 0 (-562500)
            (.split 1 (-437500) (.prune 1) (.prune 1))
            (.leaf false [(9, 0, 2)]))
          (.leaf false [(9, 0, 2)])))
      (.split 3 (375000)
        (.leaf false [(9, 0, 2)])
        (.split 2 (819375)
          (.split 0 (-562500) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
          (.leaf false [(9, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_410 : checkTree
    ⟨-1000000, -875000, -500000, -250000, 1035000, 1121250, 250000, 500000⟩
    (.split 1 (-375000)
      (.leaf true [(7, 2, 0), (15, 1, 2), (27, 2, 0)])
      (.split 3 (375000) (.leaf false [(9, 0, 2), (16, 2, 1)]) (.leaf false [(9, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_430 : checkTree
    ⟨-750000, -500000, -250000, 0, 1035000, 1207500, 250000, 500000⟩
    (.split 2 (1121250)
      (.split 0 (-625000)
        (.split 1 (-125000)
          (.split 3 (375000) (.leaf false [(16, 0, 2)]) (.leaf false [(2, 2, 0), (9, 0, 2)]))
          (.split 3 (375000) (.leaf false [(16, 0, 2)]) (.leaf false [(2, 2, 0)])))
        (.split 1 (-125000)
          (.split 3 (375000) (.leaf false []) (.leaf false []))
          (.split 3 (375000)
            (.split 2 (1078125)
              (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3)))
              (.split 0 (-562500) (.leaf false []) (.prune 2)))
            (.split 2 (1078125)
              (.split 0 (-562500)
                (.leaf false [(2, 2, 0)])
                (.split 1 (-62500) (.prune 3) (.prune 3)))
              (.split 0 (-562500) (.leaf false [(2, 2, 0)]) (.prune 2))))))
      (.split 0 (-625000)
        (.split 1 (-125000)
          (.split 3 (375000) (.leaf false []) (.leaf false [(2, 2, 0)]))
          (.split 3 (375000) (.leaf false []) (.leaf false [(2, 2, 0)])))
        (.split 1 (-125000) (.leaf false [(2, 2, 0)]) (.prune 2))))
    = true := by
  decide +kernel

lemma sub_563 : checkTree
    ⟨-750000, -500000, 500000, 750000, 948750, 1035000, -250000, 0⟩
    (.split 0 (-625000)
      (.split 1 (625000)
        (.leaf false [(4, 1, 2), (9, 0, 2), (34, 0, 2)])
        (.leaf false [(4, 1, 2), (9, 0, 2), (34, 0, 2)]))
      (.split 1 (625000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_661 : checkTree
    ⟨-1000000, -875000, 0, 125000, 1293750, 1380000, -250000, 0⟩
    (.split 3 (-125000)
      (.split 2 (1336875)
        (.split 0 (-937500)
          (.leaf false [(4, 0, 2), (8, 0, 2)])
          (.leaf false [(4, 0, 2), (8, 0, 2)]))
        (.split 0 (-937500) (.leaf false [(4, 2, 1), (8, 0, 2)]) (.leaf false [(4, 2, 1)])))
      (.split 2 (1336875)
        (.leaf false [(4, 2, 1)])
        (.split 0 (-937500) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 2, 1)]))))
    = true := by
  decide +kernel

lemma sub_720 : checkTree
    ⟨-1000000, -750000, 0, 500000, 690000, 862500, 0, 500000⟩
    (.split 1 (250000)
      (.split 3 (250000)
        (.split 2 (776250)
          (.prune 1)
          (.split 0 (-875000)
            (.prune 1)
            (.split 1 (125000)
              (.split 3 (125000)
                (.leaf false [(8, 0, 2), (9, 0, 2)])
                (.split 2 (819375) (.prune 1) (.leaf false [(9, 0, 2)])))
              (.prune 1))))
        (.split 2 (776250)
          (.prune 1)
          (.split 0 (-875000)
            (.prune 1)
            (.split 1 (125000)
              (.split 3 (375000)
                (.split 2 (819375) (.prune 1) (.leaf false [(9, 0, 2)]))
                (.leaf false [(9, 0, 2)]))
              (.prune 1)))))
      (.prune 1))
    = true := by
  decide +kernel

lemma sub_778 : checkTree
    ⟨-1000000, -875000, 125000, 250000, 1207500, 1293750, 0, 250000⟩
    (.split 3 (125000)
      (.split 2 (1250625) (.leaf false [(29, 2, 0)]) (.leaf false []))
      (.split 2 (1250625)
        (.split 0 (-937500)
          (.leaf false [(16, 2, 1)])
          (.split 1 (187500) (.leaf false []) (.leaf false [])))
        (.split 0 (-937500)
          (.split 1 (187500) (.leaf false []) (.leaf false []))
          (.split 1 (187500) (.leaf false []) (.leaf false [])))))
    = true := by
  decide +kernel

lemma sub_803 : checkTree
    ⟨-750000, -500000, 0, 500000, 1207500, 1380000, 500000, 1000000⟩
    (.split 1 (250000)
      (.split 3 (750000)
        (.split 2 (1293750)
          (.split 0 (-625000)
            (.split 1 (125000)
              (.split 3 (625000) (.leaf false [(2, 2, 1)]) (.leaf false [(2, 2, 1)]))
              (.leaf false [(2, 2, 1)]))
            (.prune 2))
          (.prune 2))
        (.split 2 (1293750)
          (.split 0 (-625000)
            (.split 1 (125000) (.leaf false [(2, 2, 1)]) (.leaf false []))
            (.prune 2))
          (.prune 2)))
      (.split 3 (750000)
        (.split 2 (1293750)
          (.split 0 (-625000)
            (.split 1 (375000) (.leaf false [(2, 2, 1)]) (.leaf false []))
            (.split 1 (375000) (.prune 2) (.leaf false [])))
          (.split 0 (-625000) (.split 1 (375000) (.prune 2) (.leaf false [])) (.prune 2)))
        (.split 2 (1293750)
          (.split 0 (-625000)
            (.leaf false [(6, 2, 0)])
            (.split 1 (375000) (.prune 2) (.leaf false [])))
          (.split 0 (-625000) (.leaf false [(2, 2, 1), (3, 2, 1), (6, 2, 0)]) (.prune 2)))))
    = true := by
  decide +kernel

end Depth1.Cover.S01
end
