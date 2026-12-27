/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S10`

Verified subtrees (`12` subtrees, kernel weight `430`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S10

open Depth1.CoverCheck

lemma sub_180 : checkTree
    ⟨-1000000, -875000, -500000, -250000, 1035000, 1121250, -500000, -250000⟩
    (.split 1 (-375000)
      (.split 3 (-375000) (.leaf true [(6, 1, 2)]) (.leaf true [(6, 1, 2)]))
      (.split 3 (-375000)
        (.split 2 (1078125)
          (.split 0 (-937500)
            (.leaf false [(8, 2, 1)])
            (.split 1 (-312500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
          (.split 0 (-937500)
            (.split 1 (-312500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 2, 1)]))
            (.split 1 (-312500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))))
        (.split 2 (1078125) (.leaf true [(6, 1, 2)]) (.leaf true [(6, 1, 2)]))))
    = true := by
  decide +kernel

lemma sub_325 : checkTree
    ⟨-1000000, -750000, -500000, -250000, 948750, 1035000, 250000, 500000⟩
    (.split 0 (-875000)
      (.split 1 (-375000)
        (.split 3 (375000) (.leaf true [(7, 2, 0)]) (.leaf true [(7, 2, 0)]))
        (.split 3 (375000)
          (.leaf false [(9, 0, 2), (138, 1, 2)])
          (.leaf false [(9, 0, 2), (138, 1, 2)])))
      (.split 1 (-375000)
        (.split 3 (375000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
        (.split 3 (375000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_362 : checkTree
    ⟨-1000000, -875000, -250000, 0, 862500, 948750, 500000, 750000⟩
    (.split 1 (-125000)
      (.split 3 (625000)
        (.leaf false [(9, 0, 2), (138, 1, 2)])
        (.split 2 (905625) (.prune 1) (.leaf false [(9, 0, 1)])))
      (.split 3 (625000)
        (.leaf false [(9, 0, 2)])
        (.split 2 (905625)
          (.prune 1)
          (.split 0 (-937500) (.prune 1) (.leaf false [(9, 0, 1)])))))
    = true := by
  decide +kernel

lemma sub_431 : checkTree
    ⟨-1000000, -875000, -500000, -250000, 1207500, 1293750, 0, 250000⟩
    (.split 1 (-375000)
      (.split 3 (125000) (.leaf true [(3, 1, 2)]) (.leaf true [(3, 1, 2)]))
      (.split 3 (125000)
        (.split 2 (1250625)
          (.leaf true [(3, 1, 2)])
          (.split 0 (-937500) (.leaf true [(3, 1, 2)]) (.leaf false [(4, 2, 1)])))
        (.split 2 (1250625)
          (.split 0 (-937500) (.leaf true []) (.leaf false [(16, 2, 1), (29, 2, 0)]))
          (.split 0 (-937500)
            (.leaf true [(151, 0, 2)])
            (.split 1 (-312500) (.leaf true []) (.leaf true [(151, 0, 2)]))))))
    = true := by
  decide +kernel

lemma sub_463 : checkTree
    ⟨-750000, -500000, -500000, -250000, 1035000, 1121250, 500000, 750000⟩
    (.split 0 (-625000)
      (.split 1 (-375000)
        (.split 3 (625000) (.leaf true []) (.leaf true []))
        (.split 3 (625000) (.leaf false [(2, 2, 0), (9, 0, 2)]) (.leaf false [(9, 1, 2)])))
      (.split 1 (-375000)
        (.leaf true [(15, 2, 0), (141, 2, 1)])
        (.leaf false [(2, 2, 0), (9, 1, 2)])))
    = true := by
  decide +kernel

lemma sub_464 : checkTree
    ⟨-750000, -500000, -500000, -250000, 1121250, 1207500, 500000, 750000⟩
    (.split 0 (-625000)
      (.split 1 (-375000)
        (.split 3 (625000) (.leaf true []) (.leaf true []))
        (.split 3 (625000) (.leaf false [(2, 2, 0)]) (.leaf false [(2, 2, 0), (9, 0, 2)])))
      (.split 1 (-375000)
        (.split 3 (625000) (.leaf false []) (.leaf false []))
        (.split 3 (625000) (.leaf false [(2, 2, 0)]) (.leaf false [(2, 2, 0)]))))
    = true := by
  decide +kernel

lemma sub_492 : checkTree
    ⟨-750000, -500000, 0, 250000, 690000, 862500, -1000000, -750000⟩
    (.split 2 (776250)
      (.split 0 (-625000)
        (.split 1 (125000) (.leaf false []) (.prune 1))
        (.split 1 (125000)
          (.split 3 (-875000)
            (.split 2 (733125)
              (.split 0 (-562500) (.leaf false []) (.prune 3))
              (.split 0 (-562500) (.leaf false []) (.prune 3)))
            (.split 2 (733125)
              (.split 0 (-562500) (.leaf false []) (.prune 3))
              (.split 0 (-562500) (.leaf false []) (.prune 3))))
          (.leaf false [(8, 2, 0)])))
      (.split 0 (-625000)
        (.leaf false [(8, 2, 0), (14, 2, 0)])
        (.split 1 (125000)
          (.split 3 (-875000)
            (.split 2 (819375)
              (.split 0 (-562500) (.leaf false []) (.prune 3))
              (.split 0 (-562500) (.leaf false []) (.prune 3)))
            (.split 2 (819375)
              (.split 0 (-562500) (.leaf false []) (.prune 3))
              (.split 0 (-562500) (.leaf false []) (.prune 3))))
          (.leaf false [(8, 2, 0)]))))
    = true := by
  decide +kernel

lemma sub_575 : checkTree
    ⟨-875000, -750000, 250000, 500000, 1121250, 1207500, -750000, -500000⟩
    (.split 1 (375000)
      (.split 3 (-625000)
        (.split 2 (1164375) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.split 2 (1164375)
          (.leaf false [(4, 2, 1), (8, 2, 1)])
          (.leaf false [(4, 2, 1), (8, 0, 2)])))
      (.split 3 (-625000) (.leaf false [(8, 2, 1)]) (.leaf false [(4, 2, 1), (8, 2, 1)])))
    = true := by
  decide +kernel

lemma sub_622 : checkTree
    ⟨-1000000, -875000, 250000, 500000, 1035000, 1121250, -500000, -250000⟩
    (.split 1 (375000)
      (.split 3 (-375000)
        (.split 2 (1078125) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
        (.split 2 (1078125) (.leaf false [(8, 2, 1)]) (.leaf false [(4, 0, 2), (8, 2, 1)])))
      (.split 3 (-375000) (.leaf false [(8, 2, 1)]) (.leaf false [(4, 0, 2), (8, 2, 1)])))
    = true := by
  decide +kernel

lemma sub_679 : checkTree
    ⟨-750000, -500000, 250000, 500000, 1207500, 1380000, -250000, 0⟩
    (.split 2 (1293750)
      (.split 0 (-625000)
        (.split 1 (375000)
          (.split 3 (-125000)
            (.split 2 (1250625)
              (.split 0 (-687500) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 1, 2)]))
              (.split 0 (-687500) (.leaf false [(4, 2, 1)]) (.prune 2)))
            (.leaf false []))
          (.split 3 (-125000)
            (.split 2 (1250625) (.leaf false [(4, 1, 2)]) (.leaf false [(4, 1, 2)]))
            (.leaf false [])))
        (.split 1 (375000) (.prune 2) (.leaf false [(4, 1, 2)])))
      (.split 0 (-625000)
        (.split 1 (375000)
          (.prune 2)
          (.split 3 (-125000)
            (.split 2 (1336875)
              (.split 0 (-687500) (.leaf false [(4, 1, 2)]) (.prune 2))
              (.prune 2))
            (.leaf false [])))
        (.prune 2)))
    = true := by
  decide +kernel

lemma sub_713 : checkTree
    ⟨-1000000, -750000, 500000, 750000, 1207500, 1380000, -250000, 0⟩
    (.split 2 (1293750)
      (.split 0 (-875000)
        (.split 1 (625000) (.prune 0) (.prune 0))
        (.split 1 (625000)
          (.split 3 (-125000) (.leaf false [(4, 2, 1)]) (.leaf false []))
          (.split 3 (-125000) (.leaf false [(4, 1, 2)]) (.leaf false []))))
      (.split 0 (-875000)
        (.split 1 (625000) (.prune 0) (.prune 0))
        (.split 1 (625000)
          (.split 3 (-125000)
            (.split 2 (1336875)
              (.leaf false [(4, 2, 1)])
              (.split 0 (-812500) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 1, 2)])))
            (.leaf false []))
          (.split 3 (-125000) (.leaf false [(4, 1, 2)]) (.leaf false [])))))
    = true := by
  decide +kernel

lemma sub_740 : checkTree
    ⟨-1000000, -750000, 0, 500000, 690000, 862500, 500000, 1000000⟩
    (.split 1 (250000)
      (.split 3 (750000)
        (.split 2 (776250)
          (.prune 1)
          (.split 0 (-875000)
            (.prune 1)
            (.split 1 (125000)
              (.split 3 (625000)
                (.split 2 (819375)
                  (.prune 1)
                  (.split 0 (-812500) (.prune 1) (.leaf false [(9, 0, 2)])))
                (.split 2 (819375) (.prune 1) (.leaf false [(9, 1, 2)])))
              (.prune 1))))
        (.split 2 (776250)
          (.prune 1)
          (.split 0 (-875000)
            (.prune 1)
            (.split 1 (125000) (.leaf false [(9, 1, 2)]) (.prune 1)))))
      (.prune 1))
    = true := by
  decide +kernel

end Depth1.Cover.S10
end
