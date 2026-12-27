/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S26`

Verified subtrees (`12` subtrees, kernel weight `432`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S26

open Depth1.CoverCheck

lemma sub_10 : checkTree
    ⟨-1000000, -750000, -1000000, -500000, 862500, 1035000, -1000000, -500000⟩
    (.split 1 (-750000)
      (.prune 0)
      (.split 3 (-750000)
        (.split 2 (948750)
          (.split 0 (-875000)
            (.prune 1)
            (.split 1 (-625000) (.prune 1) (.leaf true [(9, 1, 0)])))
          (.split 0 (-875000)
            (.split 1 (-625000) (.prune 0) (.prune 0))
            (.split 1 (-625000)
              (.split 3 (-875000) (.leaf true []) (.leaf true []))
              (.leaf true [(9, 1, 0)]))))
        (.split 2 (948750)
          (.split 0 (-875000)
            (.prune 1)
            (.split 1 (-625000)
              (.prune 1)
              (.split 3 (-625000) (.leaf false []) (.leaf false [(8, 0, 1)]))))
          (.split 0 (-875000)
            (.split 1 (-625000) (.prune 0) (.prune 0))
            (.split 1 (-625000) (.leaf true [(6, 0, 2)]) (.leaf true [(6, 1, 0)]))))))
    = true := by
  decide +kernel

lemma sub_18 : checkTree
    ⟨-750000, -500000, -1000000, -750000, 862500, 1035000, -500000, 0⟩
    (.split 3 (-250000)
      (.split 2 (948750)
        (.split 0 (-625000) (.prune 1) (.prune 1))
        (.split 0 (-625000)
          (.split 1 (-875000) (.prune 0) (.leaf true [(6, 1, 2)]))
          (.split 1 (-875000)
            (.prune 0)
            (.split 3 (-375000) (.leaf false []) (.leaf true [])))))
      (.split 2 (948750)
        (.split 0 (-625000) (.prune 1) (.prune 1))
        (.split 0 (-625000)
          (.split 1 (-875000) (.prune 0) (.leaf true [(6, 1, 2)]))
          (.split 1 (-875000)
            (.prune 0)
            (.split 3 (-125000) (.leaf true []) (.leaf false [(8, 2, 0)]))))))
    = true := by
  decide +kernel

lemma sub_47 : checkTree
    ⟨-625000, -500000, -375000, -250000, 776250, 862500, -250000, 0⟩
    (.split 3 (-125000)
      (.split 2 (819375)
        (.split 0 (-562500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)]))
        (.split 0 (-562500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 0, 2)])))
      (.split 2 (819375)
        (.split 0 (-562500)
          (.split 1 (-312500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)]))
          (.leaf false [(8, 2, 0)]))
        (.split 0 (-562500)
          (.split 1 (-312500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
          (.leaf false [(8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_114 : checkTree
    ⟨-1000000, -750000, -1000000, -500000, 1207500, 1380000, -1000000, -500000⟩
    (.split 1 (-750000)
      (.prune 0)
      (.split 3 (-750000)
        (.split 2 (1293750)
          (.split 0 (-875000)
            (.split 1 (-625000) (.prune 0) (.prune 0))
            (.split 1 (-625000) (.leaf true []) (.leaf true [(17, 2, 0)])))
          (.split 0 (-875000)
            (.split 1 (-625000) (.prune 0) (.prune 0))
            (.split 1 (-625000)
              (.leaf true [])
              (.split 3 (-875000) (.leaf true []) (.leaf true [])))))
        (.split 2 (1293750)
          (.split 0 (-875000)
            (.split 1 (-625000) (.prune 0) (.prune 0))
            (.split 1 (-625000)
              (.split 3 (-625000) (.leaf true []) (.leaf false [(153, 0, 1)]))
              (.split 3 (-625000)
                (.leaf true [])
                (.split 2 (1250625) (.leaf false [(153, 0, 1)]) (.leaf false [])))))
          (.split 0 (-875000)
            (.split 1 (-625000) (.prune 0) (.prune 0))
            (.split 1 (-625000)
              (.split 3 (-625000)
                (.leaf true [])
                (.split 2 (1336875) (.leaf false [(153, 0, 1)]) (.leaf false [])))
              (.split 3 (-625000) (.leaf true []) (.leaf false [(4, 2, 1)])))))))
    = true := by
  decide +kernel

lemma sub_219 : checkTree
    ⟨-875000, -750000, -250000, 0, 1121250, 1207500, -250000, 0⟩
    (.split 1 (-125000)
      (.split 3 (-125000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 3 (-125000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2), (16, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_237 : checkTree
    ⟨-875000, -750000, -500000, -250000, 1207500, 1293750, -500000, -250000⟩
    (.split 1 (-375000)
      (.split 3 (-375000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 3 (-375000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_327 : checkTree
    ⟨-875000, -750000, -250000, 0, 862500, 948750, 0, 250000⟩
    (.split 1 (-125000)
      (.split 3 (125000) (.leaf false [(8, 0, 2), (9, 0, 2)]) (.leaf false [(9, 0, 2)]))
      (.split 3 (125000) (.leaf false [(8, 0, 2), (9, 0, 2)]) (.leaf false [(9, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_389 : checkTree
    ⟨-1000000, -750000, -750000, -500000, 1035000, 1207500, 0, 250000⟩
    (.split 2 (1121250)
      (.split 0 (-875000)
        (.split 1 (-625000) (.prune 0) (.prune 0))
        (.split 1 (-625000)
          (.split 3 (125000) (.leaf false [(8, 2, 0)]) (.leaf true [(7, 1, 2)]))
          (.split 3 (125000)
            (.split 2 (1078125) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)]))
            (.leaf true [(3, 1, 2), (7, 1, 2)]))))
      (.split 0 (-875000)
        (.split 1 (-625000) (.prune 0) (.prune 0))
        (.split 1 (-625000)
          (.split 3 (125000)
            (.split 2 (1164375) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 0, 2)]))
            (.leaf true [(3, 1, 2)]))
          (.split 3 (125000) (.leaf false [(8, 0, 2)]) (.leaf true [(3, 1, 2)])))))
    = true := by
  decide +kernel

lemma sub_442 : checkTree
    ⟨-1000000, -875000, -125000, 0, 1207500, 1293750, 125000, 250000⟩
    (.split 2 (1250625)
      (.split 0 (-937500)
        (.leaf false [(16, 2, 1), (29, 2, 0), (152, 2, 0)])
        (.leaf false [(16, 2, 1)]))
      (.split 0 (-937500)
        (.leaf false [(16, 2, 1), (29, 0, 2), (152, 2, 0)])
        (.split 1 (-62500) (.leaf false [(16, 0, 2)]) (.leaf false [(16, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_571 : checkTree
    ⟨-1000000, -750000, 250000, 500000, 1035000, 1121250, -1000000, -750000⟩
    (.split 0 (-875000)
      (.split 1 (375000)
        (.leaf false [(8, 2, 0), (14, 0, 2)])
        (.split 3 (-875000) (.leaf false [(8, 0, 1)]) (.leaf false [(8, 2, 0)])))
      (.split 1 (375000)
        (.leaf false [(8, 2, 0)])
        (.split 3 (-875000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 2, 0)]))))
    = true := by
  decide +kernel

lemma sub_747 : checkTree
    ⟨-875000, -750000, 0, 250000, 862500, 948750, 500000, 750000⟩
    (.split 1 (125000)
      (.split 3 (625000)
        (.split 2 (905625)
          (.split 0 (-812500) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
          (.leaf false [(9, 0, 2)]))
        (.leaf false [(9, 1, 2)]))
      (.split 3 (625000)
        (.split 2 (905625)
          (.split 0 (-812500) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 1, 2)]))
          (.split 0 (-812500) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)])))
        (.leaf false [(9, 1, 2)])))
    = true := by
  decide +kernel

lemma sub_754 : checkTree
    ⟨-750000, -500000, 0, 250000, 948750, 1035000, 500000, 750000⟩
    (.split 0 (-625000)
      (.split 1 (125000) (.leaf false [(9, 1, 2)]) (.leaf false [(9, 1, 2), (17, 2, 0)]))
      (.split 1 (125000)
        (.split 3 (625000)
          (.split 2 (991875)
            (.split 0 (-562500) (.leaf false []) (.prune 3))
            (.split 0 (-562500) (.leaf false []) (.prune 3)))
          (.split 2 (991875)
            (.split 0 (-562500) (.leaf false []) (.prune 3))
            (.split 0 (-562500) (.leaf false []) (.prune 3))))
        (.leaf false [(17, 0, 2)])))
    = true := by
  decide +kernel

end Depth1.Cover.S26
end
