/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S46`

Verified subtrees (`12` subtrees, kernel weight `431`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S46

open Depth1.CoverCheck

lemma sub_58 : checkTree
    ⟨-750000, -625000, -250000, -125000, 776250, 862500, -250000, 0⟩
    (.split 3 (-125000)
      (.split 2 (819375)
        (.split 0 (-687500)
          (.prune 1)
          (.split 1 (-187500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))
        (.split 0 (-687500)
          (.leaf false [(8, 2, 1)])
          (.split 1 (-187500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))))
      (.split 2 (819375) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))
    = true := by
  decide +kernel

lemma sub_207 : checkTree
    ⟨-1000000, -875000, -250000, -125000, 1164375, 1207500, -375000, -250000⟩
    (.split 0 (-937500)
      (.split 1 (-187500)
        (.split 3 (-312500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.split 3 (-312500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
      (.split 1 (-187500)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_214 : checkTree
    ⟨-875000, -750000, -250000, 0, 1035000, 1121250, -250000, 0⟩
    (.split 1 (-125000)
      (.split 3 (-125000)
        (.split 2 (1078125)
          (.leaf false [(4, 2, 1), (8, 0, 2)])
          (.leaf false [(4, 2, 1), (8, 0, 2)]))
        (.leaf false [(4, 2, 1), (8, 0, 2), (16, 0, 2)]))
      (.split 3 (-125000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_294 : checkTree
    ⟨-1000000, -750000, -750000, -500000, 862500, 1035000, 250000, 500000⟩
    (.split 2 (948750)
      (.split 0 (-875000)
        (.prune 1)
        (.split 1 (-625000)
          (.prune 1)
          (.split 3 (375000)
            (.split 2 (905625) (.prune 1) (.leaf false [(9, 0, 2)]))
            (.leaf true [(7, 2, 0)]))))
      (.split 0 (-875000)
        (.split 1 (-625000) (.prune 0) (.prune 0))
        (.split 1 (-625000)
          (.split 3 (375000) (.leaf false [(9, 0, 2)]) (.leaf true [(7, 2, 0)]))
          (.split 3 (375000) (.leaf false [(9, 0, 2)]) (.leaf true [(7, 2, 0)])))))
    = true := by
  decide +kernel

lemma sub_295 : checkTree
    ⟨-750000, -500000, -1000000, -750000, 862500, 1035000, 0, 500000⟩
    (.split 3 (250000)
      (.split 2 (948750)
        (.split 0 (-625000) (.prune 1) (.prune 1))
        (.split 0 (-625000)
          (.split 1 (-875000) (.prune 0) (.leaf true [(3, 1, 2), (6, 1, 2)]))
          (.split 1 (-875000) (.prune 0) (.leaf true [(3, 2, 0), (6, 2, 0)]))))
      (.split 2 (948750)
        (.split 0 (-625000) (.prune 1) (.prune 1))
        (.split 0 (-625000)
          (.split 1 (-875000) (.prune 0) (.leaf true [(7, 2, 0), (37, 2, 0)]))
          (.split 1 (-875000) (.prune 0) (.leaf true [(7, 2, 0)])))))
    = true := by
  decide +kernel

lemma sub_336 : checkTree
    ⟨-625000, -500000, -500000, -250000, 948750, 1035000, 0, 250000⟩
    (.split 1 (-375000)
      (.split 3 (125000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
      (.split 3 (125000) (.leaf false [(4, 2, 1), (8, 0, 2)]) (.leaf false [])))
    = true := by
  decide +kernel

lemma sub_406 : checkTree
    ⟨-1000000, -875000, -500000, -250000, 1035000, 1121250, 0, 250000⟩
    (.split 1 (-375000)
      (.split 3 (125000) (.leaf true [(3, 1, 2), (6, 1, 2)]) (.leaf true [(7, 1, 2)]))
      (.split 3 (125000)
        (.leaf false [(8, 0, 2), (9, 0, 2), (16, 0, 2)])
        (.leaf false [(9, 0, 2), (16, 2, 1)])))
    = true := by
  decide +kernel

lemma sub_436 : checkTree
    ⟨-1000000, -875000, -500000, -250000, 1207500, 1293750, 250000, 500000⟩
    (.split 1 (-375000)
      (.split 3 (375000) (.leaf true []) (.leaf true []))
      (.split 3 (375000)
        (.split 2 (1250625)
          (.leaf true [(151, 2, 0)])
          (.split 0 (-937500) (.leaf true []) (.leaf true [(15, 1, 2)])))
        (.split 2 (1250625)
          (.leaf true [(15, 1, 2)])
          (.split 0 (-937500) (.leaf true []) (.leaf true [])))))
    = true := by
  decide +kernel

lemma sub_691 : checkTree
    ⟨-875000, -750000, 500000, 625000, 1293750, 1380000, -750000, -500000⟩
    (.split 3 (-625000)
      (.split 2 (1336875)
        (.leaf false [(4, 0, 2), (8, 0, 2)])
        (.leaf false [(4, 0, 2), (8, 0, 2)]))
      (.split 2 (1336875)
        (.split 0 (-812500)
          (.leaf false [(4, 0, 2), (8, 2, 1)])
          (.leaf false [(4, 0, 2), (8, 0, 2)]))
        (.split 0 (-812500)
          (.leaf false [(4, 0, 2), (8, 0, 2)])
          (.leaf false [(4, 0, 2), (8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_757 : checkTree
    ⟨-750000, -500000, 250000, 500000, 862500, 1035000, 750000, 1000000⟩
    (.split 2 (948750)
      (.split 0 (-625000) (.leaf false [(6, 2, 0), (17, 0, 2)]) (.leaf false [(6, 2, 0)]))
      (.split 0 (-625000) (.leaf false [(6, 2, 0), (17, 0, 2)]) (.leaf false [(6, 2, 0)])))
    = true := by
  decide +kernel

lemma sub_767 : checkTree
    ⟨-1000000, -750000, 0, 250000, 1035000, 1121250, 0, 250000⟩
    (.split 0 (-875000)
      (.split 1 (125000)
        (.split 3 (125000)
          (.leaf false [(4, 1, 2), (9, 0, 2)])
          (.leaf false [(9, 0, 2), (29, 2, 0)]))
        (.split 3 (125000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2), (29, 0, 2)])))
      (.split 1 (125000)
        (.split 3 (125000) (.leaf false [(4, 1, 2)]) (.leaf false [(16, 2, 1)]))
        (.split 3 (125000) (.leaf false []) (.leaf false []))))
    = true := by
  decide +kernel

lemma sub_799 : checkTree
    ⟨-1000000, -750000, 0, 250000, 1207500, 1380000, 500000, 750000⟩
    (.split 2 (1293750)
      (.split 0 (-875000)
        (.split 1 (125000)
          (.split 3 (625000)
            (.leaf false [])
            (.split 2 (1250625)
              (.leaf false [])
              (.split 0 (-937500) (.leaf false []) (.leaf false []))))
          (.split 3 (625000)
            (.leaf false [])
            (.split 2 (1250625) (.leaf false []) (.leaf false [(17, 2, 0)]))))
        (.split 1 (125000)
          (.split 3 (625000) (.leaf false []) (.leaf false [(17, 0, 2)]))
          (.split 3 (625000) (.leaf false []) (.leaf false []))))
      (.split 0 (-875000)
        (.split 1 (125000)
          (.split 3 (625000)
            (.split 2 (1336875) (.leaf false []) (.leaf false []))
            (.leaf false [(17, 0, 2)]))
          (.split 3 (625000)
            (.split 2 (1336875) (.leaf false []) (.leaf false [(17, 0, 2)]))
            (.leaf false [(17, 0, 2)])))
        (.split 1 (125000)
          (.split 3 (625000) (.leaf false [(2, 2, 1)]) (.leaf false []))
          (.split 3 (625000) (.leaf false []) (.leaf false [])))))
    = true := by
  decide +kernel

end Depth1.Cover.S46
end
