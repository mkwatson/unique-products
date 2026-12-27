/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S34`

Verified subtrees (`12` subtrees, kernel weight `431`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S34

open Depth1.CoverCheck

lemma sub_60 : checkTree
    ⟨-625000, -500000, -250000, -125000, 776250, 862500, -250000, -125000⟩
    (.split 2 (819375)
      (.split 0 (-562500)
        (.split 1 (-187500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 1)]))
        (.split 1 (-187500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
      (.split 0 (-562500)
        (.split 1 (-187500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.split 1 (-187500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_104 : checkTree
    ⟨-500000, -250000, -1000000, -750000, 862500, 1035000, -500000, 0⟩
    (.split 3 (-250000)
      (.split 2 (948750)
        (.split 0 (-375000) (.split 1 (-875000) (.prune 1) (.leaf true [])) (.leaf true []))
        (.split 0 (-375000)
          (.split 1 (-875000) (.prune 4) (.leaf false [(8, 0, 2)]))
          (.split 1 (-875000) (.prune 4) (.leaf false []))))
      (.split 2 (948750)
        (.split 0 (-375000)
          (.split 1 (-875000) (.prune 1) (.split 3 (-125000) (.leaf true []) (.leaf true [])))
          (.split 1 (-875000) (.prune 4) (.split 3 (-125000) (.leaf true []) (.leaf true []))))
        (.split 0 (-375000)
          (.split 1 (-875000) (.prune 4) (.split 3 (-125000) (.leaf true []) (.leaf true [])))
          (.split 1 (-875000) (.prune 4) (.leaf true [(6, 1, 2)])))))
    = true := by
  decide +kernel

lemma sub_157 : checkTree
    ⟨-750000, -500000, -500000, -250000, 1035000, 1207500, -1000000, -750000⟩
    (.split 2 (1121250)
      (.split 0 (-625000)
        (.split 1 (-375000)
          (.leaf false [(24, 2, 1)])
          (.split 3 (-875000) (.leaf false []) (.leaf false [])))
        (.split 1 (-375000)
          (.split 3 (-875000) (.leaf false []) (.leaf false []))
          (.leaf false [(5, 2, 1), (14, 0, 2)])))
      (.split 0 (-625000)
        (.split 1 (-375000)
          (.split 3 (-875000) (.leaf false []) (.leaf false []))
          (.split 3 (-875000) (.leaf false []) (.leaf false [])))
        (.split 1 (-375000)
          (.leaf false [(5, 2, 0), (14, 0, 2)])
          (.leaf false [(5, 2, 1), (14, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_195 : checkTree
    ⟨-1000000, -875000, -375000, -250000, 1164375, 1207500, -250000, -125000⟩
    (.split 0 (-937500)
      (.split 1 (-312500)
        (.split 3 (-187500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.split 3 (-187500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
      (.split 1 (-312500) (.leaf false [(8, 0, 2)]) (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_251 : checkTree
    ⟨-1000000, -875000, -250000, -125000, 1207500, 1250625, -375000, -250000⟩
    (.split 0 (-937500)
      (.split 1 (-187500)
        (.split 3 (-312500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.split 3 (-312500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
      (.leaf false [(4, 2, 1), (8, 0, 2)]))
    = true := by
  decide +kernel

lemma sub_390 : checkTree
    ⟨-1000000, -750000, -750000, -500000, 1035000, 1207500, 250000, 500000⟩
    (.split 2 (1121250)
      (.split 0 (-875000)
        (.split 1 (-625000) (.prune 0) (.prune 0))
        (.split 1 (-625000) (.leaf true [(7, 2, 0)]) (.leaf true [(7, 2, 0), (27, 2, 0)])))
      (.split 0 (-875000)
        (.split 1 (-625000) (.prune 0) (.prune 0))
        (.split 1 (-625000)
          (.leaf true [(7, 2, 0)])
          (.split 3 (375000) (.leaf true []) (.leaf true [])))))
    = true := by
  decide +kernel

lemma sub_527 : checkTree
    ⟨-1000000, -875000, 0, 250000, 862500, 948750, -250000, 0⟩
    (.split 1 (125000)
      (.split 3 (-125000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 0, 2), (9, 0, 2)]))
      (.split 3 (-125000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 0, 2), (9, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_645 : checkTree
    ⟨-1000000, -875000, 0, 125000, 1207500, 1293750, -375000, -250000⟩
    (.split 2 (1250625)
      (.split 0 (-937500)
        (.split 1 (62500)
          (.leaf false [(4, 2, 1), (8, 0, 2)])
          (.leaf false [(4, 2, 1), (8, 0, 2)]))
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 0 (-937500)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_701 : checkTree
    ⟨-1000000, -750000, 500000, 750000, 1035000, 1121250, -500000, -250000⟩
    (.split 0 (-875000)
      (.split 1 (625000) (.prune 0) (.prune 0))
      (.split 1 (625000)
        (.split 3 (-375000)
          (.leaf false [(4, 0, 2), (8, 2, 1)])
          (.leaf false [(4, 0, 2), (8, 0, 2)]))
        (.split 3 (-375000)
          (.leaf false [(8, 2, 1)])
          (.split 2 (1078125)
            (.leaf false [(8, 0, 2)])
            (.split 0 (-812500) (.prune 0) (.leaf false [(8, 0, 2)]))))))
    = true := by
  decide +kernel

lemma sub_705 : checkTree
    ⟨-750000, -625000, 500000, 750000, 1035000, 1121250, -500000, -250000⟩
    (.split 1 (625000)
      (.split 3 (-375000)
        (.leaf false [(4, 0, 2), (8, 0, 2)])
        (.leaf false [(4, 0, 2), (8, 0, 2)]))
      (.split 3 (-375000)
        (.leaf false [(4, 0, 2), (8, 0, 2)])
        (.split 2 (1078125)
          (.split 0 (-687500) (.leaf false [(8, 0, 2)]) (.leaf false []))
          (.leaf false [(4, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_760 : checkTree
    ⟨-750000, -500000, 500000, 750000, 862500, 1035000, 0, 250000⟩
    (.split 2 (948750)
      (.split 0 (-625000)
        (.split 1 (625000)
          (.split 3 (125000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
          (.split 3 (125000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)])))
        (.split 1 (625000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)])))
      (.split 0 (-625000)
        (.split 1 (625000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
        (.split 1 (625000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_777 : checkTree
    ⟨-1000000, -875000, 0, 125000, 1207500, 1293750, 0, 250000⟩
    (.split 3 (125000)
      (.split 2 (1250625)
        (.split 0 (-937500) (.leaf false [(4, 1, 2)]) (.leaf false [(4, 1, 2)]))
        (.split 0 (-937500)
          (.leaf false [(4, 1, 2), (29, 2, 0), (152, 2, 1)])
          (.leaf false [(4, 1, 2)])))
      (.split 2 (1250625)
        (.split 0 (-937500) (.leaf false [(16, 2, 1)]) (.leaf false [(16, 2, 1)]))
        (.split 0 (-937500)
          (.split 1 (62500) (.leaf false [(16, 2, 1)]) (.leaf false []))
          (.split 1 (62500) (.leaf false [(16, 0, 2)]) (.leaf false [(16, 0, 2)])))))
    = true := by
  decide +kernel

end Depth1.Cover.S34
end
