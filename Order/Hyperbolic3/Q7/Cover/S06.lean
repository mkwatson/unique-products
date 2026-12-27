/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S06`

Verified subtrees (`12` subtrees, kernel weight `431`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S06

open Depth1.CoverCheck

lemma sub_19 : checkTree
    ⟨-750000, -500000, -750000, -500000, 862500, 948750, -500000, -250000⟩
    (.split 0 (-625000)
      (.split 1 (-625000)
        (.split 3 (-375000) (.leaf true []) (.leaf true []))
        (.split 3 (-375000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 2, 0)])))
      (.split 1 (-625000)
        (.split 3 (-375000) (.leaf true []) (.leaf true []))
        (.split 3 (-375000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_106 : checkTree
    ⟨-500000, -250000, -750000, -500000, 862500, 1035000, -250000, 0⟩
    (.split 2 (948750)
      (.split 0 (-375000)
        (.split 1 (-625000)
          (.split 3 (-125000) (.leaf true []) (.leaf false [(8, 2, 0)]))
          (.split 3 (-125000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 2, 0)])))
        (.split 1 (-625000)
          (.split 3 (-125000) (.leaf true []) (.leaf false [(8, 0, 2)]))
          (.prune 3)))
      (.split 0 (-375000)
        (.split 1 (-625000)
          (.split 3 (-125000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
          (.split 3 (-125000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
        (.split 1 (-625000)
          (.split 3 (-125000) (.leaf false []) (.leaf false [(8, 0, 2)]))
          (.prune 3))))
    = true := by
  decide +kernel

lemma sub_175 : checkTree
    ⟨-1000000, -875000, -250000, 0, 1293750, 1380000, -750000, -500000⟩
    (.split 1 (-125000)
      (.split 3 (-625000)
        (.split 2 (1336875) (.leaf false [(8, 0, 2)]) (.leaf false []))
        (.split 2 (1336875)
          (.leaf false [(4, 2, 1), (8, 0, 2)])
          (.leaf false [(4, 2, 1), (8, 0, 2)])))
      (.split 3 (-625000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_193 : checkTree
    ⟨-1000000, -875000, -500000, -375000, 1121250, 1207500, -125000, 0⟩
    (.split 2 (1164375)
      (.split 0 (-937500)
        (.split 1 (-437500) (.prune 0) (.prune 0))
        (.split 1 (-437500)
          (.split 3 (-62500) (.leaf false [(8, 0, 2)]) (.leaf true []))
          (.leaf false [(8, 0, 2)])))
      (.split 0 (-937500)
        (.split 1 (-437500) (.prune 0) (.prune 0))
        (.leaf false [(8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_253 : checkTree
    ⟨-1000000, -875000, -125000, 0, 1207500, 1250625, -500000, -375000⟩
    (.split 0 (-937500)
      (.split 1 (-62500)
        (.split 3 (-437500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.split 3 (-437500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
      (.split 1 (-62500)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_344 : checkTree
    ⟨-750000, -500000, -250000, 0, 948750, 1035000, 250000, 500000⟩
    (.split 0 (-625000)
      (.split 1 (-125000)
        (.split 3 (375000) (.leaf false [(9, 0, 2), (16, 0, 2)]) (.leaf false [(9, 0, 2)]))
        (.split 3 (375000) (.leaf false [(9, 0, 2), (16, 0, 2)]) (.leaf false [(9, 0, 2)])))
      (.split 1 (-125000)
        (.split 3 (375000) (.leaf false []) (.leaf false [(9, 0, 2)]))
        (.split 3 (375000)
          (.split 2 (991875)
            (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3)))
            (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3))))
          (.split 2 (991875)
            (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3)))
            (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3)))))))
    = true := by
  decide +kernel

lemma sub_352 : checkTree
    ⟨-625000, -500000, -250000, -125000, 690000, 776250, 500000, 750000⟩
    (.split 3 (625000)
      (.split 2 (733125)
        (.split 0 (-562500)
          (.prune 1)
          (.split 1 (-187500) (.leaf false [(9, 2, 1)]) (.leaf false [(9, 0, 2)])))
        (.split 0 (-562500)
          (.split 1 (-187500) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
          (.split 1 (-187500) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))))
      (.split 2 (733125)
        (.split 0 (-562500)
          (.prune 1)
          (.split 1 (-187500) (.leaf false [(9, 1, 2)]) (.leaf false [(9, 1, 2)])))
        (.split 0 (-562500)
          (.leaf false [(9, 1, 2)])
          (.split 1 (-187500) (.leaf false [(9, 1, 2)]) (.leaf false [(9, 1, 2)])))))
    = true := by
  decide +kernel

lemma sub_397 : checkTree
    ⟨-1000000, -750000, -750000, -500000, 1207500, 1380000, 0, 250000⟩
    (.split 2 (1293750)
      (.split 0 (-875000)
        (.split 1 (-625000) (.prune 0) (.prune 0))
        (.split 1 (-625000)
          (.split 3 (125000)
            (.split 2 (1250625) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
            (.leaf true [(3, 1, 2)]))
          (.split 3 (125000) (.leaf false [(8, 0, 2)]) (.leaf true [(3, 1, 2)]))))
      (.split 0 (-875000)
        (.split 1 (-625000) (.prune 0) (.prune 0))
        (.split 1 (-625000)
          (.split 3 (125000) (.leaf true [(3, 2, 0)]) (.leaf true [(3, 1, 2)]))
          (.split 3 (125000)
            (.leaf true [(3, 2, 0)])
            (.split 2 (1336875) (.leaf false []) (.leaf false [(152, 0, 1)]))))))
    = true := by
  decide +kernel

lemma sub_414 : checkTree
    ⟨-1000000, -875000, -250000, 0, 1035000, 1121250, 0, 250000⟩
    (.split 1 (-125000)
      (.split 3 (125000)
        (.leaf false [(8, 0, 2), (9, 0, 2)])
        (.leaf false [(9, 0, 2), (16, 2, 1)]))
      (.split 3 (125000) (.leaf false [(8, 0, 2), (9, 0, 2)]) (.leaf false [(9, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_514 : checkTree
    ⟨-750000, -625000, 0, 250000, 776250, 862500, -500000, -250000⟩
    (.split 1 (125000)
      (.split 3 (-375000)
        (.split 2 (819375) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
        (.split 2 (819375) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))
      (.split 3 (-375000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))
    = true := by
  decide +kernel

lemma sub_611 : checkTree
    ⟨-1000000, -875000, 0, 125000, 1121250, 1207500, -500000, -375000⟩
    (.split 2 (1164375)
      (.split 0 (-937500)
        (.leaf false [(8, 2, 1)])
        (.split 1 (62500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))
      (.split 0 (-937500)
        (.split 1 (62500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
        (.split 1 (62500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))))
    = true := by
  decide +kernel

lemma sub_670 : checkTree
    ⟨-1000000, -875000, 250000, 375000, 1336875, 1380000, -500000, -375000⟩
    (.split 0 (-937500)
      (.split 1 (312500)
        (.leaf false [(4, 0, 2), (8, 0, 2)])
        (.leaf false [(4, 0, 2), (8, 0, 2)]))
      (.leaf false [(4, 0, 2), (8, 0, 2)]))
    = true := by
  decide +kernel

end Depth1.Cover.S06
end
