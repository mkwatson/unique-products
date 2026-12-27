/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S32`

Verified subtrees (`12` subtrees, kernel weight `432`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S32

open Depth1.CoverCheck

lemma sub_51 : checkTree
    ⟨-750000, -625000, -250000, -125000, 776250, 862500, -500000, -250000⟩
    (.split 3 (-375000)
      (.split 2 (819375) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)]))
      (.split 2 (819375)
        (.split 0 (-687500)
          (.prune 1)
          (.split 1 (-187500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)])))
        (.split 0 (-687500)
          (.split 1 (-187500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 1)]))
          (.split 1 (-187500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 2, 0)])))))
    = true := by
  decide +kernel

lemma sub_131 : checkTree
    ⟨-1000000, -750000, -750000, -500000, 1207500, 1293750, -500000, -250000⟩
    (.split 0 (-875000)
      (.split 1 (-625000) (.prune 0) (.prune 0))
      (.split 1 (-625000)
        (.split 3 (-375000) (.leaf true [(6, 1, 2)]) (.leaf true [(6, 1, 2)]))
        (.split 3 (-375000)
          (.split 2 (1250625)
            (.leaf true [(6, 1, 2)])
            (.split 0 (-812500) (.leaf true [(6, 1, 2)]) (.leaf false [(4, 2, 1)])))
          (.leaf false [(4, 2, 1), (8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_249 : checkTree
    ⟨-1000000, -875000, -250000, -125000, 1207500, 1250625, -500000, -375000⟩
    (.split 0 (-937500)
      (.split 1 (-187500)
        (.split 3 (-437500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.split 3 (-437500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
      (.leaf false [(4, 2, 1), (8, 0, 2)]))
    = true := by
  decide +kernel

lemma sub_269 : checkTree
    ⟨-1000000, -875000, -125000, 0, 1293750, 1380000, -125000, 0⟩
    (.split 2 (1336875)
      (.leaf false [(4, 2, 1), (16, 0, 2)])
      (.split 0 (-937500) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 2, 1)])))
    = true := by
  decide +kernel

lemma sub_370 : checkTree
    ⟨-750000, -500000, -250000, 0, 948750, 1035000, 500000, 750000⟩
    (.split 0 (-625000)
      (.split 1 (-125000)
        (.split 3 (625000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 1, 2)]))
        (.split 3 (625000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 1, 2)])))
      (.split 1 (-125000)
        (.leaf false [(2, 2, 0), (9, 1, 2)])
        (.split 3 (625000)
          (.split 2 (991875)
            (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3)))
            (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3))))
          (.split 2 (991875)
            (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3)))
            (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3)))))))
    = true := by
  decide +kernel

lemma sub_443 : checkTree
    ⟨-875000, -750000, -250000, 0, 1207500, 1293750, 0, 250000⟩
    (.split 1 (-125000)
      (.split 3 (125000) (.leaf false [(4, 2, 1), (16, 0, 2)]) (.leaf false [(16, 0, 2)]))
      (.split 3 (125000) (.leaf false [(4, 1, 2), (16, 0, 2)]) (.leaf false [(16, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_540 : checkTree
    ⟨-750000, -625000, 0, 250000, 862500, 948750, -250000, 0⟩
    (.split 1 (125000)
      (.split 3 (-125000)
        (.split 2 (905625)
          (.leaf false [(4, 2, 1), (8, 0, 2)])
          (.leaf false [(4, 2, 1), (8, 0, 2)]))
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 3 (-125000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 1, 2), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_568 : checkTree
    ⟨-1000000, -750000, 0, 250000, 1035000, 1121250, -750000, -500000⟩
    (.split 0 (-875000)
      (.split 1 (125000)
        (.split 3 (-625000)
          (.leaf false [(8, 2, 0), (153, 0, 2)])
          (.split 2 (1078125) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))
        (.split 3 (-625000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))
      (.split 1 (125000)
        (.split 3 (-625000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.split 3 (-625000)
          (.leaf false [(8, 0, 2)])
          (.split 2 (1078125) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 0, 2)])))))
    = true := by
  decide +kernel

lemma sub_603 : checkTree
    ⟨-750000, -500000, 0, 250000, 1207500, 1380000, -1000000, -500000⟩
    (.split 3 (-750000)
      (.split 2 (1293750)
        (.split 0 (-625000)
          (.split 1 (125000)
            (.leaf false [(4, 0, 2), (8, 0, 2)])
            (.leaf false [(4, 2, 1), (8, 0, 2)]))
          (.prune 2))
        (.prune 2))
      (.split 2 (1293750)
        (.split 0 (-625000)
          (.split 1 (125000)
            (.split 3 (-625000)
              (.leaf false [(4, 0, 2)])
              (.leaf false [(4, 0, 2), (8, 0, 2)]))
            (.split 3 (-625000)
              (.leaf false [(4, 0, 2), (8, 0, 2)])
              (.leaf false [(4, 0, 2), (8, 0, 2)])))
          (.prune 2))
        (.prune 2)))
    = true := by
  decide +kernel

lemma sub_664 : checkTree
    ⟨-1000000, -875000, 250000, 375000, 1207500, 1250625, -500000, -375000⟩
    (.split 0 (-937500)
      (.split 1 (312500)
        (.split 3 (-437500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.split 3 (-437500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 0, 2)])))
      (.split 1 (312500)
        (.leaf false [(4, 0, 2), (8, 2, 1)])
        (.leaf false [(4, 0, 2), (8, 2, 1)])))
    = true := by
  decide +kernel

lemma sub_721 : checkTree
    ⟨-750000, -500000, 0, 250000, 690000, 776250, 0, 250000⟩
    (.split 0 (-625000)
      (.split 1 (125000)
        (.split 3 (125000)
          (.split 2 (733125) (.prune 1) (.leaf false [(9, 0, 2)]))
          (.split 2 (733125) (.prune 1) (.leaf false [(9, 0, 2)])))
        (.prune 1))
      (.split 1 (125000)
        (.split 3 (125000)
          (.split 2 (733125)
            (.split 0 (-562500) (.leaf false [(9, 0, 2)]) (.prune 3))
            (.split 0 (-562500) (.leaf false [(9, 0, 2)]) (.prune 3)))
          (.split 2 (733125)
            (.split 0 (-562500) (.leaf false [(9, 0, 2)]) (.prune 3))
            (.split 0 (-562500) (.leaf false [(9, 0, 2)]) (.prune 3))))
        (.split 3 (125000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_810 : checkTree
    ⟨-750000, -500000, 750000, 1000000, 1035000, 1207500, 500000, 1000000⟩
    (.split 3 (750000)
      (.split 2 (1121250) (.leaf false [(6, 2, 0)]) (.leaf false [(6, 2, 0)]))
      (.split 2 (1121250)
        (.split 0 (-625000) (.split 1 (875000) (.leaf false []) (.prune 0)) (.leaf false []))
        (.split 0 (-625000)
          (.split 1 (875000) (.leaf false [(6, 0, 1)]) (.prune 0))
          (.leaf false [(6, 2, 1)]))))
    = true := by
  decide +kernel

end Depth1.Cover.S32
end
