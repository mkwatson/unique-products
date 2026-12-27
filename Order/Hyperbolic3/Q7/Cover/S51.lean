/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S51`

Verified subtrees (`13` subtrees, kernel weight `432`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S51

open Depth1.CoverCheck

lemma sub_27 : checkTree
    ⟨-750000, -500000, -250000, 0, 690000, 776250, -750000, -500000⟩
    (.split 0 (-625000)
      (.split 1 (-125000)
        (.prune 1)
        (.split 3 (-625000)
          (.leaf false [(8, 2, 0)])
          (.split 2 (733125) (.prune 1) (.leaf false [(8, 2, 0)]))))
      (.split 1 (-125000)
        (.leaf false [(8, 2, 0)])
        (.split 3 (-625000)
          (.split 2 (733125)
            (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3)))
            (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3))))
          (.split 2 (733125)
            (.split 0 (-562500)
              (.leaf false [(8, 2, 0)])
              (.split 1 (-62500) (.prune 3) (.prune 3)))
            (.split 0 (-562500)
              (.leaf false [(8, 2, 0)])
              (.split 1 (-62500) (.prune 3) (.prune 3)))))))
    = true := by
  decide +kernel

lemma sub_190 : checkTree
    ⟨-875000, -750000, -500000, -375000, 1035000, 1121250, -125000, 0⟩
    (.split 2 (1078125)
      (.split 0 (-812500)
        (.split 1 (-437500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 1)]))
        (.leaf false [(8, 0, 2)]))
      (.split 0 (-812500)
        (.split 1 (-437500)
          (.split 3 (-62500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
          (.leaf false [(8, 0, 2)]))
        (.leaf false [(8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_242 : checkTree
    ⟨-1000000, -875000, -500000, -375000, 1207500, 1293750, -250000, 0⟩
    (.split 3 (-125000)
      (.split 2 (1250625)
        (.split 0 (-937500)
          (.split 1 (-437500) (.prune 0) (.prune 0))
          (.split 1 (-437500) (.leaf false [(8, 0, 2)]) (.leaf false [(4, 2, 1), (8, 0, 2)])))
        (.split 0 (-937500)
          (.split 1 (-437500) (.prune 0) (.prune 0))
          (.leaf false [(4, 2, 1), (8, 0, 2)])))
      (.leaf true [(3, 1, 2), (6, 2, 0)]))
    = true := by
  decide +kernel

lemma sub_307 : checkTree
    ⟨-750000, -625000, -500000, -250000, 776250, 862500, 0, 250000⟩
    (.split 1 (-375000)
      (.split 3 (125000)
        (.split 2 (819375) (.prune 1) (.leaf false [(8, 2, 1)]))
        (.split 2 (819375) (.prune 1) (.leaf true [(7, 1, 2)])))
      (.split 3 (125000)
        (.split 2 (819375)
          (.leaf false [(8, 2, 1), (9, 0, 2)])
          (.leaf false [(8, 0, 2), (9, 0, 2)]))
        (.leaf false [(8, 0, 2), (9, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_319 : checkTree
    ⟨-750000, -625000, -250000, 0, 776250, 862500, 250000, 500000⟩
    (.split 1 (-125000)
      (.split 3 (375000)
        (.split 2 (819375) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
        (.split 2 (819375)
          (.split 0 (-687500) (.prune 1) (.leaf false [(9, 0, 2)]))
          (.leaf false [(9, 0, 2)])))
      (.split 3 (375000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_375 : checkTree
    ⟨-500000, -250000, -750000, -500000, 862500, 1035000, 250000, 500000⟩
    (.split 2 (948750)
      (.split 0 (-375000)
        (.split 1 (-625000)
          (.split 3 (375000) (.leaf true []) (.leaf false [(9, 0, 2)]))
          (.split 3 (375000) (.leaf false [(8, 0, 2), (9, 0, 2)]) (.leaf false [(9, 0, 2)])))
        (.split 1 (-625000) (.leaf false [(8, 2, 0), (9, 1, 2)]) (.prune 3)))
      (.split 0 (-375000)
        (.split 1 (-625000)
          (.leaf true [(3, 2, 1), (7, 2, 0)])
          (.split 3 (375000) (.leaf false [(8, 0, 2)]) (.leaf true [])))
        (.split 1 (-625000) (.leaf false [(8, 0, 2), (9, 0, 2)]) (.prune 3))))
    = true := by
  decide +kernel

lemma sub_402 : checkTree
    ⟨-750000, -500000, -750000, -500000, 1207500, 1380000, 250000, 500000⟩
    (.split 2 (1293750)
      (.split 0 (-625000)
        (.split 1 (-625000)
          (.leaf true [])
          (.split 3 (375000) (.leaf true []) (.leaf true [])))
        (.split 1 (-625000)
          (.leaf true [])
          (.split 3 (375000) (.leaf false []) (.leaf false []))))
      (.split 0 (-625000)
        (.split 1 (-625000)
          (.leaf true [])
          (.split 3 (375000) (.leaf false []) (.leaf false [])))
        (.split 1 (-625000) (.split 3 (375000) (.leaf false []) (.leaf false [])) (.prune 2))))
    = true := by
  decide +kernel

lemma sub_449 : checkTree
    ⟨-1000000, -875000, -250000, -125000, 1207500, 1293750, 250000, 500000⟩
    (.split 3 (375000)
      (.split 2 (1250625)
        (.split 0 (-937500)
          (.leaf true [(15, 1, 2)])
          (.split 1 (-187500) (.leaf false [(16, 2, 1)]) (.leaf false [(16, 2, 1)])))
        (.split 0 (-937500)
          (.split 1 (-187500) (.leaf true []) (.leaf false [(16, 2, 1)]))
          (.split 1 (-187500) (.leaf false [(16, 2, 1)]) (.leaf false [(16, 0, 2)]))))
      (.split 2 (1250625)
        (.split 0 (-937500) (.leaf true []) (.leaf false [(16, 0, 2)]))
        (.split 0 (-937500) (.leaf false [(16, 2, 1)]) (.leaf false []))))
    = true := by
  decide +kernel

lemma sub_513 : checkTree
    ⟨-750000, -500000, 0, 250000, 690000, 776250, -500000, -250000⟩
    (.split 0 (-625000)
      (.split 1 (125000)
        (.split 3 (-375000)
          (.split 2 (733125) (.prune 1) (.leaf false [(8, 2, 1)]))
          (.split 2 (733125) (.prune 1) (.leaf false [(8, 2, 1)])))
        (.prune 1))
      (.split 1 (125000)
        (.split 3 (-375000)
          (.split 2 (733125)
            (.split 0 (-562500) (.leaf false [(8, 2, 1)]) (.prune 3))
            (.split 0 (-562500) (.leaf false [(8, 2, 1)]) (.prune 3)))
          (.split 2 (733125)
            (.split 0 (-562500) (.leaf false [(8, 2, 1)]) (.prune 3))
            (.split 0 (-562500) (.leaf false [(8, 2, 1)]) (.prune 3))))
        (.split 3 (-375000)
          (.split 2 (733125) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
          (.split 2 (733125) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))))
    = true := by
  decide +kernel

lemma sub_550 : checkTree
    ⟨-1000000, -500000, 500000, 1000000, 690000, 862500, -1000000, -500000⟩
    (.split 0 (-750000)
      (.prune 1)
      (.split 1 (750000)
        (.split 3 (-750000)
          (.split 2 (776250)
            (.prune 1)
            (.split 0 (-625000) (.prune 1) (.split 1 (625000) (.leaf false []) (.prune 1))))
          (.split 2 (776250)
            (.prune 1)
            (.split 0 (-625000)
              (.prune 1)
              (.split 1 (625000) (.leaf false [(8, 2, 1)]) (.prune 1)))))
        (.prune 1)))
    = true := by
  decide +kernel

lemma sub_702 : checkTree
    ⟨-1000000, -750000, 500000, 750000, 1121250, 1207500, -500000, -250000⟩
    (.split 0 (-875000)
      (.split 1 (625000) (.prune 0) (.prune 0))
      (.split 1 (625000)
        (.split 3 (-375000)
          (.leaf false [(4, 0, 2), (8, 2, 1)])
          (.leaf false [(4, 0, 2), (8, 0, 2)]))
        (.split 3 (-375000)
          (.split 2 (1164375)
            (.split 0 (-812500) (.prune 0) (.leaf false [(8, 0, 2)]))
            (.split 0 (-812500) (.prune 0) (.leaf true [(6, 2, 0)])))
          (.split 2 (1164375)
            (.split 0 (-812500) (.prune 0) (.leaf false [(4, 0, 2)]))
            (.leaf true [(6, 2, 0)])))))
    = true := by
  decide +kernel

lemma sub_716 : checkTree
    ⟨-750000, -500000, 500000, 750000, 1293750, 1380000, -500000, -250000⟩
    (.split 0 (-625000)
      (.split 1 (625000)
        (.split 3 (-375000) (.leaf false [(4, 0, 2)]) (.leaf false [(4, 0, 2)]))
        (.split 3 (-375000) (.leaf false [(4, 0, 2)]) (.leaf false [(4, 0, 2)])))
      (.split 1 (625000) (.prune 2) (.leaf false [(4, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_723 : checkTree
    ⟨-750000, -500000, 0, 250000, 690000, 776250, 250000, 500000⟩
    (.split 0 (-625000)
      (.split 1 (125000)
        (.split 3 (375000)
          (.split 2 (733125) (.prune 1) (.leaf false [(9, 0, 2)]))
          (.split 2 (733125) (.prune 1) (.leaf false [(9, 0, 2)])))
        (.prune 1))
      (.split 1 (125000)
        (.split 3 (375000)
          (.split 2 (733125)
            (.split 0 (-562500) (.leaf false [(9, 0, 2)]) (.prune 3))
            (.split 0 (-562500) (.leaf false [(9, 0, 2)]) (.prune 3)))
          (.split 2 (733125)
            (.split 0 (-562500) (.leaf false [(9, 0, 2)]) (.prune 3))
            (.split 0 (-562500) (.leaf false [(9, 0, 2)]) (.prune 3))))
        (.split 3 (375000)
          (.leaf false [(9, 0, 2)])
          (.split 2 (733125) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)])))))
    = true := by
  decide +kernel

end Depth1.Cover.S51
end
