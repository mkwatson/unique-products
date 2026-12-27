/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S57`

Verified subtrees (`13` subtrees, kernel weight `434`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S57

open Depth1.CoverCheck

lemma sub_59 : checkTree
    ⟨-750000, -625000, -125000, 0, 776250, 862500, -250000, 0⟩
    (.split 3 (-125000)
      (.split 2 (819375)
        (.split 0 (-687500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
        (.split 0 (-687500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))
      (.split 2 (819375) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_105 : checkTree
    ⟨-500000, -250000, -750000, -500000, 862500, 1035000, -500000, -250000⟩
    (.split 2 (948750)
      (.split 0 (-375000)
        (.split 1 (-625000) (.leaf false [(8, 0, 2)]) (.leaf false [(4, 2, 1), (8, 0, 2)]))
        (.split 1 (-625000) (.leaf false [(8, 0, 2)]) (.prune 3)))
      (.split 0 (-375000)
        (.split 1 (-625000) (.leaf true [(6, 1, 2)]) (.leaf false [(4, 2, 1), (8, 0, 2)]))
        (.split 1 (-625000) (.leaf false [(4, 0, 1)]) (.prune 3))))
    = true := by
  decide +kernel

lemma sub_137 : checkTree
    ⟨-875000, -750000, -750000, -625000, 1293750, 1380000, -250000, 0⟩
    (.split 3 (-125000)
      (.split 2 (1336875)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.split 0 (-812500) (.prune 0) (.leaf false [(4, 2, 1), (8, 0, 2)])))
      (.leaf true [(3, 2, 0), (6, 2, 0)]))
    = true := by
  decide +kernel

lemma sub_196 : checkTree
    ⟨-1000000, -875000, -375000, -250000, 1121250, 1207500, -125000, 0⟩
    (.leaf true [(3, 1, 2), (6, 2, 0)])
    = true := by
  decide +kernel

lemma sub_204 : checkTree
    ⟨-875000, -750000, -125000, 0, 1035000, 1121250, -500000, -250000⟩
    (.split 3 (-375000)
      (.split 2 (1078125)
        (.split 0 (-812500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 0, 2)]))
        (.split 0 (-812500)
          (.split 1 (-62500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
          (.leaf false [(4, 2, 1), (8, 0, 2)])))
      (.split 2 (1078125)
        (.split 0 (-812500) (.leaf false [(8, 2, 1)]) (.leaf false [(4, 2, 1), (8, 0, 2)]))
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_206 : checkTree
    ⟨-1000000, -875000, -250000, -125000, 1121250, 1164375, -375000, -250000⟩
    (.split 0 (-937500)
      (.leaf true [(6, 1, 2)])
      (.split 1 (-187500)
        (.split 3 (-312500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.split 3 (-312500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_351 : checkTree
    ⟨-750000, -625000, -250000, 0, 690000, 776250, 500000, 750000⟩
    (.split 1 (-125000)
      (.prune 1)
      (.split 3 (625000)
        (.split 2 (733125)
          (.prune 1)
          (.split 0 (-687500) (.prune 1) (.leaf false [(9, 0, 2)])))
        (.split 2 (733125)
          (.prune 1)
          (.split 0 (-687500) (.prune 1) (.leaf false [(9, 1, 2)])))))
    = true := by
  decide +kernel

lemma sub_374 : checkTree
    ⟨-500000, -250000, -750000, -500000, 862500, 1035000, 0, 250000⟩
    (.split 2 (948750)
      (.split 0 (-375000)
        (.split 1 (-625000)
          (.split 3 (125000) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)]))
          (.split 3 (125000) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 0, 2)])))
        (.split 1 (-625000) (.leaf false [(8, 2, 0)]) (.prune 3)))
      (.split 0 (-375000)
        (.split 1 (-625000) (.leaf false [(8, 2, 0)]) (.leaf false [(4, 2, 1), (8, 2, 0)]))
        (.split 1 (-625000) (.leaf false [(8, 2, 0)]) (.prune 3))))
    = true := by
  decide +kernel

lemma sub_455 : checkTree
    ⟨-750000, -500000, -500000, -250000, 1207500, 1380000, 0, 500000⟩
    (.split 3 (250000)
      (.split 2 (1293750)
        (.split 0 (-625000)
          (.split 1 (-375000)
            (.split 3 (125000) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 2, 1)]))
            (.split 3 (125000) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 1, 2)])))
          (.split 1 (-375000)
            (.split 3 (125000) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 1, 2)]))
            (.prune 2)))
        (.split 0 (-625000)
          (.split 1 (-375000)
            (.split 3 (125000) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 2, 1)]))
            (.prune 2))
          (.prune 2)))
      (.split 2 (1293750)
        (.split 0 (-625000)
          (.split 1 (-375000)
            (.split 3 (375000) (.leaf false []) (.leaf false []))
            (.split 3 (375000) (.leaf false []) (.leaf false [(2, 2, 0)])))
          (.split 1 (-375000)
            (.split 3 (375000) (.leaf false []) (.leaf false []))
            (.prune 2)))
        (.split 0 (-625000)
          (.split 1 (-375000)
            (.split 3 (375000) (.leaf false []) (.leaf false []))
            (.prune 2))
          (.prune 2))))
    = true := by
  decide +kernel

lemma sub_494 : checkTree
    ⟨-750000, -625000, 0, 250000, 776250, 862500, -750000, -500000⟩
    (.split 1 (125000)
      (.split 3 (-625000)
        (.leaf false [(8, 2, 0)])
        (.split 2 (819375)
          (.split 0 (-687500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)]))
          (.leaf false [(8, 2, 1)])))
      (.split 3 (-625000)
        (.split 2 (819375) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)]))
        (.leaf false [(8, 2, 1)])))
    = true := by
  decide +kernel

lemma sub_667 : checkTree
    ⟨-1000000, -875000, 375000, 500000, 1207500, 1293750, -500000, -250000⟩
    (.split 3 (-375000)
      (.split 2 (1250625)
        (.split 0 (-937500)
          (.split 1 (437500) (.prune 0) (.prune 0))
          (.leaf false [(4, 0, 2), (8, 2, 1)]))
        (.split 0 (-937500)
          (.split 1 (437500) (.prune 0) (.prune 0))
          (.split 1 (437500) (.leaf false [(4, 0, 2), (8, 0, 2)]) (.leaf true [(6, 2, 0)]))))
      (.leaf false [(4, 0, 2), (8, 0, 2)]))
    = true := by
  decide +kernel

lemma sub_694 : checkTree
    ⟨-750000, -500000, 500000, 750000, 1207500, 1293750, -1000000, -750000⟩
    (.split 0 (-625000)
      (.split 1 (625000)
        (.split 3 (-875000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.split 3 (-875000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 2, 1)])))
      (.split 1 (625000)
        (.split 3 (-875000) (.leaf false [(8, 0, 2)]) (.leaf false [(4, 0, 2), (8, 0, 2)]))
        (.leaf false [(4, 0, 2), (8, 2, 1)])))
    = true := by
  decide +kernel

lemma sub_708 : checkTree
    ⟨-750000, -500000, 500000, 750000, 1035000, 1207500, -250000, 0⟩
    (.split 2 (1121250)
      (.split 0 (-625000)
        (.leaf false [(4, 1, 2), (9, 0, 2)])
        (.leaf false [(4, 1, 2), (9, 0, 2)]))
      (.split 0 (-625000)
        (.split 1 (625000) (.leaf false [(4, 1, 2)]) (.leaf false [(4, 1, 2), (9, 0, 2)]))
        (.leaf false [(4, 1, 2)])))
    = true := by
  decide +kernel

end Depth1.Cover.S57
end
