/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S52`

Verified subtrees (`13` subtrees, kernel weight `432`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S52

open Depth1.CoverCheck

lemma sub_11 : checkTree
    ⟨-750000, -500000, -1000000, -750000, 862500, 1035000, -1000000, -500000⟩
    (.split 3 (-750000)
      (.split 2 (948750) (.split 0 (-625000) (.prune 1) (.prune 1)) (.leaf true []))
      (.split 2 (948750)
        (.split 0 (-625000) (.prune 1) (.prune 1))
        (.split 0 (-625000)
          (.leaf true [(6, 0, 2), (9, 2, 1)])
          (.split 1 (-875000) (.prune 0) (.leaf true [])))))
    = true := by
  decide +kernel

lemma sub_36 : checkTree
    ⟨-750000, -500000, -500000, -250000, 862500, 1035000, -750000, -500000⟩
    (.split 2 (948750)
      (.split 0 (-625000)
        (.split 1 (-375000)
          (.leaf false [(8, 0, 2)])
          (.split 3 (-625000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
        (.split 1 (-375000)
          (.split 3 (-625000) (.leaf false []) (.leaf false [(8, 0, 1)]))
          (.split 3 (-625000) (.leaf false []) (.leaf false [(8, 0, 2)]))))
      (.split 0 (-625000)
        (.split 1 (-375000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.split 1 (-375000)
          (.split 3 (-625000) (.leaf false []) (.leaf false []))
          (.split 3 (-625000) (.leaf false []) (.leaf false [(8, 0, 2)])))))
    = true := by
  decide +kernel

lemma sub_90 : checkTree
    ⟨-750000, -625000, -500000, -250000, 948750, 1035000, -250000, 0⟩
    (.split 1 (-375000)
      (.split 3 (-125000)
        (.split 2 (991875)
          (.split 0 (-687500)
            (.split 1 (-437500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)]))
            (.leaf false [(8, 0, 2)]))
          (.leaf false [(8, 0, 2)]))
        (.split 2 (991875) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 0, 2)])))
      (.split 3 (-125000)
        (.split 2 (991875) (.leaf false [(8, 0, 2)]) (.leaf false [(4, 2, 1), (8, 0, 2)]))
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_166 : checkTree
    ⟨-1000000, -875000, -500000, -250000, 1207500, 1293750, -750000, -500000⟩
    (.split 1 (-375000)
      (.split 3 (-625000)
        (.leaf false [(153, 0, 1)])
        (.split 2 (1250625) (.leaf true [(6, 2, 0)]) (.leaf true [(6, 2, 0)])))
      (.split 3 (-625000)
        (.split 2 (1250625)
          (.split 0 (-937500) (.leaf true [(6, 0, 2)]) (.leaf false [(153, 0, 2)]))
          (.leaf false [(153, 0, 2)]))
        (.leaf false [(4, 2, 1), (8, 0, 2), (153, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_179 : checkTree
    ⟨-750000, -500000, -250000, 0, 1207500, 1380000, -1000000, -500000⟩
    (.split 3 (-750000)
      (.split 2 (1293750)
        (.split 0 (-625000)
          (.split 1 (-125000)
            (.leaf false [(5, 2, 1), (14, 0, 2)])
            (.leaf false [(4, 0, 2), (5, 2, 1)]))
          (.prune 2))
        (.prune 2))
      (.split 2 (1293750)
        (.split 0 (-625000)
          (.split 1 (-125000)
            (.split 3 (-625000) (.leaf false [(4, 0, 2)]) (.leaf false [(4, 2, 1)]))
            (.split 3 (-625000) (.leaf false [(4, 0, 2)]) (.leaf false [(4, 2, 1)])))
          (.prune 2))
        (.prune 2)))
    = true := by
  decide +kernel

lemma sub_194 : checkTree
    ⟨-1000000, -875000, -375000, -250000, 1121250, 1164375, -250000, -125000⟩
    (.split 0 (-937500)
      (.split 1 (-312500)
        (.split 3 (-187500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 0, 2)]))
        (.split 3 (-187500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 0, 2)])))
      (.split 1 (-312500)
        (.split 3 (-187500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.leaf false [(8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_376 : checkTree
    ⟨-250000, 0, -1000000, -500000, 862500, 1035000, 0, 500000⟩
    (.split 1 (-750000)
      (.split 3 (250000)
        (.split 2 (948750)
          (.split 0 (-125000) (.split 1 (-875000) (.prune 4) (.prune 3)) (.prune 3))
          (.leaf false [(4, 2, 1), (8, 2, 0)]))
        (.split 2 (948750)
          (.split 0 (-125000) (.leaf false [(8, 2, 0), (9, 1, 2)]) (.prune 3))
          (.split 0 (-125000) (.leaf false [(8, 2, 0), (9, 1, 2)]) (.prune 3))))
      (.prune 3))
    = true := by
  decide +kernel

lemma sub_400 : checkTree
    ⟨-750000, -500000, -750000, -500000, 1207500, 1293750, 0, 250000⟩
    (.split 0 (-625000)
      (.split 1 (-625000)
        (.split 3 (125000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.split 3 (125000) (.leaf true [(3, 2, 0)]) (.leaf false [])))
      (.split 1 (-625000)
        (.split 3 (125000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 1)]))
        (.split 3 (125000) (.leaf true [(3, 2, 0)]) (.leaf false []))))
    = true := by
  decide +kernel

lemma sub_428 : checkTree
    ⟨-750000, -500000, -250000, 0, 1035000, 1121250, 0, 250000⟩
    (.split 0 (-625000)
      (.split 1 (-125000)
        (.split 3 (125000)
          (.leaf false [(4, 2, 1), (16, 0, 2)])
          (.leaf false [(4, 1, 2), (16, 0, 2)]))
        (.split 3 (125000) (.leaf false [(4, 1, 2), (16, 0, 2)]) (.leaf false [(16, 0, 2)])))
      (.split 1 (-125000)
        (.split 3 (125000) (.leaf false [(4, 1, 2)]) (.leaf false []))
        (.split 3 (125000)
          (.split 2 (1078125)
            (.split 0 (-562500)
              (.leaf false [(4, 1, 2)])
              (.split 1 (-62500) (.prune 3) (.prune 3)))
            (.split 0 (-562500) (.leaf false [(4, 1, 2)]) (.prune 2)))
          (.split 2 (1078125)
            (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3)))
            (.split 0 (-562500) (.leaf false []) (.prune 2))))))
    = true := by
  decide +kernel

lemma sub_467 : checkTree
    ⟨-750000, -500000, -250000, 0, 1121250, 1207500, 500000, 750000⟩
    (.split 0 (-625000)
      (.split 1 (-125000)
        (.split 3 (625000) (.leaf false [(2, 2, 0)]) (.leaf false [(2, 2, 0)]))
        (.split 3 (625000) (.leaf false [(2, 2, 0)]) (.leaf false [(2, 2, 1)])))
      (.split 1 (-125000)
        (.split 3 (625000) (.leaf false [(2, 2, 0)]) (.leaf false [(2, 2, 0)]))
        (.prune 2)))
    = true := by
  decide +kernel

lemma sub_689 : checkTree
    ⟨-1000000, -750000, 500000, 750000, 1207500, 1293750, -750000, -500000⟩
    (.split 0 (-875000)
      (.split 1 (625000) (.prune 0) (.prune 0))
      (.split 1 (625000)
        (.split 3 (-625000)
          (.leaf false [(8, 2, 1)])
          (.split 2 (1250625)
            (.leaf false [(4, 0, 2), (8, 2, 1)])
            (.leaf false [(4, 0, 2), (8, 2, 1)])))
        (.split 3 (-625000) (.leaf false [(8, 2, 1)]) (.leaf false [(4, 0, 2), (8, 2, 1)]))))
    = true := by
  decide +kernel

lemma sub_733 : checkTree
    ⟨-1000000, -750000, 250000, 500000, 862500, 948750, 250000, 500000⟩
    (.split 0 (-875000)
      (.split 1 (375000)
        (.split 3 (375000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
        (.prune 1))
      (.split 1 (375000)
        (.split 3 (375000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
        (.leaf false [(9, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_763 : checkTree
    ⟨-1000000, -500000, 500000, 1000000, 690000, 862500, 500000, 1000000⟩
    (.split 0 (-750000)
      (.prune 1)
      (.split 1 (750000)
        (.split 3 (750000)
          (.split 2 (776250) (.prune 1) (.split 0 (-625000) (.prune 1) (.leaf false [])))
          (.split 2 (776250)
            (.prune 1)
            (.split 0 (-625000)
              (.prune 1)
              (.split 1 (625000) (.leaf false [(6, 2, 0)]) (.prune 1)))))
        (.prune 1)))
    = true := by
  decide +kernel

end Depth1.Cover.S52
end
