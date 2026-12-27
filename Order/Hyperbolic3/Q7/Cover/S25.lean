/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S25`

Verified subtrees (`13` subtrees, kernel weight `430`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S25

open Depth1.CoverCheck

lemma sub_34 : checkTree
    ⟨-1000000, -750000, -250000, 0, 948750, 1035000, -750000, -500000⟩
    (.split 0 (-875000)
      (.split 1 (-125000)
        (.split 3 (-625000) (.leaf true [(6, 1, 0)]) (.leaf false [(8, 2, 0)]))
        (.split 3 (-625000)
          (.leaf false [(8, 2, 0)])
          (.split 2 (991875)
            (.leaf false [(8, 2, 0)])
            (.split 0 (-937500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)])))))
      (.split 1 (-125000)
        (.split 3 (-625000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.split 3 (-625000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_54 : checkTree
    ⟨-625000, -500000, -125000, 0, 776250, 862500, -500000, -250000⟩
    (.split 3 (-375000)
      (.split 2 (819375)
        (.split 0 (-562500)
          (.leaf false [(8, 2, 0)])
          (.split 1 (-62500) (.prune 3) (.prune 3)))
        (.split 0 (-562500)
          (.leaf false [(8, 0, 2)])
          (.split 1 (-62500) (.prune 3) (.prune 3))))
      (.split 2 (819375)
        (.split 0 (-562500)
          (.split 1 (-62500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
          (.split 1 (-62500) (.prune 3) (.prune 3)))
        (.split 0 (-562500)
          (.split 1 (-62500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
          (.split 1 (-62500) (.prune 3) (.prune 3)))))
    = true := by
  decide +kernel

lemma sub_99 : checkTree
    ⟨-625000, -500000, -250000, 0, 862500, 948750, -250000, 0⟩
    (.split 1 (-125000)
      (.split 3 (-125000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 3 (-125000)
        (.split 2 (905625)
          (.split 0 (-562500)
            (.leaf false [(4, 2, 1), (8, 0, 2)])
            (.split 1 (-62500) (.prune 3) (.prune 3)))
          (.split 0 (-562500)
            (.leaf false [(4, 2, 1), (8, 0, 2)])
            (.split 1 (-62500) (.prune 3) (.prune 3))))
        (.split 2 (905625)
          (.split 0 (-562500)
            (.leaf false [(4, 2, 1), (8, 0, 2)])
            (.split 1 (-62500) (.prune 3) (.prune 3)))
          (.split 0 (-562500)
            (.leaf false [(4, 2, 1), (8, 0, 2)])
            (.split 1 (-62500) (.prune 3) (.prune 3))))))
    = true := by
  decide +kernel

lemma sub_100 : checkTree
    ⟨-750000, -625000, -250000, 0, 948750, 1035000, -250000, 0⟩
    (.split 1 (-125000)
      (.split 3 (-125000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2), (16, 0, 2)]))
      (.split 3 (-125000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_107 : checkTree
    ⟨-250000, 0, -1000000, -500000, 862500, 1035000, -500000, 0⟩
    (.split 1 (-750000)
      (.split 3 (-250000)
        (.split 2 (948750) (.leaf true []) (.leaf false [(4, 0, 1)]))
        (.split 2 (948750)
          (.split 0 (-125000) (.leaf true []) (.prune 3))
          (.split 0 (-125000) (.leaf true [(6, 1, 2)]) (.prune 3))))
      (.prune 3))
    = true := by
  decide +kernel

lemma sub_228 : checkTree
    ⟨-750000, -625000, -250000, 0, 1035000, 1121250, -500000, -250000⟩
    (.split 1 (-125000)
      (.split 3 (-375000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 3 (-375000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_261 : checkTree
    ⟨-1000000, -875000, -250000, -125000, 1207500, 1293750, -250000, 0⟩
    (.split 3 (-125000)
      (.split 2 (1250625)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.leaf false [(4, 2, 1), (8, 0, 2), (16, 0, 2)]))
    = true := by
  decide +kernel

lemma sub_275 : checkTree
    ⟨-500000, -250000, -1000000, -750000, 1035000, 1207500, -1000000, -500000⟩
    (.split 3 (-750000) (.leaf true []) (.split 2 (1121250) (.leaf true []) (.leaf true [])))
    = true := by
  decide +kernel

lemma sub_315 : checkTree
    ⟨-750000, -625000, -250000, 0, 776250, 862500, 0, 250000⟩
    (.split 1 (-125000)
      (.split 3 (125000) (.leaf false [(8, 0, 2), (9, 0, 2)]) (.leaf false [(9, 0, 2)]))
      (.split 3 (125000) (.leaf false [(8, 0, 2), (9, 0, 2)]) (.leaf false [(9, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_323 : checkTree
    ⟨-875000, -750000, -500000, -250000, 948750, 1035000, 0, 250000⟩
    (.split 1 (-375000)
      (.split 3 (125000)
        (.split 2 (991875) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 0, 2)]))
        (.leaf true [(3, 1, 2), (7, 1, 2)]))
      (.split 3 (125000)
        (.leaf false [(8, 0, 2), (16, 0, 2)])
        (.leaf false [(8, 0, 2), (9, 0, 2), (16, 2, 1)])))
    = true := by
  decide +kernel

lemma sub_593 : checkTree
    ⟨-1000000, -750000, 250000, 500000, 1207500, 1293750, -1000000, -750000⟩
    (.split 0 (-875000)
      (.split 1 (375000)
        (.split 3 (-875000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.split 3 (-875000)
          (.leaf false [(8, 0, 2)])
          (.split 2 (1250625) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))))
      (.split 1 (375000)
        (.split 3 (-875000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.split 3 (-875000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_629 : checkTree
    ⟨-875000, -750000, 250000, 500000, 1035000, 1121250, -250000, 0⟩
    (.split 1 (375000)
      (.split 3 (-125000) (.leaf false [(4, 2, 1), (8, 0, 2)]) (.leaf false [(4, 1, 2)]))
      (.split 3 (-125000) (.leaf false [(4, 2, 1), (8, 0, 2)]) (.leaf false [])))
    = true := by
  decide +kernel

lemma sub_697 : checkTree
    ⟨-625000, -500000, 500000, 750000, 1207500, 1293750, -750000, -500000⟩
    (.split 1 (625000)
      (.split 3 (-625000)
        (.leaf false [(4, 0, 2), (8, 0, 2)])
        (.leaf false [(4, 0, 2), (8, 0, 2)]))
      (.split 3 (-625000)
        (.leaf false [(4, 0, 2), (8, 0, 2)])
        (.leaf false [(4, 0, 2), (8, 0, 2)])))
    = true := by
  decide +kernel

end Depth1.Cover.S25
end
