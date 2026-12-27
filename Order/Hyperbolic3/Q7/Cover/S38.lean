/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S38`

Verified subtrees (`12` subtrees, kernel weight `431`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S38

open Depth1.CoverCheck

lemma sub_46 : checkTree
    ⟨-625000, -500000, -500000, -375000, 776250, 862500, -250000, 0⟩
    (.split 3 (-125000)
      (.split 2 (819375) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)]))
      (.split 2 (819375) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)])))
    = true := by
  decide +kernel

lemma sub_50 : checkTree
    ⟨-625000, -500000, -125000, 0, 690000, 776250, -500000, -250000⟩
    (.split 3 (-375000)
      (.split 2 (733125)
        (.split 0 (-562500)
          (.split 1 (-62500) (.prune 1) (.prune 1))
          (.split 1 (-62500) (.prune 3) (.prune 3)))
        (.split 0 (-562500)
          (.split 1 (-62500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)]))
          (.split 1 (-62500) (.prune 3) (.prune 3))))
      (.split 2 (733125)
        (.split 0 (-562500)
          (.split 1 (-62500) (.prune 1) (.prune 1))
          (.split 1 (-62500) (.prune 3) (.prune 3)))
        (.split 0 (-562500)
          (.split 1 (-62500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
          (.split 1 (-62500) (.prune 3) (.prune 3)))))
    = true := by
  decide +kernel

lemma sub_73 : checkTree
    ⟨-875000, -750000, -250000, -125000, 862500, 948750, -500000, -250000⟩
    (.split 3 (-375000)
      (.split 2 (905625)
        (.split 0 (-812500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)]))
        (.split 0 (-812500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)])))
      (.split 2 (905625)
        (.split 0 (-812500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
        (.split 0 (-812500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))))
    = true := by
  decide +kernel

lemma sub_158 : checkTree
    ⟨-750000, -500000, -500000, -250000, 1035000, 1207500, -750000, -500000⟩
    (.split 2 (1121250)
      (.split 0 (-625000)
        (.split 1 (-375000) (.leaf false [(8, 0, 2)]) (.leaf false [(4, 2, 1), (8, 0, 2)]))
        (.split 1 (-375000)
          (.split 3 (-625000) (.leaf false []) (.leaf false []))
          (.split 3 (-625000) (.leaf false []) (.leaf false [(4, 0, 2)]))))
      (.split 0 (-625000)
        (.split 1 (-375000)
          (.split 3 (-625000) (.leaf false []) (.leaf false []))
          (.split 3 (-625000) (.leaf false []) (.leaf false [(4, 2, 1)])))
        (.split 1 (-375000)
          (.split 3 (-625000) (.leaf false []) (.leaf false [(4, 0, 2)]))
          (.leaf false [(4, 2, 1), (5, 2, 1), (14, 2, 1)]))))
    = true := by
  decide +kernel

lemma sub_235 : checkTree
    ⟨-1000000, -875000, -375000, -250000, 1207500, 1293750, -500000, -375000⟩
    (.split 2 (1250625)
      (.split 0 (-937500)
        (.split 1 (-312500)
          (.leaf false [(8, 0, 2)])
          (.split 3 (-437500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
        (.split 1 (-312500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
      (.leaf false [(4, 2, 1), (8, 0, 2)]))
    = true := by
  decide +kernel

lemma sub_257 : checkTree
    ⟨-1000000, -875000, -250000, -125000, 1293750, 1380000, -500000, -250000⟩
    (.split 3 (-375000)
      (.split 2 (1336875)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.split 0 (-937500)
          (.leaf false [(4, 2, 1), (8, 0, 2)])
          (.leaf false [(4, 2, 1), (8, 0, 2)])))
      (.split 2 (1336875)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.split 0 (-937500)
          (.leaf false [(4, 2, 1), (8, 0, 2)])
          (.leaf false [(4, 2, 1), (8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_272 : checkTree
    ⟨-750000, -500000, -500000, -250000, 1207500, 1293750, -250000, 0⟩
    (.split 0 (-625000)
      (.split 1 (-375000)
        (.split 3 (-125000)
          (.leaf false [(4, 2, 1), (8, 0, 2)])
          (.leaf false [(4, 2, 1), (8, 0, 2)]))
        (.split 3 (-125000)
          (.leaf false [(4, 2, 1), (8, 0, 2)])
          (.leaf false [(4, 2, 1), (8, 0, 2)])))
      (.split 1 (-375000)
        (.split 3 (-125000) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 2, 1)]))
        (.prune 2)))
    = true := by
  decide +kernel

lemma sub_434 : checkTree
    ⟨-1000000, -875000, -375000, -250000, 1293750, 1380000, 0, 250000⟩
    (.split 3 (125000)
      (.split 2 (1336875)
        (.split 0 (-937500) (.leaf true [(3, 1, 2)]) (.leaf false [(4, 2, 1)]))
        (.split 0 (-937500)
          (.split 1 (-312500) (.leaf false []) (.leaf false []))
          (.split 1 (-312500) (.leaf false []) (.leaf false [(4, 2, 1)]))))
      (.split 2 (1336875)
        (.split 0 (-937500)
          (.leaf true [(151, 2, 0)])
          (.leaf false [(16, 0, 2), (29, 0, 2), (152, 2, 1)]))
        (.split 0 (-937500)
          (.split 1 (-312500) (.leaf true []) (.leaf true []))
          (.split 1 (-312500) (.leaf false []) (.leaf false [])))))
    = true := by
  decide +kernel

lemma sub_518 : checkTree
    ⟨-750000, -625000, 0, 250000, 776250, 862500, -250000, 0⟩
    (.split 1 (125000)
      (.split 3 (-125000)
        (.split 2 (819375) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
        (.leaf false [(8, 0, 2), (9, 0, 2)]))
      (.split 3 (-125000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 0, 2), (9, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_580 : checkTree
    ⟨-750000, -500000, 250000, 500000, 1035000, 1121250, -1000000, -750000⟩
    (.split 0 (-625000)
      (.split 1 (375000)
        (.leaf false [(8, 2, 0)])
        (.split 3 (-875000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
      (.split 1 (375000) (.leaf false [(4, 2, 1), (8, 2, 0)]) (.leaf false [(8, 2, 0)])))
    = true := by
  decide +kernel

lemma sub_582 : checkTree
    ⟨-750000, -625000, 250000, 500000, 1035000, 1121250, -750000, -500000⟩
    (.split 1 (375000)
      (.split 3 (-625000) (.leaf false [(8, 0, 2)]) (.leaf false [(4, 0, 2), (8, 0, 2)]))
      (.split 3 (-625000) (.leaf false [(8, 2, 1)]) (.leaf false [(4, 0, 2), (8, 2, 1)])))
    = true := by
  decide +kernel

lemma sub_768 : checkTree
    ⟨-1000000, -875000, 0, 250000, 1121250, 1207500, 0, 250000⟩
    (.split 1 (125000)
      (.split 3 (125000)
        (.leaf false [(4, 1, 2), (152, 2, 0)])
        (.split 2 (1164375)
          (.leaf false [(9, 0, 2), (29, 2, 0)])
          (.leaf false [(16, 2, 1), (29, 0, 2)])))
      (.split 3 (125000)
        (.leaf false [(29, 2, 0)])
        (.split 2 (1164375) (.leaf false []) (.leaf false [(16, 2, 1)]))))
    = true := by
  decide +kernel

end Depth1.Cover.S38
end
