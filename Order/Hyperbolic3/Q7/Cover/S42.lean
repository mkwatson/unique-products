/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S42`

Verified subtrees (`12` subtrees, kernel weight `431`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S42

open Depth1.CoverCheck

lemma sub_32 : checkTree
    ⟨-1000000, -750000, -250000, 0, 862500, 1035000, -1000000, -750000⟩
    (.split 2 (948750)
      (.split 0 (-875000)
        (.split 1 (-125000)
          (.split 3 (-875000) (.leaf false []) (.leaf false []))
          (.split 3 (-875000) (.leaf false []) (.leaf false [(8, 0, 2)])))
        (.split 1 (-125000) (.leaf false []) (.leaf false [(8, 2, 0)])))
      (.split 0 (-875000)
        (.split 1 (-125000)
          (.leaf false [(8, 2, 0), (153, 2, 0)])
          (.split 3 (-875000) (.leaf false []) (.leaf false [(8, 0, 1)])))
        (.split 1 (-125000) (.leaf false []) (.leaf false [(8, 2, 0)]))))
    = true := by
  decide +kernel

lemma sub_62 : checkTree
    ⟨-625000, -500000, -125000, 0, 776250, 862500, -250000, 0⟩
    (.split 3 (-125000)
      (.split 2 (819375)
        (.split 0 (-562500)
          (.leaf false [(8, 2, 1)])
          (.split 1 (-62500) (.prune 3) (.prune 3)))
        (.split 0 (-562500)
          (.leaf false [(8, 0, 2)])
          (.split 1 (-62500) (.prune 3) (.prune 3))))
      (.split 2 (819375)
        (.split 0 (-562500)
          (.leaf false [(8, 0, 2)])
          (.split 1 (-62500) (.prune 3) (.prune 3)))
        (.split 0 (-562500)
          (.leaf false [(8, 0, 2)])
          (.split 1 (-62500) (.prune 3) (.prune 3)))))
    = true := by
  decide +kernel

lemma sub_142 : checkTree
    ⟨-750000, -500000, -750000, -500000, 1207500, 1293750, -500000, -250000⟩
    (.split 0 (-625000)
      (.split 1 (-625000)
        (.split 3 (-375000)
          (.leaf false [(4, 2, 1)])
          (.split 2 (1250625) (.leaf true [(6, 1, 2)]) (.leaf false [(4, 2, 1)])))
        (.split 3 (-375000) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 2, 1), (8, 0, 2)])))
      (.split 1 (-625000)
        (.split 3 (-375000) (.leaf false [(4, 0, 1)]) (.leaf false [(4, 2, 1)]))
        (.split 3 (-375000) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 2, 1)]))))
    = true := by
  decide +kernel

lemma sub_154 : checkTree
    ⟨-875000, -750000, -250000, 0, 1035000, 1121250, -750000, -500000⟩
    (.split 1 (-125000)
      (.split 3 (-625000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
      (.split 3 (-625000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_183 : checkTree
    ⟨-1000000, -875000, -375000, -250000, 1121250, 1207500, -500000, -375000⟩
    (.split 2 (1164375)
      (.split 0 (-937500)
        (.split 1 (-312500)
          (.leaf false [(8, 0, 2)])
          (.split 3 (-437500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
        (.leaf false [(8, 0, 2)]))
      (.split 0 (-937500)
        (.split 1 (-312500)
          (.leaf false [(8, 0, 2)])
          (.split 3 (-437500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
        (.leaf false [(8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_287 : checkTree
    ⟨-500000, -250000, -750000, -500000, 1207500, 1380000, -250000, 0⟩
    (.split 2 (1293750)
      (.split 0 (-375000)
        (.split 1 (-625000)
          (.split 3 (-125000) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 2, 1)]))
          (.split 3 (-125000) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 2, 1)])))
        (.split 1 (-625000)
          (.split 3 (-125000) (.leaf false [(4, 1, 2)]) (.leaf false [(4, 2, 1)]))
          (.prune 2)))
      (.split 0 (-375000)
        (.split 1 (-625000)
          (.split 3 (-125000) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 2, 1)]))
          (.prune 2))
        (.prune 2)))
    = true := by
  decide +kernel

lemma sub_466 : checkTree
    ⟨-750000, -500000, -250000, 0, 1035000, 1121250, 500000, 750000⟩
    (.split 0 (-625000)
      (.split 1 (-125000)
        (.split 3 (625000) (.leaf false [(2, 2, 0), (9, 0, 2)]) (.leaf false [(9, 1, 2)]))
        (.split 3 (625000) (.leaf false []) (.leaf false [])))
      (.split 1 (-125000)
        (.leaf false [(2, 2, 0), (9, 1, 2), (17, 0, 2)])
        (.split 3 (625000)
          (.split 2 (1078125)
            (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3)))
            (.split 0 (-562500) (.leaf false [(2, 2, 0)]) (.prune 2)))
          (.split 2 (1078125)
            (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3)))
            (.split 0 (-562500) (.leaf false []) (.prune 2))))))
    = true := by
  decide +kernel

lemma sub_609 : checkTree
    ⟨-875000, -750000, 0, 125000, 1035000, 1121250, -500000, -250000⟩
    (.split 3 (-375000)
      (.split 2 (1078125)
        (.leaf false [(4, 2, 1), (8, 2, 1)])
        (.split 0 (-812500)
          (.leaf false [(4, 2, 1), (8, 2, 1)])
          (.leaf false [(4, 2, 1), (8, 0, 2)])))
      (.split 2 (1078125)
        (.split 0 (-812500)
          (.leaf false [(4, 2, 1), (8, 2, 1)])
          (.leaf false [(4, 2, 1), (8, 0, 2)]))
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_634 : checkTree
    ⟨-750000, -625000, 0, 250000, 1035000, 1121250, -250000, 0⟩
    (.split 1 (125000)
      (.split 3 (-125000) (.leaf false [(4, 2, 1), (8, 0, 2)]) (.leaf false [(4, 1, 2)]))
      (.split 3 (-125000) (.leaf false [(4, 2, 1), (8, 0, 2)]) (.leaf false [(4, 1, 2)])))
    = true := by
  decide +kernel

lemma sub_659 : checkTree
    ⟨-1000000, -875000, 0, 250000, 1207500, 1293750, -250000, 0⟩
    (.split 1 (125000)
      (.split 3 (-125000)
        (.split 2 (1250625)
          (.leaf false [(4, 2, 1), (8, 0, 2)])
          (.split 0 (-937500)
            (.leaf false [(4, 0, 2), (8, 0, 2)])
            (.leaf false [(4, 0, 2), (8, 0, 2)])))
        (.leaf false [(4, 2, 1)]))
      (.split 3 (-125000) (.leaf false [(4, 2, 1), (8, 0, 2)]) (.leaf false [(4, 2, 1)])))
    = true := by
  decide +kernel

lemma sub_662 : checkTree
    ⟨-1000000, -875000, 125000, 250000, 1293750, 1380000, -250000, 0⟩
    (.split 3 (-125000)
      (.split 2 (1336875) (.leaf false [(4, 0, 2)]) (.leaf false [(4, 0, 2)]))
      (.split 2 (1336875)
        (.leaf false [(4, 2, 1)])
        (.split 0 (-937500) (.leaf false [(4, 2, 1), (152, 2, 0)]) (.leaf false [(4, 2, 1)]))))
    = true := by
  decide +kernel

lemma sub_779 : checkTree
    ⟨-875000, -750000, 0, 250000, 1207500, 1293750, 0, 250000⟩
    (.split 1 (125000)
      (.split 3 (125000)
        (.leaf false [(4, 1, 2), (16, 0, 2)])
        (.split 2 (1250625) (.leaf false [(16, 0, 2)]) (.leaf false [(16, 0, 2)])))
      (.split 3 (125000) (.leaf false [(16, 2, 1)]) (.leaf false [(2, 2, 0), (16, 0, 2)])))
    = true := by
  decide +kernel

end Depth1.Cover.S42
end
