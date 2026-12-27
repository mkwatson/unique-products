/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S44`

Verified subtrees (`12` subtrees, kernel weight `431`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S44

open Depth1.CoverCheck

lemma sub_118 : checkTree
    ⟨-1000000, -750000, -750000, -500000, 1035000, 1121250, -250000, 0⟩
    (.split 0 (-875000)
      (.split 1 (-625000) (.prune 0) (.prune 0))
      (.split 1 (-625000)
        (.split 3 (-125000) (.leaf true [(6, 1, 2)]) (.leaf true [(6, 1, 2)]))
        (.split 3 (-125000)
          (.leaf true [(6, 1, 2)])
          (.split 2 (1078125)
            (.leaf false [(8, 2, 0)])
            (.split 0 (-812500)
              (.split 1 (-562500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)]))
              (.split 1 (-562500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 0, 2)])))))))
    = true := by
  decide +kernel

lemma sub_177 : checkTree
    ⟨-750000, -500000, -500000, -250000, 1207500, 1380000, -1000000, -750000⟩
    (.split 2 (1293750)
      (.split 0 (-625000)
        (.split 1 (-375000)
          (.split 3 (-875000) (.leaf false [(14, 0, 2)]) (.leaf false []))
          (.leaf false [(5, 2, 1), (14, 0, 2)]))
        (.split 1 (-375000)
          (.split 3 (-875000) (.leaf false [(5, 2, 0)]) (.leaf false [(5, 2, 0)]))
          (.prune 2)))
      (.split 0 (-625000)
        (.split 1 (-375000)
          (.split 3 (-875000) (.leaf false [(5, 2, 0)]) (.leaf false [(14, 0, 2)]))
          (.prune 2))
        (.prune 2)))
    = true := by
  decide +kernel

lemma sub_189 : checkTree
    ⟨-875000, -750000, -500000, -375000, 1035000, 1121250, -250000, -125000⟩
    (.split 2 (1078125)
      (.split 0 (-812500)
        (.leaf true [(6, 1, 2)])
        (.split 1 (-437500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
      (.split 0 (-812500)
        (.split 1 (-437500)
          (.split 3 (-187500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
          (.split 3 (-187500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
        (.leaf false [(8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_212 : checkTree
    ⟨-1000000, -875000, -250000, -125000, 1035000, 1121250, -250000, 0⟩
    (.split 3 (-125000)
      (.split 2 (1078125)
        (.split 0 (-937500)
          (.leaf true [(6, 1, 2)])
          (.split 1 (-187500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))
        (.split 0 (-937500)
          (.split 1 (-187500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
          (.split 1 (-187500)
            (.split 3 (-187500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
            (.leaf false [(8, 0, 2)]))))
      (.leaf false [(4, 2, 1), (8, 0, 2)]))
    = true := by
  decide +kernel

lemma sub_223 : checkTree
    ⟨-625000, -500000, -500000, -250000, 1121250, 1207500, -500000, -250000⟩
    (.split 1 (-375000)
      (.split 3 (-375000) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 2, 1)]))
      (.split 3 (-375000) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 2, 1)])))
    = true := by
  decide +kernel

lemma sub_346 : checkTree
    ⟨-750000, -500000, -500000, -250000, 690000, 776250, 500000, 750000⟩
    (.split 0 (-625000)
      (.prune 1)
      (.split 1 (-375000)
        (.prune 1)
        (.split 3 (625000)
          (.split 2 (733125)
            (.prune 1)
            (.split 0 (-562500)
              (.split 1 (-312500) (.prune 1) (.prune 1))
              (.split 1 (-312500) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))))
          (.split 2 (733125)
            (.prune 1)
            (.split 0 (-562500) (.leaf false [(9, 2, 1)]) (.leaf false [(9, 1, 2)]))))))
    = true := by
  decide +kernel

lemma sub_551 : checkTree
    ⟨-1000000, -750000, 500000, 1000000, 862500, 1035000, -1000000, -500000⟩
    (.split 1 (750000)
      (.split 3 (-750000)
        (.split 2 (948750)
          (.split 0 (-875000) (.prune 1) (.leaf false [(8, 2, 1)]))
          (.split 0 (-875000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))
        (.split 2 (948750)
          (.split 0 (-875000)
            (.prune 1)
            (.split 1 (625000) (.leaf false [(8, 2, 1)]) (.prune 1)))
          (.split 0 (-875000)
            (.split 1 (625000) (.prune 0) (.prune 0))
            (.split 1 (625000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))))
      (.prune 0))
    = true := by
  decide +kernel

lemma sub_648 : checkTree
    ⟨-1000000, -875000, 125000, 250000, 1207500, 1293750, -375000, -250000⟩
    (.split 2 (1250625)
      (.split 0 (-937500)
        (.split 1 (187500)
          (.leaf false [(4, 0, 2), (8, 0, 2)])
          (.leaf false [(4, 0, 2), (8, 0, 2)]))
        (.leaf false [(4, 0, 2), (8, 0, 2)]))
      (.split 0 (-937500)
        (.split 1 (187500)
          (.leaf false [(4, 0, 2), (8, 0, 2)])
          (.leaf false [(4, 0, 2), (8, 0, 2)]))
        (.leaf false [(4, 0, 2), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_673 : checkTree
    ⟨-875000, -750000, 250000, 500000, 1293750, 1380000, -500000, -250000⟩
    (.split 1 (375000)
      (.split 3 (-375000) (.leaf false [(4, 0, 2), (8, 0, 2)]) (.leaf false [(4, 0, 2)]))
      (.split 3 (-375000) (.leaf false [(4, 0, 2), (8, 0, 2)]) (.leaf false [(4, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_715 : checkTree
    ⟨-750000, -500000, 500000, 750000, 1207500, 1293750, -500000, -250000⟩
    (.split 0 (-625000)
      (.split 1 (625000)
        (.split 3 (-375000) (.leaf false [(4, 0, 2), (8, 0, 2)]) (.leaf false [(4, 0, 2)]))
        (.split 3 (-375000) (.leaf false [(4, 0, 2), (8, 0, 2)]) (.leaf false [(4, 0, 2)])))
      (.split 1 (625000)
        (.leaf false [(4, 0, 2), (8, 0, 2)])
        (.leaf false [(4, 0, 2), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_738 : checkTree
    ⟨-750000, -500000, 250000, 500000, 862500, 1035000, 0, 250000⟩
    (.split 2 (948750)
      (.split 0 (-625000)
        (.split 1 (375000)
          (.leaf false [(9, 0, 2)])
          (.split 3 (125000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)])))
        (.split 1 (375000)
          (.split 3 (125000) (.leaf false []) (.leaf false []))
          (.leaf false [(9, 0, 2)])))
      (.split 0 (-625000)
        (.split 1 (375000)
          (.split 3 (125000) (.leaf false []) (.leaf false []))
          (.split 3 (125000) (.leaf false []) (.leaf false [])))
        (.split 1 (375000)
          (.split 3 (125000) (.leaf false []) (.leaf false []))
          (.leaf false [(9, 0, 2), (16, 2, 1)]))))
    = true := by
  decide +kernel

lemma sub_784 : checkTree
    ⟨-1000000, -750000, 0, 250000, 1207500, 1293750, 250000, 500000⟩
    (.split 0 (-875000)
      (.split 1 (125000)
        (.split 3 (375000)
          (.split 2 (1250625)
            (.split 0 (-937500)
              (.split 1 (62500) (.leaf false []) (.leaf false []))
              (.leaf false [(16, 0, 2)]))
            (.split 0 (-937500)
              (.split 1 (62500) (.leaf false [(16, 2, 1)]) (.leaf false []))
              (.leaf false [])))
          (.leaf false []))
        (.split 3 (375000)
          (.split 2 (1250625)
            (.split 0 (-937500)
              (.split 1 (187500) (.leaf false []) (.leaf false []))
              (.leaf false []))
            (.leaf false []))
          (.leaf false [])))
      (.split 1 (125000)
        (.split 3 (375000) (.leaf false [(2, 2, 0)]) (.leaf false [(2, 2, 1)]))
        (.split 3 (375000) (.leaf false []) (.leaf false []))))
    = true := by
  decide +kernel

end Depth1.Cover.S44
end
