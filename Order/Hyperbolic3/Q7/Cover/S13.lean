/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S13`

Verified subtrees (`12` subtrees, kernel weight `430`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S13

open Depth1.CoverCheck

lemma sub_134 : checkTree
    ⟨-875000, -750000, -750000, -625000, 1207500, 1293750, -250000, 0⟩
    (.split 3 (-125000)
      (.split 2 (1250625) (.leaf true [(6, 1, 2)]) (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 2 (1250625)
        (.split 0 (-812500) (.prune 0) (.leaf false [(8, 0, 2)]))
        (.split 0 (-812500) (.prune 0) (.leaf false [(8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_208 : checkTree
    ⟨-1000000, -875000, -125000, 0, 1121250, 1207500, -500000, -375000⟩
    (.split 2 (1164375)
      (.split 0 (-937500)
        (.split 1 (-62500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
        (.split 1 (-62500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))
      (.split 0 (-937500)
        (.split 1 (-62500)
          (.split 3 (-437500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
          (.leaf false [(8, 2, 1)]))
        (.split 1 (-62500)
          (.split 3 (-437500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
          (.split 3 (-437500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))))
    = true := by
  decide +kernel

lemma sub_364 : checkTree
    ⟨-1000000, -750000, -250000, 0, 948750, 1035000, 500000, 750000⟩
    (.split 0 (-875000)
      (.split 1 (-125000)
        (.split 3 (625000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 1)]))
        (.split 3 (625000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 1)])))
      (.split 1 (-125000)
        (.split 3 (625000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 1, 2)]))
        (.split 3 (625000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 1, 2)]))))
    = true := by
  decide +kernel

lemma sub_491 : checkTree
    ⟨-1000000, -750000, 0, 500000, 690000, 862500, -1000000, -500000⟩
    (.split 1 (250000)
      (.split 3 (-750000)
        (.split 2 (776250)
          (.prune 1)
          (.split 0 (-875000)
            (.prune 1)
            (.split 1 (125000) (.leaf false [(8, 2, 0)]) (.prune 1))))
        (.split 2 (776250)
          (.prune 1)
          (.split 0 (-875000)
            (.prune 1)
            (.split 1 (125000)
              (.split 3 (-625000)
                (.leaf false [(8, 2, 0)])
                (.split 2 (819375) (.prune 1) (.leaf false [(8, 2, 1)])))
              (.prune 1)))))
      (.prune 1))
    = true := by
  decide +kernel

lemma sub_504 : checkTree
    ⟨-750000, -500000, 0, 250000, 862500, 1035000, -1000000, -750000⟩
    (.split 2 (948750)
      (.split 0 (-625000)
        (.leaf false [(8, 2, 0), (14, 2, 0)])
        (.split 1 (125000)
          (.split 3 (-875000)
            (.split 2 (905625)
              (.split 0 (-562500) (.leaf false []) (.prune 3))
              (.split 0 (-562500) (.leaf false []) (.prune 3)))
            (.split 2 (905625)
              (.split 0 (-562500) (.leaf false []) (.prune 3))
              (.split 0 (-562500) (.leaf false []) (.prune 3))))
          (.leaf false [(8, 2, 0)])))
      (.split 0 (-625000)
        (.split 1 (125000) (.leaf false [(8, 2, 0), (14, 0, 2)]) (.leaf false [(8, 2, 0)]))
        (.split 1 (125000)
          (.split 3 (-875000)
            (.split 2 (991875)
              (.split 0 (-562500) (.leaf false []) (.prune 3))
              (.split 0 (-562500) (.leaf false []) (.prune 3)))
            (.split 2 (991875)
              (.split 0 (-562500) (.leaf false []) (.prune 3))
              (.split 0 (-562500) (.leaf false []) (.prune 3))))
          (.leaf false [(8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_517 : checkTree
    ⟨-625000, -500000, 0, 250000, 690000, 776250, -250000, 0⟩
    (.split 1 (125000)
      (.split 3 (-125000)
        (.split 2 (733125)
          (.split 0 (-562500) (.leaf false [(8, 2, 1)]) (.prune 3))
          (.split 0 (-562500) (.leaf false [(8, 2, 1)]) (.prune 3)))
        (.split 2 (733125)
          (.split 0 (-562500) (.leaf false [(8, 0, 2), (9, 0, 2)]) (.prune 3))
          (.split 0 (-562500) (.leaf false [(8, 0, 2)]) (.prune 3))))
      (.split 3 (-125000)
        (.leaf false [(4, 2, 1), (8, 2, 1)])
        (.leaf false [(4, 1, 2), (8, 0, 2), (9, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_532 : checkTree
    ⟨-1000000, -750000, 250000, 500000, 948750, 1035000, -500000, -250000⟩
    (.split 0 (-875000)
      (.split 1 (375000)
        (.split 3 (-375000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
        (.split 3 (-375000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))
      (.split 1 (375000)
        (.split 3 (-375000) (.leaf false [(8, 2, 1)]) (.leaf false [(4, 0, 2), (8, 2, 1)]))
        (.split 3 (-375000) (.leaf false [(8, 2, 1)]) (.leaf false [(4, 0, 2), (8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_542 : checkTree
    ⟨-750000, -625000, 0, 250000, 948750, 1035000, -250000, 0⟩
    (.split 1 (125000)
      (.split 3 (-125000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 3 (-125000) (.leaf false [(4, 2, 1), (8, 0, 2)]) (.leaf false [(4, 1, 2)])))
    = true := by
  decide +kernel

lemma sub_623 : checkTree
    ⟨-875000, -750000, 250000, 500000, 1035000, 1121250, -500000, -250000⟩
    (.split 1 (375000)
      (.split 3 (-375000)
        (.leaf false [(4, 2, 1), (8, 2, 1)])
        (.leaf false [(4, 0, 2), (8, 0, 2)]))
      (.split 3 (-375000)
        (.leaf false [(4, 0, 2), (8, 2, 1)])
        (.leaf false [(4, 0, 2), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_626 : checkTree
    ⟨-1000000, -875000, 375000, 500000, 1121250, 1207500, -500000, -250000⟩
    (.split 3 (-375000)
      (.split 2 (1164375)
        (.split 0 (-937500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
        (.split 0 (-937500)
          (.split 1 (437500) (.prune 0) (.prune 0))
          (.leaf false [(4, 0, 2), (8, 2, 1)])))
      (.leaf false [(4, 0, 2), (8, 0, 2)]))
    = true := by
  decide +kernel

lemma sub_751 : checkTree
    ⟨-1000000, -750000, 250000, 500000, 948750, 1035000, 500000, 750000⟩
    (.split 0 (-875000)
      (.split 1 (375000)
        (.split 3 (625000)
          (.split 2 (991875) (.leaf false [(9, 0, 1)]) (.leaf false [(9, 0, 1)]))
          (.leaf false [(9, 0, 1)]))
        (.split 3 (625000) (.leaf false [(9, 0, 1)]) (.leaf false [(9, 0, 1)])))
      (.split 1 (375000)
        (.split 3 (625000) (.leaf false [(9, 1, 2)]) (.leaf false []))
        (.leaf false [(9, 1, 2)])))
    = true := by
  decide +kernel

lemma sub_790 : checkTree
    ⟨-750000, -500000, 250000, 500000, 1207500, 1380000, 0, 500000⟩
    (.split 3 (250000)
      (.split 2 (1293750)
        (.split 0 (-625000)
          (.split 1 (375000)
            (.split 3 (125000) (.leaf false [(16, 0, 2)]) (.leaf false []))
            (.split 3 (125000) (.leaf false []) (.leaf false [])))
          (.split 1 (375000) (.prune 2) (.split 3 (125000) (.leaf false []) (.leaf false []))))
        (.split 0 (-625000)
          (.split 1 (375000) (.prune 2) (.split 3 (125000) (.leaf false []) (.leaf false [])))
          (.prune 2)))
      (.split 2 (1293750)
        (.split 0 (-625000)
          (.split 1 (375000) (.leaf false [(2, 2, 1)]) (.leaf false [(2, 2, 1)]))
          (.split 1 (375000) (.prune 2) (.leaf false [(2, 2, 1)])))
        (.split 0 (-625000)
          (.split 1 (375000) (.prune 2) (.split 3 (375000) (.leaf false []) (.leaf false [])))
          (.prune 2))))
    = true := by
  decide +kernel

end Depth1.Cover.S13
end
