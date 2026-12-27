/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S53`

Verified subtrees (`13` subtrees, kernel weight `435`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S53

open Depth1.CoverCheck

lemma sub_9 : checkTree
    ⟨-1000000, -500000, -1000000, -500000, 690000, 862500, -1000000, -500000⟩
    (.split 0 (-750000)
      (.prune 1)
      (.split 1 (-750000)
        (.prune 1)
        (.split 3 (-750000)
          (.split 2 (776250)
            (.prune 1)
            (.split 0 (-625000)
              (.prune 1)
              (.split 1 (-625000) (.prune 1) (.leaf false [(7, 0, 1)]))))
          (.split 2 (776250)
            (.prune 1)
            (.split 0 (-625000)
              (.prune 1)
              (.split 1 (-625000) (.prune 1) (.leaf false [(7, 1, 2)])))))))
    = true := by
  decide +kernel

lemma sub_67 : checkTree
    ⟨-1000000, -875000, -500000, -250000, 862500, 948750, -250000, 0⟩
    (.split 1 (-375000)
      (.prune 1)
      (.split 3 (-125000)
        (.split 2 (905625) (.prune 1) (.leaf false [(8, 2, 1)]))
        (.leaf true [(6, 1, 2)])))
    = true := by
  decide +kernel

lemma sub_70 : checkTree
    ⟨-875000, -750000, -500000, -375000, 948750, 1035000, -250000, 0⟩
    (.split 3 (-125000)
      (.leaf true [(6, 1, 2)])
      (.split 2 (991875)
        (.split 0 (-812500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 0)]))
        (.split 0 (-812500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 0)]))))
    = true := by
  decide +kernel

lemma sub_128 : checkTree
    ⟨-750000, -625000, -750000, -500000, 1121250, 1207500, -250000, 0⟩
    (.split 1 (-625000)
      (.split 3 (-125000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.split 2 (1164375) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
      (.split 3 (-125000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_181 : checkTree
    ⟨-875000, -750000, -500000, -250000, 1035000, 1121250, -500000, -250000⟩
    (.split 1 (-375000)
      (.split 3 (-375000) (.leaf true [(6, 1, 2)]) (.leaf true [(6, 1, 2), (158, 1, 2)]))
      (.split 3 (-375000)
        (.leaf false [(8, 0, 2)])
        (.split 2 (1078125)
          (.split 0 (-812500)
            (.split 1 (-312500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
            (.leaf false [(8, 0, 2)]))
          (.split 0 (-812500)
            (.split 1 (-312500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
            (.leaf false [(4, 2, 1), (8, 0, 2)])))))
    = true := by
  decide +kernel

lemma sub_192 : checkTree
    ⟨-1000000, -875000, -500000, -375000, 1121250, 1207500, -250000, -125000⟩
    (.split 2 (1164375)
      (.split 0 (-937500)
        (.leaf true [(6, 1, 2)])
        (.split 1 (-437500)
          (.split 3 (-187500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
          (.split 3 (-187500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))))
      (.split 0 (-937500)
        (.split 1 (-437500) (.prune 0) (.prune 0))
        (.split 1 (-437500)
          (.split 3 (-187500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
          (.split 3 (-187500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))))
    = true := by
  decide +kernel

lemma sub_201 : checkTree
    ⟨-1000000, -875000, -125000, 0, 1035000, 1121250, -375000, -250000⟩
    (.split 2 (1078125)
      (.split 0 (-937500)
        (.leaf true [(6, 1, 2)])
        (.split 1 (-62500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))
      (.split 0 (-937500)
        (.split 1 (-62500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
        (.split 1 (-62500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))))
    = true := by
  decide +kernel

lemma sub_213 : checkTree
    ⟨-1000000, -875000, -125000, 0, 1035000, 1121250, -250000, 0⟩
    (.split 3 (-125000)
      (.split 2 (1078125)
        (.split 0 (-937500)
          (.leaf false [(8, 2, 1)])
          (.split 1 (-62500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
        (.split 0 (-937500)
          (.split 1 (-62500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 0, 2)]))
          (.leaf false [(4, 2, 1), (8, 0, 2)])))
      (.leaf false [(4, 2, 1), (8, 0, 2)]))
    = true := by
  decide +kernel

lemma sub_238 : checkTree
    ⟨-1000000, -875000, -500000, -375000, 1293750, 1380000, -500000, -250000⟩
    (.split 3 (-375000)
      (.split 2 (1336875)
        (.split 0 (-937500) (.leaf true [(6, 2, 0)]) (.leaf true [(6, 2, 0)]))
        (.split 0 (-937500) (.leaf true [(6, 2, 0)]) (.leaf true [(6, 2, 0)])))
      (.split 2 (1336875)
        (.split 0 (-937500)
          (.split 1 (-437500) (.prune 0) (.prune 0))
          (.leaf false [(4, 2, 1), (8, 0, 2)]))
        (.split 0 (-937500)
          (.split 1 (-437500) (.prune 0) (.prune 0))
          (.leaf false [(4, 2, 1), (8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_427 : checkTree
    ⟨-750000, -500000, -500000, -250000, 1121250, 1207500, 250000, 500000⟩
    (.split 0 (-625000)
      (.split 1 (-375000)
        (.split 3 (375000) (.leaf false [(16, 0, 2)]) (.leaf true [(15, 2, 0)]))
        (.split 3 (375000) (.leaf false [(16, 0, 2)]) (.leaf false [])))
      (.split 1 (-375000)
        (.split 3 (375000) (.leaf false []) (.leaf false []))
        (.leaf false [(9, 0, 2), (29, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_450 : checkTree
    ⟨-1000000, -875000, -125000, 0, 1207500, 1293750, 250000, 500000⟩
    (.split 3 (375000)
      (.split 2 (1250625)
        (.split 0 (-937500)
          (.leaf false [(16, 2, 1)])
          (.split 1 (-62500) (.leaf false [(16, 0, 2)]) (.leaf false [(16, 0, 2)])))
        (.split 0 (-937500)
          (.split 1 (-62500) (.leaf false [(16, 2, 1)]) (.leaf false [(16, 2, 1)]))
          (.split 1 (-62500) (.leaf false [(16, 0, 2)]) (.leaf false []))))
      (.leaf false []))
    = true := by
  decide +kernel

lemma sub_502 : checkTree
    ⟨-1000000, -750000, 250000, 500000, 862500, 948750, -750000, -500000⟩
    (.split 0 (-875000)
      (.split 1 (375000)
        (.split 3 (-625000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
        (.prune 1))
      (.split 1 (375000)
        (.split 3 (-625000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
        (.split 3 (-625000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))))
    = true := by
  decide +kernel

lemma sub_724 : checkTree
    ⟨-750000, -500000, 0, 250000, 776250, 862500, 250000, 500000⟩
    (.split 0 (-625000)
      (.split 1 (125000)
        (.split 3 (375000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
        (.split 3 (375000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)])))
      (.split 1 (125000)
        (.split 3 (375000)
          (.split 2 (819375)
            (.split 0 (-562500) (.leaf false [(9, 0, 2)]) (.prune 3))
            (.split 0 (-562500) (.leaf false [(9, 0, 2)]) (.prune 3)))
          (.split 2 (819375)
            (.split 0 (-562500) (.leaf false [(9, 0, 2)]) (.prune 3))
            (.split 0 (-562500) (.leaf false [(9, 0, 2)]) (.prune 3))))
        (.split 3 (375000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))))
    = true := by
  decide +kernel

end Depth1.Cover.S53
end
