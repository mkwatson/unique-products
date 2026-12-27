/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S62`

Verified subtrees (`12` subtrees, kernel weight `432`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S62

open Depth1.CoverCheck

lemma sub_41 : checkTree
    ⟨-1000000, -750000, -500000, 0, 690000, 862500, -500000, 0⟩
    (.split 1 (-250000)
      (.prune 1)
      (.split 3 (-250000)
        (.split 2 (776250)
          (.prune 1)
          (.split 0 (-875000)
            (.prune 1)
            (.split 1 (-125000)
              (.prune 1)
              (.split 3 (-375000)
                (.split 2 (819375) (.prune 1) (.leaf false [(8, 2, 1)]))
                (.split 2 (819375) (.prune 1) (.leaf false [(8, 2, 1)]))))))
        (.split 2 (776250)
          (.prune 1)
          (.split 0 (-875000)
            (.prune 1)
            (.split 1 (-125000)
              (.prune 1)
              (.split 3 (-125000)
                (.split 2 (819375) (.prune 1) (.leaf false [(8, 2, 1)]))
                (.leaf false [(8, 2, 1), (9, 0, 2)])))))))
    = true := by
  decide +kernel

lemma sub_52 : checkTree
    ⟨-750000, -625000, -125000, 0, 776250, 862500, -500000, -250000⟩
    (.split 3 (-375000)
      (.split 2 (819375)
        (.split 0 (-687500)
          (.leaf false [(8, 2, 1)])
          (.split 1 (-62500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)])))
        (.split 0 (-687500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 0)])))
      (.split 2 (819375)
        (.split 0 (-687500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
        (.split 0 (-687500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))))
    = true := by
  decide +kernel

lemma sub_85 : checkTree
    ⟨-750000, -625000, -500000, -250000, 948750, 1035000, -500000, -250000⟩
    (.split 1 (-375000)
      (.split 3 (-375000)
        (.leaf false [(8, 0, 2)])
        (.split 2 (991875)
          (.split 0 (-687500)
            (.split 1 (-437500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
            (.leaf false [(8, 0, 2)]))
          (.leaf false [(8, 0, 2)])))
      (.split 3 (-375000) (.leaf false [(8, 0, 2)]) (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_86 : checkTree
    ⟨-625000, -500000, -500000, -250000, 948750, 1035000, -500000, -250000⟩
    (.split 1 (-375000)
      (.split 3 (-375000) (.leaf false [(8, 0, 2)]) (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 3 (-375000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_123 : checkTree
    ⟨-750000, -500000, -1000000, -750000, 1035000, 1207500, -500000, 0⟩
    (.split 3 (-250000)
      (.split 2 (1121250)
        (.split 0 (-625000)
          (.split 1 (-875000) (.prune 0) (.leaf true [(6, 1, 2)]))
          (.split 1 (-875000) (.prune 0) (.leaf true [(6, 1, 2)])))
        (.split 0 (-625000)
          (.split 1 (-875000) (.prune 0) (.split 3 (-375000) (.leaf true []) (.leaf true [])))
          (.split 1 (-875000)
            (.prune 0)
            (.split 3 (-375000) (.leaf false []) (.leaf false [])))))
      (.split 2 (1121250)
        (.split 0 (-625000)
          (.split 1 (-875000)
            (.prune 0)
            (.split 3 (-125000) (.leaf true []) (.leaf true [(6, 1, 2)])))
          (.split 1 (-875000)
            (.prune 0)
            (.split 3 (-125000)
              (.leaf true [])
              (.split 2 (1078125) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 0, 2)])))))
        (.split 0 (-625000)
          (.split 1 (-875000)
            (.prune 0)
            (.split 3 (-125000) (.leaf false [(8, 0, 2)]) (.leaf true [(6, 1, 2)])))
          (.split 1 (-875000)
            (.prune 0)
            (.split 3 (-125000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))))))
    = true := by
  decide +kernel

lemma sub_125 : checkTree
    ⟨-750000, -500000, -750000, -500000, 1121250, 1207500, -500000, -250000⟩
    (.split 0 (-625000)
      (.split 1 (-625000)
        (.split 3 (-375000) (.leaf false []) (.leaf true [(6, 1, 2)]))
        (.split 3 (-375000)
          (.split 2 (1164375) (.leaf false [(8, 0, 2)]) (.leaf false [(4, 2, 1)]))
          (.split 2 (1164375) (.leaf true [(6, 1, 2)]) (.leaf true [(6, 1, 2)]))))
      (.split 1 (-625000)
        (.split 3 (-375000) (.leaf false []) (.leaf false [(4, 2, 1)]))
        (.split 3 (-375000) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 2, 1)]))))
    = true := by
  decide +kernel

lemma sub_187 : checkTree
    ⟨-1000000, -875000, -375000, -250000, 1035000, 1121250, -250000, -125000⟩
    (.split 2 (1078125)
      (.leaf true [(6, 1, 2)])
      (.split 0 (-937500)
        (.leaf true [(6, 1, 2)])
        (.split 1 (-312500)
          (.split 3 (-187500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
          (.split 3 (-187500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))))
    = true := by
  decide +kernel

lemma sub_239 : checkTree
    ⟨-1000000, -875000, -375000, -250000, 1293750, 1380000, -500000, -375000⟩
    (.split 2 (1336875)
      (.leaf false [(4, 2, 1), (8, 0, 2)])
      (.split 0 (-937500)
        (.leaf true [(3, 1, 2), (6, 2, 0)])
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_472 : checkTree
    ⟨-1000000, -750000, -500000, -250000, 1293750, 1380000, 750000, 1000000⟩
    (.split 0 (-875000)
      (.split 1 (-375000)
        (.split 3 (875000) (.leaf true []) (.leaf true []))
        (.split 3 (875000)
          (.split 2 (1336875)
            (.leaf false [(17, 0, 2)])
            (.split 0 (-937500) (.leaf true []) (.leaf false [(17, 0, 2)])))
          (.split 2 (1336875)
            (.leaf false [(17, 0, 2)])
            (.split 0 (-937500) (.leaf true []) (.leaf false [(17, 0, 2)])))))
      (.split 1 (-375000)
        (.split 3 (875000) (.leaf false [(2, 2, 0), (17, 0, 2)]) (.leaf false [(17, 0, 2)]))
        (.split 3 (875000) (.leaf false [(2, 2, 1), (17, 0, 2)]) (.leaf false [(17, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_545 : checkTree
    ⟨-625000, -500000, 250000, 500000, 862500, 948750, -500000, -250000⟩
    (.split 1 (375000)
      (.split 3 (-375000)
        (.leaf false [(4, 0, 2), (8, 2, 1)])
        (.leaf false [(4, 0, 2), (8, 0, 2)]))
      (.split 3 (-375000)
        (.leaf false [(4, 0, 2), (8, 2, 1)])
        (.leaf false [(4, 0, 2), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_564 : checkTree
    ⟨-750000, -500000, 750000, 1000000, 862500, 1035000, -500000, 0⟩
    (.split 3 (-250000)
      (.split 2 (948750)
        (.split 0 (-625000) (.prune 1) (.prune 1))
        (.split 0 (-625000)
          (.split 1 (875000) (.leaf false [(4, 0, 2), (8, 2, 1)]) (.prune 0))
          (.split 1 (875000) (.leaf false [(4, 0, 2), (8, 0, 2)]) (.prune 0))))
      (.split 2 (948750)
        (.split 0 (-625000) (.prune 1) (.prune 1))
        (.split 0 (-625000)
          (.split 1 (875000) (.leaf false [(9, 0, 2), (34, 0, 2)]) (.prune 0))
          (.split 1 (875000) (.leaf false [(9, 0, 2), (34, 0, 2)]) (.prune 0)))))
    = true := by
  decide +kernel

lemma sub_666 : checkTree
    ⟨-1000000, -875000, 250000, 375000, 1207500, 1293750, -375000, -250000⟩
    (.split 2 (1250625)
      (.leaf false [(4, 0, 2), (8, 0, 2)])
      (.leaf false [(4, 0, 2), (8, 0, 2)]))
    = true := by
  decide +kernel

end Depth1.Cover.S62
end
