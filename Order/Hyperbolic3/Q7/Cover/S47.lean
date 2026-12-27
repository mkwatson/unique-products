/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S47`

Verified subtrees (`12` subtrees, kernel weight `431`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S47

open Depth1.CoverCheck

lemma sub_75 : checkTree
    ⟨-1000000, -875000, -250000, 0, 948750, 1035000, -500000, -250000⟩
    (.split 1 (-125000)
      (.split 3 (-375000)
        (.leaf true [(6, 1, 2)])
        (.split 2 (991875) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))
      (.split 3 (-375000)
        (.split 2 (991875) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
        (.split 2 (991875) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))))
    = true := by
  decide +kernel

lemma sub_170 : checkTree
    ⟨-1000000, -875000, -250000, 0, 1207500, 1293750, -1000000, -750000⟩
    (.split 1 (-125000)
      (.split 3 (-875000)
        (.leaf false [(14, 0, 2), (153, 0, 2)])
        (.leaf false [(8, 0, 2), (14, 0, 2), (153, 0, 2)]))
      (.split 3 (-875000)
        (.leaf false [(14, 0, 2), (153, 0, 2)])
        (.leaf false [(8, 0, 2), (14, 0, 2), (153, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_210 : checkTree
    ⟨-1000000, -875000, -125000, 0, 1164375, 1207500, -375000, -250000⟩
    (.split 0 (-937500)
      (.split 1 (-62500)
        (.split 3 (-312500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.split 3 (-312500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
      (.split 1 (-62500)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_274 : checkTree
    ⟨-750000, -500000, -250000, 0, 1207500, 1380000, -500000, 0⟩
    (.split 3 (-250000)
      (.split 2 (1293750)
        (.split 0 (-625000)
          (.split 1 (-125000)
            (.split 3 (-375000)
              (.leaf false [(4, 2, 1)])
              (.split 2 (1250625) (.leaf false [(4, 2, 1), (8, 0, 2)]) (.prune 2)))
            (.split 3 (-375000)
              (.split 2 (1250625) (.leaf false [(4, 2, 1)]) (.prune 2))
              (.split 2 (1250625) (.leaf false [(4, 2, 1)]) (.prune 2))))
          (.prune 2))
        (.prune 2))
      (.split 2 (1293750)
        (.split 0 (-625000)
          (.split 1 (-125000)
            (.split 3 (-125000)
              (.split 2 (1250625) (.leaf false [(4, 2, 1)]) (.prune 2))
              (.leaf false [(4, 2, 1)]))
            (.split 3 (-125000)
              (.split 2 (1250625) (.leaf false [(4, 2, 1)]) (.prune 2))
              (.split 2 (1250625) (.leaf false [(4, 2, 1)]) (.prune 2))))
          (.prune 2))
        (.prune 2)))
    = true := by
  decide +kernel

lemma sub_308 : checkTree
    ⟨-625000, -500000, -500000, -250000, 776250, 862500, 0, 250000⟩
    (.split 1 (-375000)
      (.split 3 (125000)
        (.split 2 (819375)
          (.split 0 (-562500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)]))
          (.leaf false [(8, 2, 0)]))
        (.leaf false [(8, 2, 1), (9, 0, 2)]))
      (.split 3 (125000)
        (.split 2 (819375) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 0, 2), (16, 0, 2)]))
        (.leaf false [(8, 0, 2), (9, 0, 2), (16, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_310 : checkTree
    ⟨-750000, -625000, -500000, -250000, 776250, 862500, 250000, 500000⟩
    (.split 1 (-375000)
      (.split 3 (375000)
        (.split 2 (819375) (.prune 1) (.leaf false [(9, 0, 2)]))
        (.split 2 (819375)
          (.prune 1)
          (.split 0 (-687500) (.prune 1) (.leaf false [(9, 0, 2)]))))
      (.split 3 (375000)
        (.split 2 (819375)
          (.split 0 (-687500) (.prune 1) (.leaf false [(9, 0, 2)]))
          (.leaf false [(9, 0, 2)]))
        (.split 2 (819375)
          (.split 0 (-687500) (.prune 1) (.leaf false [(9, 0, 2)]))
          (.leaf false [(9, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_372 : checkTree
    ⟨-500000, 0, -1000000, -500000, 690000, 862500, 0, 500000⟩
    (.split 0 (-250000)
      (.split 1 (-750000)
        (.prune 1)
        (.split 3 (250000)
          (.split 2 (776250)
            (.split 0 (-375000) (.prune 1) (.split 1 (-625000) (.prune 1) (.prune 3)))
            (.split 0 (-375000)
              (.split 1 (-625000)
                (.split 3 (125000) (.leaf false [(8, 2, 0)]) (.leaf true [(6, 1, 2)]))
                (.split 3 (125000) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)])))
              (.split 1 (-625000)
                (.split 3 (125000) (.leaf false [(8, 2, 0)]) (.leaf false []))
                (.prune 3))))
          (.split 2 (776250)
            (.split 0 (-375000) (.prune 1) (.split 1 (-625000) (.prune 1) (.prune 3)))
            (.split 0 (-375000)
              (.split 1 (-625000)
                (.split 3 (375000) (.leaf true []) (.leaf false [(9, 1, 2)]))
                (.split 3 (375000)
                  (.leaf false [(9, 0, 2)])
                  (.split 2 (819375) (.leaf false [(9, 1, 2)]) (.leaf false [(9, 0, 2)]))))
              (.split 1 (-625000)
                (.split 3 (375000) (.leaf false []) (.leaf false [(9, 1, 2)]))
                (.prune 3))))))
      (.split 1 (-750000)
        (.split 3 (250000)
          (.split 2 (776250) (.prune 1) (.split 0 (-125000) (.prune 1) (.prune 3)))
          (.split 2 (776250) (.prune 1) (.split 0 (-125000) (.prune 1) (.prune 3))))
        (.prune 3)))
    = true := by
  decide +kernel

lemma sub_407 : checkTree
    ⟨-875000, -750000, -500000, -250000, 1035000, 1121250, 0, 250000⟩
    (.split 1 (-375000)
      (.split 3 (125000)
        (.leaf false [(8, 0, 2), (16, 0, 2)])
        (.leaf true [(3, 1, 2), (7, 1, 2)]))
      (.split 3 (125000)
        (.leaf false [(8, 0, 2), (16, 0, 2)])
        (.leaf false [(9, 0, 2), (16, 2, 1)])))
    = true := by
  decide +kernel

lemma sub_433 : checkTree
    ⟨-1000000, -875000, -500000, -375000, 1293750, 1380000, 0, 250000⟩
    (.split 3 (125000)
      (.split 2 (1336875) (.leaf true [(3, 1, 2)]) (.leaf true [(3, 1, 2)]))
      (.split 2 (1336875) (.leaf true [(3, 1, 2)]) (.leaf true [(3, 1, 2)])))
    = true := by
  decide +kernel

lemma sub_458 : checkTree
    ⟨-1000000, -750000, -500000, -250000, 1035000, 1207500, 750000, 1000000⟩
    (.split 2 (1121250)
      (.split 0 (-875000)
        (.split 1 (-375000) (.leaf false [(9, 0, 1)]) (.leaf false [(9, 0, 1)]))
        (.split 1 (-375000) (.leaf false [(9, 0, 1)]) (.leaf false [(9, 1, 2)])))
      (.split 0 (-875000)
        (.split 1 (-375000)
          (.split 3 (875000) (.leaf true []) (.leaf true []))
          (.split 3 (875000) (.leaf true []) (.leaf true [])))
        (.split 1 (-375000)
          (.split 3 (875000) (.leaf true []) (.leaf false []))
          (.split 3 (875000) (.leaf false [(9, 1, 2)]) (.leaf false [])))))
    = true := by
  decide +kernel

lemma sub_483 : checkTree
    ⟨-250000, 0, -1000000, -500000, 1035000, 1207500, 0, 500000⟩
    (.split 1 (-750000)
      (.split 3 (250000)
        (.split 2 (1121250)
          (.split 0 (-125000) (.leaf false [(4, 2, 1), (8, 2, 0)]) (.prune 3))
          (.split 0 (-125000) (.leaf false [(4, 2, 1), (8, 2, 0)]) (.prune 3)))
        (.split 2 (1121250) (.split 0 (-125000) (.leaf true []) (.prune 3)) (.leaf false [])))
      (.prune 3))
    = true := by
  decide +kernel

lemma sub_781 : checkTree
    ⟨-1000000, -875000, 0, 125000, 1293750, 1380000, 125000, 250000⟩
    (.split 2 (1336875)
      (.split 0 (-937500)
        (.split 1 (62500) (.leaf false [(16, 0, 2), (152, 2, 0)]) (.leaf false [(16, 0, 2)]))
        (.leaf false [(16, 0, 2)]))
      (.leaf false [(16, 0, 2), (152, 2, 0)]))
    = true := by
  decide +kernel

end Depth1.Cover.S47
end
