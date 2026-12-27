/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S43`

Verified subtrees (`12` subtrees, kernel weight `431`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S43

open Depth1.CoverCheck

lemma sub_152 : checkTree
    ⟨-1000000, -750000, -250000, 0, 1121250, 1207500, -1000000, -750000⟩
    (.split 0 (-875000)
      (.split 1 (-125000)
        (.split 3 (-875000)
          (.leaf false [(153, 0, 2)])
          (.split 2 (1164375) (.leaf true [(6, 0, 2)]) (.leaf false [(8, 0, 2), (153, 0, 2)])))
        (.split 3 (-875000)
          (.leaf false [(153, 0, 2)])
          (.leaf false [(8, 0, 2), (153, 0, 2)])))
      (.split 1 (-125000)
        (.split 3 (-875000) (.leaf false []) (.leaf false [(8, 0, 2)]))
        (.split 3 (-875000) (.leaf false [(14, 0, 2)]) (.leaf false [(8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_182 : checkTree
    ⟨-1000000, -875000, -500000, -375000, 1121250, 1207500, -500000, -250000⟩
    (.split 3 (-375000)
      (.split 2 (1164375) (.leaf true [(6, 1, 2)]) (.leaf true [(6, 1, 2)]))
      (.split 2 (1164375) (.leaf true [(6, 1, 2)]) (.leaf true [(6, 1, 2)])))
    = true := by
  decide +kernel

lemma sub_184 : checkTree
    ⟨-1000000, -875000, -375000, -250000, 1121250, 1207500, -375000, -250000⟩
    (.split 2 (1164375)
      (.split 0 (-937500)
        (.leaf true [(6, 1, 2)])
        (.split 1 (-312500)
          (.split 3 (-312500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
          (.split 3 (-312500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))))
      (.split 0 (-937500)
        (.leaf true [(6, 1, 2)])
        (.split 1 (-312500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_341 : checkTree
    ⟨-625000, -500000, -250000, 0, 862500, 948750, 0, 250000⟩
    (.split 1 (-125000)
      (.split 3 (125000)
        (.leaf false [(4, 2, 1), (8, 0, 2), (16, 0, 2)])
        (.leaf false [(4, 1, 2), (16, 0, 2)]))
      (.split 3 (125000)
        (.split 2 (905625)
          (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3)))
          (.split 0 (-562500)
            (.leaf false [(4, 1, 2)])
            (.split 1 (-62500) (.prune 3) (.prune 3))))
        (.split 2 (905625)
          (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3)))
          (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3))))))
    = true := by
  decide +kernel

lemma sub_359 : checkTree
    ⟨-1000000, -750000, -500000, -250000, 862500, 948750, 500000, 750000⟩
    (.split 0 (-875000)
      (.split 1 (-375000)
        (.prune 1)
        (.split 3 (625000)
          (.split 2 (905625) (.prune 1) (.leaf true [(7, 2, 0)]))
          (.leaf true [(7, 2, 0)])))
      (.split 1 (-375000)
        (.split 3 (625000)
          (.split 2 (905625) (.prune 1) (.leaf true [(7, 2, 0)]))
          (.leaf true [(7, 2, 0)]))
        (.split 3 (625000)
          (.split 2 (905625) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
          (.split 2 (905625) (.leaf false [(9, 2, 1)]) (.leaf false [(9, 0, 1)])))))
    = true := by
  decide +kernel

lemma sub_377 : checkTree
    ⟨-500000, 0, -1000000, -500000, 690000, 862500, 500000, 1000000⟩
    (.split 0 (-250000)
      (.split 1 (-750000)
        (.prune 1)
        (.split 3 (750000)
          (.split 2 (776250)
            (.split 0 (-375000) (.prune 1) (.split 1 (-625000) (.prune 1) (.prune 3)))
            (.split 0 (-375000)
              (.split 1 (-625000)
                (.split 3 (625000)
                  (.split 2 (819375) (.prune 1) (.leaf false [(9, 1, 2)]))
                  (.leaf true []))
                (.split 3 (625000)
                  (.split 2 (819375) (.leaf false [(9, 1, 2)]) (.leaf false [(9, 1, 2)]))
                  (.leaf false [(9, 1, 2)])))
              (.split 1 (-625000)
                (.split 3 (625000) (.leaf false [(9, 1, 2)]) (.leaf true []))
                (.prune 3))))
          (.split 2 (776250)
            (.split 0 (-375000) (.prune 1) (.split 1 (-625000) (.prune 1) (.prune 3)))
            (.split 0 (-375000)
              (.split 1 (-625000)
                (.leaf true [])
                (.split 3 (875000) (.leaf true []) (.leaf true [])))
              (.split 1 (-625000) (.leaf true []) (.prune 3))))))
      (.split 1 (-750000)
        (.split 3 (750000)
          (.split 2 (776250) (.prune 1) (.split 0 (-125000) (.prune 1) (.prune 3)))
          (.split 2 (776250) (.prune 1) (.leaf true [])))
        (.prune 3)))
    = true := by
  decide +kernel

lemma sub_470 : checkTree
    ⟨-1000000, -750000, -500000, -250000, 1293750, 1380000, 500000, 750000⟩
    (.split 0 (-875000)
      (.split 1 (-375000)
        (.split 3 (625000)
          (.split 2 (1336875) (.leaf true []) (.leaf true []))
          (.leaf true []))
        (.split 3 (625000)
          (.split 2 (1336875)
            (.leaf false [(2, 2, 0)])
            (.split 0 (-937500) (.leaf true []) (.leaf false [(2, 2, 0)])))
          (.split 2 (1336875)
            (.leaf false [])
            (.split 0 (-937500) (.leaf true []) (.leaf false [])))))
      (.split 1 (-375000)
        (.split 3 (625000) (.leaf false [(2, 2, 0)]) (.leaf false [(2, 2, 0)]))
        (.split 3 (625000) (.leaf false [(2, 2, 0)]) (.leaf false [(2, 2, 1)]))))
    = true := by
  decide +kernel

lemma sub_627 : checkTree
    ⟨-875000, -750000, 250000, 500000, 1121250, 1207500, -500000, -250000⟩
    (.split 1 (375000)
      (.split 3 (-375000)
        (.split 2 (1164375)
          (.leaf false [(4, 0, 2), (8, 2, 1)])
          (.leaf false [(4, 0, 2), (8, 0, 2)]))
        (.leaf false [(4, 0, 2), (8, 0, 2)]))
      (.split 3 (-375000)
        (.split 2 (1164375)
          (.leaf false [(4, 0, 2), (8, 2, 1)])
          (.leaf false [(4, 0, 2), (8, 0, 2)]))
        (.leaf false [(4, 0, 2), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_635 : checkTree
    ⟨-625000, -500000, 0, 250000, 1035000, 1121250, -250000, 0⟩
    (.split 1 (125000)
      (.split 3 (-125000)
        (.split 2 (1078125)
          (.split 0 (-562500) (.leaf false [(4, 2, 1)]) (.prune 3))
          (.split 0 (-562500) (.leaf false [(4, 2, 1)]) (.prune 2)))
        (.split 2 (1078125)
          (.split 0 (-562500) (.leaf false [(4, 1, 2)]) (.prune 3))
          (.split 0 (-562500) (.leaf false [(4, 1, 2)]) (.prune 2))))
      (.split 3 (-125000)
        (.split 2 (1078125) (.leaf false [(4, 1, 2)]) (.leaf false [(4, 1, 2)]))
        (.leaf false [(4, 1, 2)])))
    = true := by
  decide +kernel

lemma sub_638 : checkTree
    ⟨-625000, -500000, 250000, 500000, 1035000, 1121250, -500000, -250000⟩
    (.split 1 (375000)
      (.split 3 (-375000) (.leaf false [(4, 0, 2), (8, 0, 2)]) (.leaf false [(4, 0, 2)]))
      (.split 3 (-375000) (.leaf false [(4, 0, 2), (8, 0, 2)]) (.leaf false [(4, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_663 : checkTree
    ⟨-875000, -750000, 0, 250000, 1293750, 1380000, -250000, 0⟩
    (.split 1 (125000)
      (.split 3 (-125000)
        (.split 2 (1336875)
          (.split 0 (-812500) (.leaf false [(4, 0, 2)]) (.prune 2))
          (.prune 2))
        (.split 2 (1336875)
          (.split 0 (-812500) (.leaf false [(4, 2, 1)]) (.prune 2))
          (.prune 2)))
      (.split 3 (-125000)
        (.split 2 (1336875)
          (.split 0 (-812500) (.leaf false [(4, 0, 2)]) (.prune 2))
          (.prune 2))
        (.split 2 (1336875)
          (.split 0 (-812500) (.leaf false [(4, 1, 2)]) (.prune 2))
          (.prune 2))))
    = true := by
  decide +kernel

lemma sub_707 : checkTree
    ⟨-750000, -500000, 500000, 750000, 1121250, 1207500, -500000, -250000⟩
    (.split 0 (-625000)
      (.split 1 (625000)
        (.split 3 (-375000) (.leaf false [(4, 0, 2), (8, 0, 2)]) (.leaf false [(4, 0, 2)]))
        (.split 3 (-375000) (.leaf false [(4, 0, 2), (8, 0, 2)]) (.leaf false [(4, 0, 2)])))
      (.split 1 (625000)
        (.leaf false [(4, 0, 2), (8, 0, 2)])
        (.leaf false [(4, 0, 2), (8, 0, 2)])))
    = true := by
  decide +kernel

end Depth1.Cover.S43
end
