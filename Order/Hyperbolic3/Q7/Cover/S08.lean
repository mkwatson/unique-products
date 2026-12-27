/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S08`

Verified subtrees (`12` subtrees, kernel weight `431`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S08

open Depth1.CoverCheck

lemma sub_71 : checkTree
    ⟨-875000, -750000, -375000, -250000, 948750, 1035000, -250000, 0⟩
    (.split 3 (-125000)
      (.split 2 (991875)
        (.split 0 (-812500)
          (.leaf false [(8, 2, 1)])
          (.split 1 (-312500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 1)])))
        (.split 0 (-812500)
          (.split 1 (-312500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
          (.split 1 (-312500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))))
      (.split 2 (991875)
        (.split 0 (-812500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 0, 2)]))
        (.split 0 (-812500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_103 : checkTree
    ⟨-500000, 0, -1000000, -500000, 690000, 862500, -500000, 0⟩
    (.split 0 (-250000)
      (.split 1 (-750000)
        (.prune 1)
        (.split 3 (-250000)
          (.split 2 (776250)
            (.split 0 (-375000) (.prune 1) (.split 1 (-625000) (.prune 1) (.prune 3)))
            (.split 0 (-375000)
              (.split 1 (-625000)
                (.split 3 (-375000) (.leaf false []) (.leaf true []))
                (.split 3 (-375000) (.leaf true []) (.leaf false [(8, 0, 2)])))
              (.split 1 (-625000) (.leaf true []) (.prune 3))))
          (.split 2 (776250)
            (.split 0 (-375000) (.prune 1) (.split 1 (-625000) (.prune 1) (.prune 3)))
            (.split 0 (-375000)
              (.split 1 (-625000)
                (.split 3 (-125000) (.leaf true []) (.leaf true []))
                (.split 3 (-125000) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)])))
              (.split 1 (-625000) (.leaf false [(8, 2, 0)]) (.prune 3))))))
      (.split 1 (-750000)
        (.split 3 (-250000)
          (.split 2 (776250) (.prune 1) (.split 0 (-125000) (.prune 1) (.prune 3)))
          (.split 2 (776250) (.prune 1) (.split 0 (-125000) (.prune 1) (.prune 3))))
        (.prune 3)))
    = true := by
  decide +kernel

lemma sub_171 : checkTree
    ⟨-875000, -750000, -250000, 0, 1207500, 1293750, -1000000, -750000⟩
    (.split 1 (-125000)
      (.split 3 (-875000) (.leaf false [(14, 0, 2), (24, 1, 2)]) (.leaf false [(14, 0, 2)]))
      (.split 3 (-875000) (.leaf false []) (.leaf false [])))
    = true := by
  decide +kernel

lemma sub_271 : checkTree
    ⟨-750000, -500000, -500000, -250000, 1207500, 1380000, -500000, -250000⟩
    (.split 2 (1293750)
      (.split 0 (-625000)
        (.split 1 (-375000)
          (.split 3 (-375000) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 2, 1), (8, 0, 2)]))
          (.split 3 (-375000) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 2, 1), (8, 0, 2)])))
        (.split 1 (-375000)
          (.split 3 (-375000) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 2, 1)]))
          (.prune 2)))
      (.split 0 (-625000)
        (.split 1 (-375000)
          (.split 3 (-375000)
            (.leaf false [(4, 2, 1)])
            (.split 2 (1336875) (.leaf false [(4, 2, 1)]) (.prune 2)))
          (.prune 2))
        (.prune 2)))
    = true := by
  decide +kernel

lemma sub_277 : checkTree
    ⟨-500000, -250000, -750000, -500000, 1035000, 1207500, -750000, -500000⟩
    (.split 2 (1121250)
      (.split 0 (-375000)
        (.split 1 (-625000) (.leaf false []) (.leaf true [(6, 1, 0)]))
        (.leaf false [(4, 0, 2), (5, 2, 0)]))
      (.split 0 (-375000)
        (.split 1 (-625000) (.leaf true []) (.leaf false [(4, 0, 2), (5, 2, 0)]))
        (.leaf false [(4, 0, 2), (5, 2, 0), (14, 2, 1)])))
    = true := by
  decide +kernel

lemma sub_357 : checkTree
    ⟨-625000, -500000, -125000, 0, 776250, 862500, 500000, 750000⟩
    (.split 3 (625000)
      (.split 2 (819375)
        (.split 0 (-562500)
          (.split 1 (-62500) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
          (.split 1 (-62500) (.prune 3) (.prune 3)))
        (.split 0 (-562500)
          (.leaf false [(9, 0, 2)])
          (.split 1 (-62500) (.prune 3) (.prune 3))))
      (.split 2 (819375)
        (.split 0 (-562500)
          (.leaf false [(9, 1, 2)])
          (.split 1 (-62500) (.prune 3) (.prune 3)))
        (.split 0 (-562500)
          (.leaf false [(9, 1, 2)])
          (.split 1 (-62500) (.prune 3) (.prune 3)))))
    = true := by
  decide +kernel

lemma sub_416 : checkTree
    ⟨-1000000, -875000, -250000, -125000, 1121250, 1207500, 0, 250000⟩
    (.split 3 (125000)
      (.leaf false [(4, 2, 1), (8, 0, 2), (16, 2, 1)])
      (.split 2 (1164375)
        (.leaf false [(9, 0, 2), (16, 2, 1), (29, 2, 0)])
        (.leaf false [(16, 2, 1), (29, 2, 0)])))
    = true := by
  decide +kernel

lemma sub_447 : checkTree
    ⟨-1000000, -875000, -125000, 0, 1293750, 1380000, 125000, 250000⟩
    (.split 2 (1336875)
      (.split 0 (-937500)
        (.split 1 (-62500)
          (.leaf false [(16, 0, 2), (152, 2, 0)])
          (.leaf false [(16, 0, 2), (152, 2, 0)]))
        (.leaf false [(16, 0, 2)]))
      (.leaf false [(16, 0, 2), (152, 2, 0)]))
    = true := by
  decide +kernel

lemma sub_536 : checkTree
    ⟨-750000, -625000, 0, 250000, 862500, 948750, -500000, -250000⟩
    (.split 1 (125000)
      (.split 3 (-375000)
        (.split 2 (905625) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
        (.split 2 (905625) (.leaf false [(8, 2, 1)]) (.leaf false [(4, 2, 1), (8, 0, 2)])))
      (.split 3 (-375000)
        (.leaf false [(4, 2, 1), (8, 2, 1)])
        (.leaf false [(4, 2, 1), (8, 2, 1)])))
    = true := by
  decide +kernel

lemma sub_722 : checkTree
    ⟨-750000, -500000, 0, 250000, 776250, 862500, 0, 250000⟩
    (.split 0 (-625000)
      (.split 1 (125000)
        (.split 3 (125000) (.leaf false [(8, 0, 2), (9, 0, 2)]) (.leaf false [(9, 0, 2)]))
        (.split 3 (125000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)])))
      (.split 1 (125000)
        (.split 3 (125000)
          (.split 2 (819375)
            (.split 0 (-562500) (.leaf false [(9, 0, 2)]) (.prune 3))
            (.split 0 (-562500) (.leaf false []) (.prune 3)))
          (.split 2 (819375)
            (.split 0 (-562500) (.leaf false [(9, 0, 2)]) (.prune 3))
            (.split 0 (-562500) (.leaf false []) (.prune 3))))
        (.split 3 (125000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_769 : checkTree
    ⟨-875000, -750000, 0, 250000, 1121250, 1207500, 0, 250000⟩
    (.split 1 (125000)
      (.split 3 (125000)
        (.leaf false [(4, 1, 2), (16, 2, 1)])
        (.split 2 (1164375) (.leaf false [(16, 2, 1)]) (.leaf false [(16, 2, 1)])))
      (.split 3 (125000)
        (.leaf false [])
        (.split 2 (1164375) (.leaf false [(16, 0, 2)]) (.leaf false [(16, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_805 : checkTree
    ⟨-750000, -500000, 500000, 750000, 1035000, 1207500, 0, 500000⟩
    (.split 3 (250000)
      (.split 2 (1121250)
        (.split 0 (-625000)
          (.split 1 (625000)
            (.split 3 (125000) (.leaf false []) (.leaf false []))
            (.split 3 (125000) (.leaf false []) (.leaf false [])))
          (.split 1 (625000) (.leaf false [(16, 0, 2)]) (.leaf false [(16, 0, 2)])))
        (.split 0 (-625000)
          (.split 1 (625000)
            (.split 3 (125000) (.leaf false []) (.leaf false []))
            (.split 3 (125000) (.leaf false []) (.leaf false [])))
          (.split 1 (625000) (.leaf false [(16, 0, 2)]) (.leaf false []))))
      (.split 2 (1121250)
        (.split 0 (-625000) (.leaf false [(9, 0, 2)]) (.leaf false [(17, 2, 0)]))
        (.split 0 (-625000)
          (.split 1 (625000) (.leaf false []) (.leaf false []))
          (.split 1 (625000) (.leaf false []) (.leaf false [])))))
    = true := by
  decide +kernel

end Depth1.Cover.S08
end
