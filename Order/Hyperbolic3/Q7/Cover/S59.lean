/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S59`

Verified subtrees (`13` subtrees, kernel weight `433`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S59

open Depth1.CoverCheck

lemma sub_25 : checkTree
    ⟨-750000, -500000, -500000, -250000, 690000, 862500, -1000000, -500000⟩
    (.split 3 (-750000)
      (.split 2 (776250)
        (.split 0 (-625000)
          (.prune 1)
          (.split 1 (-375000) (.prune 1) (.leaf false [(7, 1, 2)])))
        (.split 0 (-625000)
          (.split 1 (-375000)
            (.split 3 (-875000) (.leaf false [(7, 1, 2)]) (.leaf false [(7, 1, 2)]))
            (.leaf false [(7, 1, 2)]))
          (.split 1 (-375000) (.leaf false [(7, 1, 2)]) (.leaf false []))))
      (.split 2 (776250)
        (.split 0 (-625000)
          (.prune 1)
          (.split 1 (-375000) (.prune 1) (.leaf false [(8, 2, 0)])))
        (.split 0 (-625000)
          (.split 1 (-375000) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)]))
          (.split 1 (-375000)
            (.leaf false [(8, 2, 0)])
            (.split 3 (-625000) (.leaf false []) (.leaf false [(8, 0, 2)]))))))
    = true := by
  decide +kernel

lemma sub_42 : checkTree
    ⟨-750000, -500000, -500000, -250000, 690000, 776250, -500000, -250000⟩
    (.split 0 (-625000)
      (.prune 1)
      (.split 1 (-375000)
        (.prune 1)
        (.split 3 (-375000)
          (.leaf false [(8, 2, 0)])
          (.split 2 (733125) (.prune 1) (.leaf false [(8, 2, 0)])))))
    = true := by
  decide +kernel

lemma sub_69 : checkTree
    ⟨-1000000, -875000, -500000, -250000, 948750, 1035000, -250000, 0⟩
    (.split 1 (-375000)
      (.split 3 (-125000)
        (.leaf true [(6, 1, 2)])
        (.split 2 (991875) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))
      (.split 3 (-125000)
        (.leaf true [(6, 1, 2)])
        (.split 2 (991875) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))))
    = true := by
  decide +kernel

lemma sub_178 : checkTree
    ⟨-750000, -500000, -500000, -250000, 1207500, 1380000, -750000, -500000⟩
    (.split 2 (1293750)
      (.split 0 (-625000)
        (.split 1 (-375000)
          (.split 3 (-625000) (.leaf false []) (.leaf false [(4, 2, 1)]))
          (.split 3 (-625000) (.leaf false [(14, 0, 2)]) (.leaf false [(4, 2, 1)])))
        (.split 1 (-375000) (.leaf false [(4, 2, 1), (5, 2, 1), (14, 2, 1)]) (.prune 2)))
      (.split 0 (-625000)
        (.split 1 (-375000)
          (.split 3 (-625000) (.leaf false [(14, 0, 2)]) (.leaf false [(4, 2, 1)]))
          (.prune 2))
        (.prune 2)))
    = true := by
  decide +kernel

lemma sub_198 : checkTree
    ⟨-875000, -750000, -375000, -250000, 1121250, 1207500, -250000, 0⟩
    (.split 3 (-125000)
      (.split 2 (1164375)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.leaf false [(4, 2, 1), (8, 0, 2)]))
    = true := by
  decide +kernel

lemma sub_405 : checkTree
    ⟨-1000000, -500000, -1000000, -500000, 1207500, 1380000, 500000, 1000000⟩
    (.split 0 (-750000)
      (.split 1 (-750000)
        (.prune 0)
        (.split 3 (750000)
          (.split 2 (1293750)
            (.split 0 (-875000)
              (.split 1 (-625000) (.prune 0) (.prune 0))
              (.split 1 (-625000) (.leaf true []) (.leaf true [])))
            (.split 0 (-875000)
              (.split 1 (-625000) (.prune 0) (.prune 0))
              (.split 1 (-625000)
                (.leaf true [])
                (.split 3 (625000) (.leaf true []) (.leaf true [])))))
          (.split 2 (1293750)
            (.split 0 (-875000)
              (.leaf true [])
              (.split 1 (-625000) (.leaf true []) (.leaf true [])))
            (.split 0 (-875000)
              (.split 1 (-625000) (.prune 0) (.prune 0))
              (.split 1 (-625000)
                (.leaf true [])
                (.split 3 (875000) (.leaf true []) (.leaf true [])))))))
      (.split 1 (-750000)
        (.split 3 (750000)
          (.split 2 (1293750)
            (.split 0 (-625000) (.leaf true []) (.leaf true [(15, 2, 0)]))
            (.split 0 (-625000) (.leaf true []) (.leaf true [])))
          (.split 2 (1293750) (.leaf true []) (.leaf true [])))
        (.split 3 (750000)
          (.split 2 (1293750)
            (.split 0 (-625000)
              (.split 1 (-625000)
                (.leaf true [])
                (.split 3 (625000) (.leaf true []) (.leaf true [])))
              (.split 1 (-625000) (.leaf true []) (.leaf true [])))
            (.split 0 (-625000)
              (.split 1 (-625000)
                (.leaf true [])
                (.split 3 (625000) (.leaf false [(2, 2, 0)]) (.leaf true [])))
              (.split 1 (-625000) (.leaf true []) (.prune 2))))
          (.split 2 (1293750)
            (.split 0 (-625000)
              (.split 1 (-625000) (.leaf true []) (.leaf true []))
              (.split 1 (-625000) (.leaf true []) (.leaf true [])))
            (.split 0 (-625000)
              (.split 1 (-625000)
                (.leaf true [])
                (.split 3 (875000) (.leaf true []) (.leaf true [])))
              (.split 1 (-625000) (.leaf true []) (.prune 2)))))))
    = true := by
  decide +kernel

lemma sub_424 : checkTree
    ⟨-750000, -500000, -500000, -250000, 1035000, 1121250, 0, 250000⟩
    (.split 0 (-625000)
      (.split 1 (-375000)
        (.split 3 (125000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2), (16, 0, 2)]))
        (.split 3 (125000) (.leaf false [(4, 2, 1), (8, 0, 2)]) (.leaf false [(16, 0, 2)])))
      (.split 1 (-375000)
        (.split 3 (125000) (.leaf true [(3, 2, 0)]) (.leaf false []))
        (.split 3 (125000) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 1, 2)]))))
    = true := by
  decide +kernel

lemma sub_440 : checkTree
    ⟨-1000000, -875000, -250000, -125000, 1207500, 1293750, 125000, 250000⟩
    (.split 2 (1250625)
      (.leaf false [(16, 2, 1), (29, 2, 0), (152, 2, 1)])
      (.split 0 (-937500)
        (.split 1 (-187500) (.leaf true [(151, 0, 2)]) (.leaf true [(151, 0, 2)]))
        (.leaf false [(16, 0, 2), (29, 0, 2), (152, 2, 0)])))
    = true := by
  decide +kernel

lemma sub_441 : checkTree
    ⟨-1000000, -875000, -125000, 0, 1207500, 1293750, 0, 125000⟩
    (.split 2 (1250625)
      (.split 0 (-937500) (.leaf false [(4, 1, 2)]) (.leaf false [(4, 1, 2), (16, 0, 2)]))
      (.split 0 (-937500)
        (.split 1 (-62500) (.leaf false []) (.leaf false []))
        (.leaf false [(4, 1, 2), (16, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_600 : checkTree
    ⟨-1000000, -875000, 250000, 375000, 1293750, 1380000, -625000, -500000⟩
    (.split 2 (1336875)
      (.split 0 (-937500)
        (.split 1 (312500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
        (.split 1 (312500)
          (.leaf false [(4, 2, 1), (8, 0, 2)])
          (.leaf false [(4, 0, 2), (8, 0, 2)])))
      (.split 0 (-937500)
        (.split 1 (312500)
          (.leaf false [(4, 2, 1), (8, 0, 2)])
          (.split 3 (-562500) (.leaf true []) (.leaf false [(8, 0, 2)])))
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_758 : checkTree
    ⟨-1000000, -500000, 500000, 1000000, 690000, 862500, 0, 500000⟩
    (.split 0 (-750000)
      (.prune 1)
      (.split 1 (750000)
        (.split 3 (250000)
          (.split 2 (776250)
            (.prune 1)
            (.split 0 (-625000)
              (.prune 1)
              (.split 1 (625000)
                (.split 3 (125000) (.leaf false [(9, 0, 2)]) (.leaf false []))
                (.prune 1))))
          (.split 2 (776250)
            (.prune 1)
            (.split 0 (-625000)
              (.prune 1)
              (.split 1 (625000)
                (.split 3 (375000) (.leaf false []) (.leaf false []))
                (.prune 1)))))
        (.prune 1)))
    = true := by
  decide +kernel

lemma sub_796 : checkTree
    ⟨-750000, -500000, 0, 250000, 1035000, 1207500, 500000, 1000000⟩
    (.split 3 (750000)
      (.split 2 (1121250)
        (.split 0 (-625000)
          (.split 1 (125000)
            (.split 3 (625000) (.leaf false []) (.leaf false []))
            (.split 3 (625000) (.leaf false []) (.leaf false [])))
          (.split 1 (125000)
            (.split 3 (625000)
              (.split 2 (1078125)
                (.split 0 (-562500) (.leaf false []) (.prune 3))
                (.split 0 (-562500) (.leaf false []) (.prune 2)))
              (.split 2 (1078125)
                (.split 0 (-562500) (.leaf false []) (.prune 3))
                (.split 0 (-562500) (.leaf false []) (.prune 2))))
            (.leaf false [(2, 2, 1)])))
        (.split 0 (-625000)
          (.split 1 (125000)
            (.split 3 (625000) (.leaf false []) (.leaf false []))
            (.split 3 (625000) (.leaf false []) (.leaf false [])))
          (.split 1 (125000) (.prune 2) (.leaf false [(2, 2, 1)]))))
      (.split 2 (1121250)
        (.split 0 (-625000)
          (.split 1 (125000) (.leaf false [(17, 0, 2)]) (.leaf false []))
          (.split 1 (125000)
            (.split 3 (875000)
              (.split 2 (1078125)
                (.split 0 (-562500) (.leaf false []) (.prune 3))
                (.split 0 (-562500) (.leaf false []) (.prune 2)))
              (.split 2 (1078125)
                (.split 0 (-562500) (.leaf false []) (.prune 3))
                (.split 0 (-562500) (.leaf false []) (.prune 2))))
            (.leaf false [])))
        (.split 0 (-625000)
          (.split 1 (125000) (.leaf false []) (.leaf false []))
          (.split 1 (125000) (.prune 2) (.leaf false [])))))
    = true := by
  decide +kernel

lemma sub_797 : checkTree
    ⟨-750000, -500000, 250000, 500000, 1035000, 1207500, 500000, 750000⟩
    (.split 2 (1121250)
      (.split 0 (-625000)
        (.split 1 (375000)
          (.leaf false [(9, 1, 2), (17, 2, 0)])
          (.leaf false [(9, 1, 2), (17, 2, 0)]))
        (.split 1 (375000) (.leaf false []) (.leaf false [])))
      (.split 0 (-625000)
        (.split 1 (375000)
          (.split 3 (625000) (.leaf false []) (.leaf false []))
          (.leaf false [(17, 0, 2)]))
        (.leaf false [(2, 2, 1)])))
    = true := by
  decide +kernel

end Depth1.Cover.S59
end
