/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S00`

Verified subtrees (`12` subtrees, kernel weight `432`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S00

open Depth1.CoverCheck

lemma sub_145 : checkTree
    ⟨-625000, -500000, -750000, -500000, 1207500, 1293750, -250000, 0⟩
    (.split 1 (-625000)
      (.split 3 (-125000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 3 (-125000) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_151 : checkTree
    ⟨-1000000, -750000, -250000, 0, 1035000, 1121250, -1000000, -750000⟩
    (.split 0 (-875000)
      (.split 1 (-125000)
        (.split 3 (-875000) (.leaf true []) (.leaf false [(8, 0, 2), (153, 2, 0)]))
        (.split 3 (-875000)
          (.leaf false [(153, 2, 0)])
          (.leaf false [(8, 0, 2), (153, 2, 1)])))
      (.split 1 (-125000)
        (.split 3 (-875000) (.leaf false []) (.leaf false [(8, 0, 2)]))
        (.leaf false [(8, 0, 2), (14, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_172 : checkTree
    ⟨-1000000, -750000, -250000, 0, 1293750, 1380000, -1000000, -750000⟩
    (.split 0 (-875000)
      (.split 1 (-125000)
        (.split 3 (-875000)
          (.split 2 (1336875)
            (.leaf false [(14, 0, 2)])
            (.leaf false [(14, 0, 2), (24, 1, 2)]))
          (.split 2 (1336875) (.leaf false [(14, 0, 2)]) (.leaf false [(24, 1, 2)])))
        (.split 3 (-875000) (.leaf false [(24, 1, 2)]) (.leaf false [(8, 0, 2)])))
      (.split 1 (-125000)
        (.split 3 (-875000) (.leaf false []) (.leaf false []))
        (.leaf false [(5, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_209 : checkTree
    ⟨-1000000, -875000, -125000, 0, 1121250, 1164375, -375000, -250000⟩
    (.split 0 (-937500)
      (.split 1 (-62500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
      (.split 1 (-62500)
        (.split 3 (-312500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.split 3 (-312500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_259 : checkTree
    ⟨-1000000, -875000, -125000, 0, 1293750, 1380000, -375000, -250000⟩
    (.split 2 (1336875)
      (.leaf false [(4, 2, 1), (8, 0, 2)])
      (.split 0 (-937500)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_318 : checkTree
    ⟨-625000, -500000, -250000, 0, 690000, 776250, 250000, 500000⟩
    (.split 1 (-125000)
      (.split 3 (375000)
        (.split 2 (733125)
          (.split 0 (-562500)
            (.prune 1)
            (.split 1 (-187500) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)])))
          (.leaf false [(9, 0, 2)]))
        (.split 2 (733125)
          (.split 0 (-562500)
            (.prune 1)
            (.split 1 (-187500) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)])))
          (.split 0 (-562500)
            (.leaf false [(9, 0, 2)])
            (.split 1 (-187500) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)])))))
      (.split 3 (375000)
        (.split 2 (733125)
          (.split 0 (-562500)
            (.leaf false [(9, 0, 2)])
            (.split 1 (-62500) (.prune 3) (.prune 3)))
          (.split 0 (-562500)
            (.leaf false [(9, 0, 2)])
            (.split 1 (-62500) (.prune 3) (.prune 3))))
        (.split 2 (733125)
          (.split 0 (-562500)
            (.split 1 (-62500) (.prune 1) (.prune 1))
            (.split 1 (-62500) (.prune 3) (.prune 3)))
          (.split 0 (-562500)
            (.leaf false [(9, 0, 2)])
            (.split 1 (-62500) (.prune 3) (.prune 3))))))
    = true := by
  decide +kernel

lemma sub_477 : checkTree
    ⟨-750000, -500000, -500000, -250000, 1207500, 1380000, 500000, 750000⟩
    (.split 2 (1293750)
      (.split 0 (-625000)
        (.split 1 (-375000)
          (.split 3 (625000) (.leaf false [(2, 2, 0)]) (.leaf false [(2, 2, 0)]))
          (.split 3 (625000) (.leaf false [(2, 2, 0)]) (.leaf false [(2, 2, 0)])))
        (.split 1 (-375000)
          (.split 3 (625000) (.leaf false []) (.leaf false [(2, 2, 0)]))
          (.prune 2)))
      (.split 0 (-625000)
        (.split 1 (-375000)
          (.split 3 (625000) (.leaf false [(2, 2, 0)]) (.leaf false [(2, 2, 0)]))
          (.prune 2))
        (.prune 2)))
    = true := by
  decide +kernel

lemma sub_512 : checkTree
    ⟨-1000000, -750000, 0, 500000, 690000, 862500, -500000, 0⟩
    (.split 1 (250000)
      (.split 3 (-250000)
        (.split 2 (776250)
          (.prune 1)
          (.split 0 (-875000)
            (.prune 1)
            (.split 1 (125000)
              (.split 3 (-375000)
                (.split 2 (819375) (.prune 1) (.leaf false [(8, 2, 1)]))
                (.split 2 (819375) (.prune 1) (.leaf false [(8, 2, 1)])))
              (.prune 1))))
        (.split 2 (776250)
          (.prune 1)
          (.split 0 (-875000)
            (.prune 1)
            (.split 1 (125000)
              (.split 3 (-125000)
                (.leaf false [(8, 2, 1)])
                (.leaf false [(8, 2, 1), (9, 0, 2)]))
              (.prune 1)))))
      (.prune 1))
    = true := by
  decide +kernel

lemma sub_541 : checkTree
    ⟨-625000, -500000, 0, 250000, 862500, 948750, -250000, 0⟩
    (.split 1 (125000)
      (.split 3 (-125000)
        (.split 2 (905625)
          (.split 0 (-562500) (.leaf false [(4, 0, 2), (8, 0, 2)]) (.prune 3))
          (.split 0 (-562500) (.leaf false [(4, 0, 2), (8, 0, 2)]) (.prune 3)))
        (.split 2 (905625)
          (.split 0 (-562500) (.leaf false [(4, 1, 2)]) (.prune 3))
          (.split 0 (-562500) (.leaf false [(4, 1, 2)]) (.prune 3))))
      (.split 3 (-125000) (.leaf false [(4, 2, 1), (8, 0, 2)]) (.leaf false [(4, 1, 2)])))
    = true := by
  decide +kernel

lemma sub_547 : checkTree
    ⟨-625000, -500000, 250000, 500000, 948750, 1035000, -500000, -250000⟩
    (.split 1 (375000)
      (.split 3 (-375000)
        (.leaf false [(4, 0, 2), (8, 0, 2)])
        (.leaf false [(4, 0, 2), (8, 0, 2)]))
      (.split 3 (-375000)
        (.leaf false [(4, 0, 2), (8, 0, 2)])
        (.leaf false [(4, 0, 2), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_567 : checkTree
    ⟨-1000000, -750000, 0, 250000, 1121250, 1207500, -1000000, -750000⟩
    (.split 0 (-875000)
      (.split 1 (125000)
        (.split 3 (-875000)
          (.leaf false [(8, 0, 2), (14, 0, 2), (153, 0, 2)])
          (.leaf false [(8, 0, 2), (153, 0, 2)]))
        (.leaf false [(8, 2, 0), (14, 0, 2)]))
      (.split 1 (125000)
        (.leaf false [(8, 2, 0), (14, 0, 2), (24, 1, 2)])
        (.leaf false [(8, 2, 0)])))
    = true := by
  decide +kernel

lemma sub_744 : checkTree
    ⟨-750000, -500000, 0, 250000, 690000, 862500, 750000, 1000000⟩
    (.split 2 (776250)
      (.split 0 (-625000)
        (.split 1 (125000) (.leaf false [(9, 1, 2)]) (.prune 1))
        (.split 1 (125000)
          (.split 3 (875000)
            (.split 2 (733125)
              (.split 0 (-562500) (.leaf false []) (.prune 3))
              (.split 0 (-562500) (.leaf false []) (.prune 3)))
            (.split 2 (733125)
              (.split 0 (-562500) (.leaf false []) (.prune 3))
              (.split 0 (-562500) (.leaf false []) (.prune 3))))
          (.leaf false [])))
      (.split 0 (-625000)
        (.split 1 (125000) (.leaf false []) (.leaf false []))
        (.split 1 (125000)
          (.split 3 (875000)
            (.split 2 (819375)
              (.split 0 (-562500) (.leaf false []) (.prune 3))
              (.split 0 (-562500) (.leaf false []) (.prune 3)))
            (.split 2 (819375)
              (.split 0 (-562500) (.leaf false []) (.prune 3))
              (.split 0 (-562500) (.leaf false []) (.prune 3))))
          (.leaf false []))))
    = true := by
  decide +kernel

end Depth1.Cover.S00
end
