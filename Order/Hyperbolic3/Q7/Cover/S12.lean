/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S12`

Verified subtrees (`12` subtrees, kernel weight `430`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S12

open Depth1.CoverCheck

lemma sub_78 : checkTree
    ⟨-1000000, -875000, -250000, 0, 862500, 948750, -250000, 0⟩
    (.split 1 (-125000)
      (.split 3 (-125000)
        (.split 2 (905625) (.prune 1) (.leaf false [(8, 2, 1)]))
        (.leaf false [(8, 2, 1), (9, 0, 2)]))
      (.split 3 (-125000)
        (.split 2 (905625) (.prune 1) (.leaf false [(8, 2, 1)]))
        (.leaf false [(8, 2, 1), (9, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_112 : checkTree
    ⟨-1000000, -750000, -1000000, -500000, 1035000, 1207500, -1000000, -500000⟩
    (.split 1 (-750000)
      (.prune 0)
      (.split 3 (-750000)
        (.split 2 (1121250)
          (.split 0 (-875000)
            (.split 1 (-625000) (.prune 0) (.prune 0))
            (.split 1 (-625000) (.leaf true []) (.leaf false [(7, 1, 2), (153, 2, 0)])))
          (.split 0 (-875000)
            (.split 1 (-625000) (.prune 0) (.prune 0))
            (.split 1 (-625000)
              (.leaf true [])
              (.split 3 (-875000) (.leaf false []) (.leaf true [])))))
        (.split 2 (1121250)
          (.split 0 (-875000)
            (.split 1 (-625000) (.prune 0) (.prune 0))
            (.split 1 (-625000)
              (.leaf true [(6, 0, 2)])
              (.split 3 (-625000) (.leaf true []) (.leaf true [(6, 1, 0)]))))
          (.split 0 (-875000)
            (.split 1 (-625000) (.prune 0) (.prune 0))
            (.split 1 (-625000)
              (.split 3 (-625000) (.leaf true []) (.leaf false [(153, 0, 1)]))
              (.split 3 (-625000)
                (.leaf true [])
                (.split 2 (1164375) (.leaf true [(6, 0, 2)]) (.leaf false [(153, 0, 1)]))))))))
    = true := by
  decide +kernel

lemma sub_205 : checkTree
    ⟨-1000000, -875000, -250000, -125000, 1121250, 1207500, -500000, -375000⟩
    (.split 2 (1164375)
      (.split 0 (-937500)
        (.split 1 (-187500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
        (.split 1 (-187500)
          (.leaf false [(8, 0, 2)])
          (.split 3 (-437500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))))
      (.split 0 (-937500)
        (.split 1 (-187500)
          (.split 3 (-437500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
          (.split 3 (-437500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
        (.split 1 (-187500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_309 : checkTree
    ⟨-750000, -500000, -500000, -250000, 690000, 776250, 250000, 500000⟩
    (.split 0 (-625000)
      (.prune 1)
      (.split 1 (-375000)
        (.prune 1)
        (.split 3 (375000)
          (.split 2 (733125)
            (.prune 1)
            (.split 0 (-562500)
              (.split 1 (-312500) (.prune 1) (.prune 1))
              (.leaf false [(9, 0, 2)])))
          (.split 2 (733125)
            (.prune 1)
            (.split 0 (-562500)
              (.split 1 (-312500) (.prune 1) (.prune 1))
              (.split 1 (-312500) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)])))))))
    = true := by
  decide +kernel

lemma sub_363 : checkTree
    ⟨-875000, -750000, -250000, 0, 862500, 948750, 500000, 750000⟩
    (.split 1 (-125000)
      (.split 3 (625000)
        (.leaf false [(9, 0, 2)])
        (.split 2 (905625)
          (.split 0 (-812500) (.leaf false [(9, 0, 1)]) (.leaf false [(9, 1, 2)]))
          (.leaf false [(9, 1, 2)])))
      (.split 3 (625000)
        (.split 2 (905625) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
        (.split 2 (905625) (.leaf false [(9, 1, 2)]) (.leaf false [(9, 1, 2)]))))
    = true := by
  decide +kernel

lemma sub_380 : checkTree
    ⟨-500000, -250000, -500000, -250000, 690000, 862500, 250000, 500000⟩
    (.split 2 (776250)
      (.split 0 (-375000)
        (.split 1 (-375000)
          (.split 3 (375000)
            (.split 2 (733125)
              (.split 0 (-437500) (.prune 1) (.prune 3))
              (.leaf false [(9, 0, 2)]))
            (.split 2 (733125)
              (.split 0 (-437500) (.prune 1) (.prune 3))
              (.split 0 (-437500)
                (.split 1 (-437500) (.prune 1) (.leaf false [(9, 0, 2)]))
                (.prune 3))))
          (.split 3 (375000)
            (.split 2 (733125)
              (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
              (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))
            (.split 2 (733125)
              (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
              (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))))
        (.prune 3))
      (.split 0 (-375000)
        (.split 1 (-375000)
          (.split 3 (375000)
            (.leaf false [(9, 0, 2), (16, 0, 2)])
            (.split 2 (819375) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)])))
          (.split 3 (375000)
            (.split 2 (819375)
              (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
              (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))
            (.split 2 (819375)
              (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
              (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))))
        (.prune 3)))
    = true := by
  decide +kernel

lemma sub_469 : checkTree
    ⟨-1000000, -750000, -500000, -250000, 1207500, 1293750, 500000, 750000⟩
    (.split 0 (-875000)
      (.split 1 (-375000)
        (.split 3 (625000) (.leaf true []) (.leaf true []))
        (.split 3 (625000) (.leaf false [(9, 0, 2), (16, 2, 1)]) (.leaf false [(9, 0, 2)])))
      (.split 1 (-375000)
        (.split 3 (625000)
          (.leaf false [(2, 2, 0), (9, 0, 2), (16, 0, 2)])
          (.leaf false [(2, 2, 0), (9, 0, 2)]))
        (.split 3 (625000) (.leaf false [(2, 2, 0)]) (.leaf false [(2, 2, 0)]))))
    = true := by
  decide +kernel

lemma sub_476 : checkTree
    ⟨-1000000, -750000, -250000, 0, 1293750, 1380000, 750000, 1000000⟩
    (.split 0 (-875000)
      (.split 1 (-125000)
        (.split 3 (875000)
          (.split 2 (1336875) (.leaf false [(17, 0, 2)]) (.leaf false [(17, 0, 2)]))
          (.split 2 (1336875)
            (.leaf false [(17, 0, 2)])
            (.leaf false [(17, 0, 2), (22, 1, 2)])))
        (.split 3 (875000) (.leaf false [(17, 0, 2)]) (.leaf false [(17, 0, 2), (22, 1, 2)])))
      (.split 1 (-125000)
        (.split 3 (875000) (.leaf false [(2, 2, 1)]) (.leaf false []))
        (.split 3 (875000) (.leaf false []) (.leaf false []))))
    = true := by
  decide +kernel

lemma sub_535 : checkTree
    ⟨-875000, -750000, 250000, 500000, 948750, 1035000, -250000, 0⟩
    (.split 1 (375000)
      (.split 3 (-125000)
        (.leaf false [(4, 0, 2), (8, 0, 2)])
        (.leaf false [(4, 1, 2), (9, 0, 2)]))
      (.split 3 (-125000) (.leaf false [(4, 0, 2), (8, 0, 2)]) (.leaf false [(9, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_617 : checkTree
    ⟨-875000, -750000, 125000, 250000, 1121250, 1207500, -500000, -250000⟩
    (.split 3 (-375000)
      (.split 2 (1164375)
        (.split 0 (-812500)
          (.leaf false [(4, 2, 1), (8, 2, 1)])
          (.leaf false [(4, 0, 2), (8, 0, 2)]))
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.leaf false [(4, 0, 2), (8, 0, 2)]))
    = true := by
  decide +kernel

lemma sub_710 : checkTree
    ⟨-750000, -500000, 750000, 1000000, 1035000, 1207500, -250000, 0⟩
    (.split 2 (1121250)
      (.split 0 (-625000)
        (.split 1 (875000) (.leaf false [(9, 0, 2), (34, 0, 2)]) (.prune 0))
        (.split 1 (875000) (.leaf false [(9, 0, 2)]) (.prune 0)))
      (.split 0 (-625000)
        (.split 1 (875000) (.leaf false [(9, 0, 2)]) (.prune 0))
        (.leaf false [(9, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_749 : checkTree
    ⟨-1000000, -750000, 0, 250000, 862500, 1035000, 750000, 1000000⟩
    (.split 2 (948750)
      (.split 0 (-875000)
        (.split 1 (125000) (.leaf false [(9, 1, 2)]) (.leaf false [(9, 1, 2)]))
        (.split 1 (125000) (.leaf false [(9, 1, 2)]) (.leaf false [])))
      (.split 0 (-875000)
        (.split 1 (125000) (.leaf false [(9, 1, 2), (150, 2, 0)]) (.leaf false []))
        (.split 1 (125000) (.leaf false [(17, 2, 0)]) (.leaf false [(17, 2, 0)]))))
    = true := by
  decide +kernel

end Depth1.Cover.S12
end
