/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S55`

Verified subtrees (`13` subtrees, kernel weight `435`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S55

open Depth1.CoverCheck

lemma sub_113 : checkTree
    ⟨-750000, -500000, -1000000, -500000, 1035000, 1207500, -1000000, -500000⟩
    (.split 1 (-750000)
      (.split 3 (-750000)
        (.split 2 (1121250) (.leaf true []) (.leaf true []))
        (.split 2 (1121250)
          (.split 0 (-625000) (.split 1 (-875000) (.prune 0) (.leaf true [])) (.leaf true []))
          (.split 0 (-625000) (.leaf true []) (.leaf true []))))
      (.split 3 (-750000)
        (.split 2 (1121250)
          (.split 0 (-625000)
            (.split 1 (-625000) (.leaf true []) (.leaf false [(7, 1, 2)]))
            (.split 1 (-625000)
              (.leaf true [])
              (.split 3 (-875000) (.leaf false []) (.leaf false []))))
          (.split 0 (-625000)
            (.split 1 (-625000)
              (.split 3 (-875000) (.leaf true []) (.leaf false []))
              (.split 3 (-875000) (.leaf false []) (.leaf false [])))
            (.split 1 (-625000) (.leaf false [(5, 2, 0)]) (.leaf false [(5, 2, 0)]))))
        (.split 2 (1121250)
          (.split 0 (-625000)
            (.split 1 (-625000) (.leaf false [(8, 0, 1)]) (.leaf false [(8, 0, 2)]))
            (.split 1 (-625000) (.leaf false []) (.leaf false [])))
          (.split 0 (-625000)
            (.split 1 (-625000)
              (.split 3 (-625000) (.leaf false []) (.leaf false []))
              (.split 3 (-625000) (.leaf false []) (.leaf false [])))
            (.split 1 (-625000)
              (.leaf false [(24, 0, 1)])
              (.split 3 (-625000) (.leaf false []) (.leaf false [])))))))
    = true := by
  decide +kernel

lemma sub_147 : checkTree
    ⟨-1000000, -750000, -500000, -250000, 1035000, 1207500, -1000000, -750000⟩
    (.split 2 (1121250)
      (.split 0 (-875000)
        (.split 1 (-375000)
          (.leaf false [(7, 1, 2), (153, 2, 0)])
          (.leaf false [(8, 2, 0), (153, 2, 0)]))
        (.split 1 (-375000) (.leaf false [(7, 1, 2), (153, 2, 0)]) (.leaf false [])))
      (.split 0 (-875000)
        (.split 1 (-375000)
          (.split 3 (-875000) (.leaf false []) (.leaf true []))
          (.split 3 (-875000) (.leaf false [(153, 0, 2)]) (.leaf true [(6, 0, 2)])))
        (.split 1 (-375000)
          (.split 3 (-875000) (.leaf false []) (.leaf true []))
          (.split 3 (-875000) (.leaf false []) (.leaf false [])))))
    = true := by
  decide +kernel

lemma sub_150 : checkTree
    ⟨-875000, -750000, -500000, -250000, 1121250, 1207500, -750000, -500000⟩
    (.split 1 (-375000)
      (.split 3 (-625000)
        (.leaf false [(153, 0, 1)])
        (.split 2 (1164375) (.leaf true [(6, 2, 0)]) (.leaf true [(6, 2, 0)])))
      (.split 3 (-625000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_284 : checkTree
    ⟨-250000, 0, -1000000, -500000, 1035000, 1207500, -500000, 0⟩
    (.split 1 (-750000)
      (.split 3 (-250000)
        (.split 2 (1121250) (.leaf true [(6, 1, 0)]) (.leaf true [(6, 1, 0)]))
        (.split 2 (1121250)
          (.split 0 (-125000) (.split 1 (-875000) (.prune 4) (.prune 3)) (.prune 3))
          (.split 0 (-125000) (.split 1 (-875000) (.prune 4) (.prune 3)) (.prune 3))))
      (.prune 3))
    = true := by
  decide +kernel

lemma sub_355 : checkTree
    ⟨-750000, -625000, -125000, 0, 776250, 862500, 500000, 750000⟩
    (.split 3 (625000)
      (.split 2 (819375)
        (.split 0 (-687500) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
        (.split 0 (-687500) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)])))
      (.split 2 (819375)
        (.split 0 (-687500) (.leaf false [(9, 1, 2)]) (.leaf false [(9, 1, 2)]))
        (.leaf false [(9, 1, 2)])))
    = true := by
  decide +kernel

lemma sub_460 : checkTree
    ⟨-1000000, -750000, -250000, 0, 1121250, 1207500, 500000, 750000⟩
    (.split 0 (-875000)
      (.split 1 (-125000)
        (.split 3 (625000)
          (.leaf false [(9, 0, 2)])
          (.split 2 (1164375) (.leaf true []) (.leaf false [(9, 0, 2)])))
        (.split 3 (625000)
          (.leaf false [(9, 0, 2)])
          (.split 2 (1164375) (.leaf false [(9, 1, 2)]) (.leaf false [(9, 1, 2)]))))
      (.split 1 (-125000)
        (.split 3 (625000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 1, 2)]))
        (.split 3 (625000) (.leaf false []) (.leaf false []))))
    = true := by
  decide +kernel

lemma sub_461 : checkTree
    ⟨-1000000, -750000, -250000, 0, 1035000, 1121250, 750000, 1000000⟩
    (.split 0 (-875000)
      (.split 1 (-125000)
        (.leaf false [(9, 1, 2), (150, 2, 0)])
        (.split 3 (875000) (.leaf false [(9, 1, 2)]) (.leaf false [(150, 2, 0)])))
      (.split 1 (-125000)
        (.split 3 (875000) (.leaf false [(9, 1, 2)]) (.leaf false []))
        (.split 3 (875000) (.leaf false []) (.leaf false []))))
    = true := by
  decide +kernel

lemma sub_471 : checkTree
    ⟨-1000000, -750000, -500000, -250000, 1207500, 1293750, 750000, 1000000⟩
    (.split 0 (-875000)
      (.split 1 (-375000)
        (.split 3 (875000) (.leaf true []) (.leaf true []))
        (.split 3 (875000) (.leaf false [(9, 1, 2)]) (.leaf false [(17, 2, 1), (150, 0, 2)])))
      (.split 1 (-375000)
        (.split 3 (875000) (.leaf false [(9, 1, 2)]) (.leaf false []))
        (.split 3 (875000) (.leaf false [(17, 0, 2)]) (.leaf false [(17, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_510 : checkTree
    ⟨-750000, -500000, 250000, 500000, 862500, 948750, -750000, -500000⟩
    (.split 0 (-625000)
      (.split 1 (375000)
        (.split 3 (-625000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
        (.split 3 (-625000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))
      (.split 1 (375000)
        (.split 3 (-625000) (.leaf false [(8, 2, 1)]) (.leaf false [(4, 0, 2), (8, 2, 1)]))
        (.leaf false [(4, 2, 1), (8, 2, 1)])))
    = true := by
  decide +kernel

lemma sub_521 : checkTree
    ⟨-750000, -500000, 250000, 500000, 690000, 776250, -250000, 0⟩
    (.split 0 (-625000)
      (.prune 1)
      (.split 1 (375000)
        (.split 3 (-125000) (.leaf false [(8, 2, 1)]) (.leaf false [(9, 0, 2)]))
        (.prune 1)))
    = true := by
  decide +kernel

lemma sub_616 : checkTree
    ⟨-875000, -750000, 0, 125000, 1121250, 1207500, -500000, -250000⟩
    (.split 3 (-375000)
      (.split 2 (1164375)
        (.split 0 (-812500)
          (.split 1 (62500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
          (.leaf false [(4, 2, 1), (8, 0, 2)]))
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.leaf false [(4, 2, 1), (8, 0, 2)]))
    = true := by
  decide +kernel

lemma sub_700 : checkTree
    ⟨-750000, -500000, 750000, 1000000, 1207500, 1380000, -750000, -500000⟩
    (.split 2 (1293750)
      (.split 0 (-625000)
        (.split 1 (875000)
          (.split 3 (-625000) (.leaf false [(8, 2, 1)]) (.leaf true [(6, 2, 0)]))
          (.prune 0))
        (.split 1 (875000)
          (.split 3 (-625000) (.leaf true [(6, 2, 0)]) (.leaf true [(6, 2, 0)]))
          (.prune 0)))
      (.split 0 (-625000)
        (.split 1 (875000)
          (.split 3 (-625000)
            (.leaf false [(4, 0, 2), (8, 0, 2)])
            (.leaf false [(4, 0, 2), (8, 0, 2)]))
          (.prune 0))
        (.split 1 (875000)
          (.split 3 (-625000) (.leaf false [(4, 0, 2), (8, 0, 2)]) (.leaf false [(4, 0, 2)]))
          (.prune 0))))
    = true := by
  decide +kernel

lemma sub_731 : checkTree
    ⟨-1000000, -750000, 250000, 500000, 862500, 948750, 0, 250000⟩
    (.split 0 (-875000)
      (.split 1 (375000)
        (.split 3 (125000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
        (.prune 1))
      (.split 1 (375000)
        (.split 3 (125000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
        (.split 3 (125000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))))
    = true := by
  decide +kernel

end Depth1.Cover.S55
end
