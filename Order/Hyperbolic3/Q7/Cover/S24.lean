/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S24`

Verified subtrees (`13` subtrees, kernel weight `432`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S24

open Depth1.CoverCheck

lemma sub_48 : checkTree
    ⟨-750000, -625000, -250000, 0, 690000, 776250, -500000, -250000⟩
    (.split 1 (-125000)
      (.prune 1)
      (.split 3 (-375000)
        (.split 2 (733125)
          (.prune 1)
          (.split 0 (-687500) (.prune 1) (.split 1 (-62500) (.prune 1) (.prune 1))))
        (.split 2 (733125)
          (.prune 1)
          (.split 0 (-687500) (.prune 1) (.leaf false [(8, 2, 1)])))))
    = true := by
  decide +kernel

lemma sub_96 : checkTree
    ⟨-625000, -500000, -250000, 0, 948750, 1035000, -500000, -250000⟩
    (.split 1 (-125000)
      (.split 3 (-375000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 3 (-375000)
        (.split 2 (991875)
          (.split 0 (-562500)
            (.leaf false [(4, 2, 1), (8, 0, 2)])
            (.split 1 (-62500) (.prune 3) (.prune 3)))
          (.split 0 (-562500)
            (.leaf false [(4, 2, 1), (8, 0, 2)])
            (.split 1 (-62500) (.prune 3) (.prune 3))))
        (.split 2 (991875)
          (.split 0 (-562500)
            (.leaf false [(4, 2, 1), (8, 0, 2)])
            (.split 1 (-62500) (.prune 3) (.prune 3)))
          (.split 0 (-562500)
            (.leaf false [(4, 2, 1), (8, 0, 2)])
            (.split 1 (-62500) (.prune 3) (.prune 3))))))
    = true := by
  decide +kernel

lemma sub_216 : checkTree
    ⟨-1000000, -875000, -250000, -125000, 1164375, 1207500, -250000, -125000⟩
    (.split 0 (-937500)
      (.split 1 (-187500)
        (.split 3 (-187500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.leaf false [(4, 2, 1), (8, 0, 2)]))
    = true := by
  decide +kernel

lemma sub_226 : checkTree
    ⟨-750000, -625000, -500000, -250000, 1121250, 1207500, -250000, 0⟩
    (.split 1 (-375000)
      (.split 3 (-125000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 3 (-125000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_361 : checkTree
    ⟨-1000000, -750000, -500000, -250000, 862500, 1035000, 750000, 1000000⟩
    (.split 2 (948750)
      (.split 0 (-875000)
        (.split 1 (-375000)
          (.prune 1)
          (.split 3 (875000) (.leaf false [(9, 0, 1)]) (.leaf false [(9, 0, 1)])))
        (.split 1 (-375000)
          (.split 3 (875000) (.leaf false [(9, 0, 1)]) (.leaf false [(9, 0, 1)]))
          (.split 3 (875000) (.leaf false [(9, 2, 1)]) (.leaf false [(9, 1, 2)]))))
      (.split 0 (-875000)
        (.split 1 (-375000) (.leaf true [(7, 1, 0)]) (.leaf true [(7, 1, 0)]))
        (.split 1 (-375000) (.leaf false [(9, 0, 1)]) (.leaf false [(9, 1, 2)]))))
    = true := by
  decide +kernel

lemma sub_484 : checkTree
    ⟨-500000, -250000, -1000000, -750000, 1207500, 1380000, 0, 500000⟩
    (.split 3 (250000)
      (.split 2 (1293750)
        (.split 0 (-375000)
          (.split 1 (-875000) (.prune 4) (.split 3 (125000) (.leaf true []) (.leaf true [])))
          (.split 1 (-875000) (.prune 4) (.leaf true [(3, 2, 0)])))
        (.split 0 (-375000)
          (.split 1 (-875000) (.prune 4) (.leaf true [(3, 2, 0)]))
          (.leaf true [(3, 2, 0)])))
      (.split 2 (1293750)
        (.split 0 (-375000)
          (.split 1 (-875000)
            (.prune 4)
            (.split 3 (375000) (.leaf false []) (.leaf false [])))
          (.split 1 (-875000) (.prune 4) (.leaf true [])))
        (.split 0 (-375000)
          (.split 1 (-875000) (.prune 4) (.leaf true [(3, 1, 0)]))
          (.leaf false [(8, 0, 1)]))))
    = true := by
  decide +kernel

lemma sub_509 : checkTree
    ⟨-750000, -500000, 250000, 500000, 862500, 1035000, -1000000, -750000⟩
    (.split 2 (948750)
      (.split 0 (-625000)
        (.split 1 (375000)
          (.leaf false [(8, 2, 0)])
          (.split 3 (-875000) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 1)])))
        (.split 1 (375000) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 1)])))
      (.split 0 (-625000)
        (.split 1 (375000) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)]))
        (.split 1 (375000) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)]))))
    = true := by
  decide +kernel

lemma sub_553 : checkTree
    ⟨-750000, -500000, 500000, 750000, 862500, 948750, -750000, -500000⟩
    (.split 0 (-625000)
      (.split 1 (625000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
      (.split 1 (625000) (.leaf false [(4, 2, 1), (8, 2, 1)]) (.leaf false [(8, 2, 1)])))
    = true := by
  decide +kernel

lemma sub_556 : checkTree
    ⟨-1000000, -500000, 500000, 1000000, 690000, 862500, -500000, 0⟩
    (.split 0 (-750000)
      (.prune 1)
      (.split 1 (750000)
        (.split 3 (-250000)
          (.split 2 (776250)
            (.prune 1)
            (.split 0 (-625000)
              (.prune 1)
              (.split 1 (625000)
                (.split 3 (-375000) (.leaf false []) (.leaf false [(8, 0, 2)]))
                (.prune 1))))
          (.split 2 (776250)
            (.prune 1)
            (.split 0 (-625000)
              (.prune 1)
              (.split 1 (625000)
                (.split 3 (-125000) (.leaf false []) (.leaf false [(9, 0, 2)]))
                (.prune 1)))))
        (.prune 1)))
    = true := by
  decide +kernel

lemma sub_696 : checkTree
    ⟨-750000, -625000, 500000, 750000, 1207500, 1293750, -750000, -500000⟩
    (.split 1 (625000)
      (.split 3 (-625000)
        (.leaf false [(4, 0, 2), (8, 0, 2)])
        (.leaf false [(4, 0, 2), (8, 0, 2)]))
      (.split 3 (-625000)
        (.leaf false [(4, 0, 2), (8, 2, 1)])
        (.leaf false [(4, 0, 2), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_730 : checkTree
    ⟨-1000000, -750000, 0, 250000, 948750, 1035000, 250000, 500000⟩
    (.split 0 (-875000)
      (.split 1 (125000)
        (.split 3 (375000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
        (.split 3 (375000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)])))
      (.split 1 (125000)
        (.split 3 (375000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
        (.split 3 (375000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_793 : checkTree
    ⟨-1000000, -750000, 0, 250000, 1121250, 1207500, 750000, 1000000⟩
    (.split 0 (-875000)
      (.split 1 (125000)
        (.split 3 (875000) (.leaf false []) (.leaf false [(17, 0, 2), (150, 0, 2)]))
        (.split 3 (875000) (.leaf false [(17, 0, 2)]) (.leaf false [(17, 0, 2)])))
      (.split 1 (125000)
        (.split 3 (875000) (.leaf false [(17, 0, 2)]) (.leaf false []))
        (.leaf false [(17, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_809 : checkTree
    ⟨-750000, -500000, 500000, 750000, 1035000, 1207500, 500000, 1000000⟩
    (.split 3 (750000)
      (.split 2 (1121250)
        (.split 0 (-625000) (.leaf false [(9, 1, 2), (17, 2, 0)]) (.leaf false []))
        (.split 0 (-625000) (.leaf false [(17, 2, 0)]) (.leaf false [])))
      (.split 2 (1121250)
        (.split 0 (-625000) (.leaf false [(6, 2, 0)]) (.leaf false [(6, 2, 0)]))
        (.split 0 (-625000)
          (.leaf false [(6, 2, 0)])
          (.split 1 (625000) (.leaf false [(6, 2, 0)]) (.leaf false [(6, 2, 0)])))))
    = true := by
  decide +kernel

end Depth1.Cover.S24
end
