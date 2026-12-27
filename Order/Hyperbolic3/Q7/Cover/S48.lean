/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S48`

Verified subtrees (`12` subtrees, kernel weight `431`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S48

open Depth1.CoverCheck

lemma sub_13 : checkTree
    ⟨-750000, -500000, -750000, -500000, 862500, 1035000, -750000, -500000⟩
    (.split 2 (948750)
      (.split 0 (-625000)
        (.split 1 (-625000) (.leaf false [(7, 1, 2), (8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.split 1 (-625000)
          (.leaf false [(7, 1, 2), (8, 2, 0)])
          (.split 3 (-625000) (.leaf false []) (.leaf false [(8, 0, 1)]))))
      (.split 0 (-625000)
        (.split 1 (-625000) (.leaf true [(6, 0, 2)]) (.leaf false [(8, 0, 1)]))
        (.split 1 (-625000)
          (.split 3 (-625000) (.leaf false []) (.leaf false []))
          (.split 3 (-625000) (.leaf false []) (.leaf false [])))))
    = true := by
  decide +kernel

lemma sub_93 : checkTree
    ⟨-750000, -625000, -125000, 0, 862500, 948750, -500000, -250000⟩
    (.split 3 (-375000)
      (.split 2 (905625)
        (.split 0 (-687500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 0, 2)]))
        (.leaf false [(8, 0, 2)]))
      (.split 2 (905625)
        (.split 0 (-687500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 0, 2)]))
        (.split 0 (-687500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_296 : checkTree
    ⟨-750000, -500000, -750000, -500000, 862500, 948750, 0, 250000⟩
    (.split 0 (-625000)
      (.split 1 (-625000)
        (.split 3 (125000) (.leaf false [(8, 2, 0)]) (.leaf true []))
        (.split 3 (125000)
          (.split 2 (905625) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)]))
          (.leaf true [(7, 1, 2)])))
      (.split 1 (-625000)
        (.split 3 (125000) (.leaf false [(8, 2, 0)]) (.leaf true []))
        (.split 3 (125000) (.leaf false [(8, 2, 0)]) (.leaf true [(3, 1, 2)]))))
    = true := by
  decide +kernel

lemma sub_384 : checkTree
    ⟨-500000, -250000, -500000, -250000, 690000, 862500, 500000, 1000000⟩
    (.split 3 (750000)
      (.split 2 (776250)
        (.split 0 (-375000)
          (.split 1 (-375000)
            (.split 3 (625000)
              (.split 2 (733125)
                (.split 0 (-437500) (.prune 1) (.prune 3))
                (.split 0 (-437500) (.leaf false [(9, 2, 1)]) (.prune 3)))
              (.split 2 (733125) (.leaf false [(9, 2, 1)]) (.leaf false [(9, 1, 2)])))
            (.split 3 (625000)
              (.split 2 (733125)
                (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))
              (.split 2 (733125)
                (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))))
          (.prune 3))
        (.split 0 (-375000)
          (.split 1 (-375000)
            (.split 3 (625000)
              (.split 2 (819375) (.leaf false [(9, 1, 2)]) (.leaf false [(9, 0, 2)]))
              (.leaf false [(9, 1, 2)]))
            (.split 3 (625000)
              (.split 2 (819375)
                (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))
              (.split 2 (819375)
                (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))))
          (.prune 3)))
      (.split 2 (776250)
        (.split 0 (-375000)
          (.split 1 (-375000)
            (.split 3 (875000)
              (.split 2 (733125) (.leaf false [(9, 2, 1)]) (.leaf false [(9, 1, 2)]))
              (.leaf false [(9, 2, 1)]))
            (.split 3 (875000)
              (.split 2 (733125)
                (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))
              (.split 2 (733125)
                (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))))
          (.prune 3))
        (.split 0 (-375000)
          (.split 1 (-375000)
            (.leaf false [(9, 1, 2)])
            (.split 3 (875000)
              (.split 2 (819375)
                (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))
              (.split 2 (819375)
                (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))))
          (.prune 3))))
    = true := by
  decide +kernel

lemma sub_435 : checkTree
    ⟨-875000, -750000, -500000, -250000, 1293750, 1380000, 0, 250000⟩
    (.split 1 (-375000)
      (.split 3 (125000)
        (.split 2 (1336875)
          (.leaf false [(4, 2, 1)])
          (.split 0 (-812500) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 2, 1)])))
        (.split 2 (1336875)
          (.split 0 (-812500) (.leaf false []) (.leaf false []))
          (.split 0 (-812500)
            (.split 1 (-437500) (.leaf false []) (.leaf false []))
            (.leaf false []))))
      (.split 3 (125000) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 1, 2)])))
    = true := by
  decide +kernel

lemma sub_525 : checkTree
    ⟨-1000000, -875000, 0, 250000, 948750, 1035000, -500000, -250000⟩
    (.split 1 (125000)
      (.split 3 (-375000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
      (.split 3 (-375000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))
    = true := by
  decide +kernel

lemma sub_555 : checkTree
    ⟨-750000, -500000, 750000, 1000000, 862500, 1035000, -1000000, -500000⟩
    (.split 3 (-750000)
      (.split 2 (948750) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
      (.split 2 (948750)
        (.split 0 (-625000) (.prune 1) (.prune 1))
        (.split 0 (-625000)
          (.split 1 (875000) (.leaf false [(8, 2, 1)]) (.prune 0))
          (.split 1 (875000) (.leaf false [(8, 2, 1)]) (.prune 0)))))
    = true := by
  decide +kernel

lemma sub_736 : checkTree
    ⟨-750000, -500000, 0, 250000, 862500, 948750, 250000, 500000⟩
    (.split 0 (-625000)
      (.split 1 (125000)
        (.split 3 (375000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
        (.leaf false [(9, 0, 2), (16, 0, 2)]))
      (.split 1 (125000)
        (.split 3 (375000)
          (.split 2 (905625)
            (.split 0 (-562500) (.leaf false []) (.prune 3))
            (.split 0 (-562500) (.leaf false []) (.prune 3)))
          (.split 2 (905625)
            (.split 0 (-562500) (.leaf false []) (.prune 3))
            (.split 0 (-562500) (.leaf false []) (.prune 3))))
        (.leaf false [(2, 2, 1), (9, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_765 : checkTree
    ⟨-750000, -500000, 500000, 1000000, 862500, 1035000, 500000, 1000000⟩
    (.split 1 (750000)
      (.split 3 (750000)
        (.split 2 (948750)
          (.split 0 (-625000)
            (.split 1 (625000) (.leaf false [(9, 1, 2)]) (.leaf false []))
            (.leaf false []))
          (.leaf false [(9, 1, 2), (17, 2, 0)]))
        (.split 2 (948750)
          (.split 0 (-625000)
            (.split 1 (625000) (.leaf false [(6, 2, 0)]) (.leaf false []))
            (.split 1 (625000) (.leaf false [(6, 2, 0)]) (.leaf false [])))
          (.split 0 (-625000) (.leaf false [(6, 2, 0)]) (.leaf false [(6, 2, 0)]))))
      (.split 3 (750000)
        (.split 2 (948750)
          (.split 0 (-625000) (.prune 1) (.prune 1))
          (.leaf false [(6, 2, 0)]))
        (.split 2 (948750)
          (.split 0 (-625000) (.prune 1) (.prune 1))
          (.split 0 (-625000) (.leaf false []) (.leaf false [])))))
    = true := by
  decide +kernel

lemma sub_787 : checkTree
    ⟨-1000000, -750000, 250000, 500000, 1293750, 1380000, 0, 250000⟩
    (.split 0 (-875000)
      (.split 1 (375000)
        (.split 3 (125000)
          (.split 2 (1336875)
            (.leaf false [])
            (.split 0 (-937500) (.leaf false []) (.leaf false [])))
          (.split 2 (1336875)
            (.split 0 (-937500)
              (.split 1 (312500) (.leaf false [(16, 0, 2)]) (.leaf false []))
              (.leaf false [(16, 0, 2)]))
            (.leaf false [(16, 0, 2)])))
        (.split 3 (125000)
          (.leaf false [])
          (.split 2 (1336875)
            (.split 0 (-937500) (.split 1 (437500) (.prune 0) (.prune 0)) (.leaf false []))
            (.leaf false [(16, 0, 2)]))))
      (.split 1 (375000)
        (.split 3 (125000) (.leaf false [(16, 0, 2)]) (.leaf false []))
        (.split 3 (125000) (.leaf false [(16, 2, 1)]) (.leaf false []))))
    = true := by
  decide +kernel

lemma sub_791 : checkTree
    ⟨-1000000, -750000, 0, 250000, 1035000, 1207500, 500000, 750000⟩
    (.split 2 (1121250)
      (.split 0 (-875000)
        (.split 1 (125000)
          (.split 3 (625000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 1, 2)]))
          (.split 3 (625000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 1, 2)])))
        (.split 1 (125000)
          (.split 3 (625000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 1, 2)]))
          (.split 3 (625000) (.leaf false []) (.leaf false []))))
      (.split 0 (-875000)
        (.split 1 (125000)
          (.split 3 (625000)
            (.leaf false [(9, 0, 2)])
            (.split 2 (1164375) (.leaf false [(9, 1, 2)]) (.leaf false [])))
          (.split 3 (625000) (.leaf false []) (.leaf false [])))
        (.split 1 (125000)
          (.split 3 (625000) (.leaf false []) (.leaf false []))
          (.split 3 (625000) (.leaf false []) (.leaf false [(17, 0, 2)])))))
    = true := by
  decide +kernel

lemma sub_792 : checkTree
    ⟨-1000000, -750000, 0, 250000, 1035000, 1121250, 750000, 1000000⟩
    (.split 0 (-875000)
      (.split 1 (125000)
        (.leaf false [(9, 1, 2), (17, 2, 1), (150, 2, 0)])
        (.leaf false [(17, 2, 0)]))
      (.split 1 (125000) (.leaf false [(17, 2, 0)]) (.leaf false [(17, 2, 0)])))
    = true := by
  decide +kernel

end Depth1.Cover.S48
end
