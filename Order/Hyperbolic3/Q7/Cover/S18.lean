/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S18`

Verified subtrees (`12` subtrees, kernel weight `429`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S18

open Depth1.CoverCheck

lemma sub_129 : checkTree
    ⟨-625000, -500000, -750000, -500000, 1121250, 1207500, -250000, 0⟩
    (.split 1 (-625000)
      (.split 3 (-125000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 3 (-125000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_153 : checkTree
    ⟨-1000000, -875000, -250000, 0, 1035000, 1121250, -750000, -500000⟩
    (.split 1 (-125000)
      (.split 3 (-625000)
        (.leaf false [(8, 0, 2), (153, 2, 1)])
        (.split 2 (1078125) (.leaf true [(6, 1, 2)]) (.leaf false [(8, 0, 2), (153, 0, 2)])))
      (.split 3 (-625000)
        (.leaf false [(8, 0, 2), (153, 2, 1)])
        (.split 2 (1078125)
          (.split 0 (-937500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 0, 2)]))
          (.leaf false [(8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_156 : checkTree
    ⟨-875000, -750000, -250000, 0, 1121250, 1207500, -750000, -500000⟩
    (.split 1 (-125000)
      (.split 3 (-625000) (.leaf false [(8, 0, 2)]) (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 3 (-625000) (.leaf false [(8, 0, 2)]) (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_168 : checkTree
    ⟨-1000000, -875000, -500000, -250000, 1293750, 1380000, -750000, -500000⟩
    (.split 1 (-375000)
      (.split 3 (-625000)
        (.leaf true [(6, 0, 2)])
        (.split 2 (1336875) (.leaf true [(6, 2, 0)]) (.leaf true [(6, 2, 0)])))
      (.split 3 (-625000)
        (.split 2 (1336875)
          (.leaf false [])
          (.split 0 (-937500) (.leaf true [(6, 0, 2)]) (.leaf false [])))
        (.split 2 (1336875)
          (.leaf false [(4, 2, 1), (8, 0, 2)])
          (.split 0 (-937500) (.leaf true [(6, 2, 0)]) (.leaf false [(4, 2, 1)])))))
    = true := by
  decide +kernel

lemma sub_498 : checkTree
    ⟨-1000000, -750000, 0, 250000, 862500, 1035000, -1000000, -750000⟩
    (.split 2 (948750)
      (.split 0 (-875000)
        (.split 1 (125000) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)]))
        (.leaf false [(8, 2, 0), (14, 2, 0)]))
      (.split 0 (-875000)
        (.split 1 (125000)
          (.leaf false [(8, 2, 0), (153, 2, 1)])
          (.leaf false [(8, 2, 0), (14, 0, 2)]))
        (.split 1 (125000)
          (.leaf false [(8, 2, 0), (14, 0, 2)])
          (.leaf false [(8, 2, 0), (14, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_500 : checkTree
    ⟨-1000000, -750000, 0, 250000, 948750, 1035000, -750000, -500000⟩
    (.split 0 (-875000)
      (.split 1 (125000)
        (.split 3 (-625000) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 1)]))
        (.split 3 (-625000) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 1)])))
      (.split 1 (125000)
        (.split 3 (-625000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 2, 1)]))
        (.split 3 (-625000) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 1)]))))
    = true := by
  decide +kernel

lemma sub_516 : checkTree
    ⟨-750000, -625000, 0, 250000, 690000, 776250, -250000, 0⟩
    (.split 1 (125000)
      (.split 3 (-125000)
        (.split 2 (733125) (.prune 1) (.leaf false [(8, 2, 1)]))
        (.leaf false [(8, 2, 1), (9, 0, 2)]))
      (.prune 1))
    = true := by
  decide +kernel

lemma sub_522 : checkTree
    ⟨-750000, -625000, 250000, 500000, 776250, 862500, -250000, 0⟩
    (.split 1 (375000)
      (.split 3 (-125000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 0, 2), (9, 0, 2)]))
      (.split 3 (-125000) (.leaf false [(8, 0, 2)]) (.leaf false [(9, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_596 : checkTree
    ⟨-1000000, -875000, 375000, 500000, 1207500, 1293750, -750000, -500000⟩
    (.split 3 (-625000)
      (.split 2 (1250625) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 0, 2)]))
      (.split 2 (1250625)
        (.split 0 (-937500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
        (.split 0 (-937500)
          (.split 1 (437500) (.prune 0) (.prune 0))
          (.leaf false [(4, 2, 1), (8, 2, 1)]))))
    = true := by
  decide +kernel

lemma sub_649 : checkTree
    ⟨-875000, -750000, 0, 125000, 1207500, 1293750, -500000, -250000⟩
    (.split 3 (-375000)
      (.leaf false [(4, 2, 1), (8, 0, 2)])
      (.split 2 (1250625)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.split 0 (-812500)
          (.leaf false [(4, 0, 2), (8, 0, 2)])
          (.leaf false [(4, 0, 2), (8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_686 : checkTree
    ⟨-625000, -500000, 500000, 750000, 1121250, 1207500, -750000, -500000⟩
    (.split 1 (625000)
      (.split 3 (-625000)
        (.leaf false [(4, 0, 2), (8, 0, 2)])
        (.leaf false [(4, 0, 2), (8, 0, 2)]))
      (.split 3 (-625000) (.leaf false [(8, 0, 2)]) (.leaf false [(4, 0, 2), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_775 : checkTree
    ⟨-750000, -500000, 0, 250000, 1035000, 1207500, 250000, 500000⟩
    (.split 2 (1121250)
      (.split 0 (-625000)
        (.split 1 (125000)
          (.split 3 (375000) (.leaf false [(2, 2, 0)]) (.leaf false []))
          (.leaf false [(2, 2, 1), (9, 0, 2)]))
        (.split 1 (125000)
          (.split 3 (375000)
            (.split 2 (1078125)
              (.split 0 (-562500) (.leaf false []) (.prune 3))
              (.split 0 (-562500) (.leaf false []) (.prune 2)))
            (.split 2 (1078125)
              (.split 0 (-562500) (.leaf false []) (.prune 3))
              (.split 0 (-562500) (.leaf false []) (.prune 2))))
          (.split 3 (375000) (.leaf false [(2, 2, 1)]) (.leaf false []))))
      (.split 0 (-625000)
        (.split 1 (125000)
          (.split 3 (375000) (.leaf false [(2, 2, 0)]) (.leaf false [(2, 2, 1)]))
          (.split 3 (375000) (.leaf false []) (.leaf false [])))
        (.split 1 (125000)
          (.prune 2)
          (.split 3 (375000) (.leaf false [(2, 2, 0)]) (.leaf false [(2, 2, 1)])))))
    = true := by
  decide +kernel

end Depth1.Cover.S18
end
