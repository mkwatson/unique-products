/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S07`

Verified subtrees (`12` subtrees, kernel weight `431`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S07

open Depth1.CoverCheck

lemma sub_66 : checkTree
    ⟨-875000, -750000, -375000, -250000, 948750, 1035000, -500000, -250000⟩
    (.split 3 (-375000)
      (.split 2 (991875)
        (.leaf false [(8, 2, 0)])
        (.split 0 (-812500)
          (.split 1 (-312500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
          (.leaf false [(8, 0, 2)])))
      (.split 2 (991875)
        (.split 0 (-812500)
          (.leaf false [(8, 2, 1)])
          (.split 1 (-312500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 1)])))
        (.split 0 (-812500)
          (.split 1 (-312500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
          (.split 1 (-312500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))))
    = true := by
  decide +kernel

lemma sub_132 : checkTree
    ⟨-1000000, -750000, -750000, -500000, 1293750, 1380000, -500000, -250000⟩
    (.split 0 (-875000)
      (.split 1 (-625000) (.prune 0) (.prune 0))
      (.split 1 (-625000)
        (.split 3 (-375000)
          (.split 2 (1336875)
            (.leaf true [(6, 1, 2)])
            (.split 0 (-812500) (.prune 0) (.leaf false [(4, 2, 1)])))
          (.split 2 (1336875)
            (.leaf true [(6, 1, 2)])
            (.split 0 (-812500) (.prune 0) (.leaf false [(4, 2, 1)]))))
        (.split 3 (-375000)
          (.split 2 (1336875) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 2, 1)]))
          (.split 2 (1336875)
            (.leaf false [(4, 2, 1), (8, 0, 2)])
            (.leaf false [(4, 2, 1), (8, 0, 2)])))))
    = true := by
  decide +kernel

lemma sub_167 : checkTree
    ⟨-875000, -750000, -500000, -250000, 1207500, 1293750, -750000, -500000⟩
    (.split 1 (-375000)
      (.split 3 (-625000) (.leaf false []) (.leaf false [(4, 2, 1)]))
      (.split 3 (-625000) (.leaf false []) (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_185 : checkTree
    ⟨-875000, -750000, -500000, -250000, 1121250, 1207500, -500000, -250000⟩
    (.split 1 (-375000)
      (.split 3 (-375000)
        (.split 2 (1164375)
          (.leaf true [(6, 1, 2)])
          (.split 0 (-812500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 3 (-375000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_255 : checkTree
    ⟨-1000000, -875000, -125000, 0, 1207500, 1293750, -375000, -250000⟩
    (.split 2 (1250625)
      (.split 0 (-937500)
        (.split 1 (-62500)
          (.split 3 (-312500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
          (.split 3 (-312500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.leaf false [(4, 2, 1), (8, 0, 2)]))
    = true := by
  decide +kernel

lemma sub_422 : checkTree
    ⟨-1000000, -875000, -125000, 0, 1121250, 1207500, 250000, 500000⟩
    (.split 3 (375000)
      (.split 2 (1164375)
        (.leaf false [(9, 0, 2), (16, 2, 1)])
        (.split 0 (-937500) (.leaf false [(9, 0, 2), (16, 2, 1)]) (.leaf false [(16, 2, 1)])))
      (.leaf false [(9, 0, 2), (16, 2, 1)]))
    = true := by
  decide +kernel

lemma sub_574 : checkTree
    ⟨-1000000, -875000, 250000, 500000, 1121250, 1207500, -750000, -500000⟩
    (.split 1 (375000)
      (.split 3 (-625000)
        (.split 2 (1164375) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.split 2 (1164375) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))
      (.split 3 (-625000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))
    = true := by
  decide +kernel

lemma sub_692 : checkTree
    ⟨-875000, -750000, 625000, 750000, 1293750, 1380000, -750000, -500000⟩
    (.split 3 (-625000)
      (.leaf false [(4, 0, 2), (8, 2, 1)])
      (.split 2 (1336875)
        (.leaf false [(4, 0, 2), (8, 2, 1)])
        (.leaf false [(4, 0, 2), (8, 2, 1)])))
    = true := by
  decide +kernel

lemma sub_718 : checkTree
    ⟨-750000, -500000, 750000, 1000000, 1207500, 1380000, -500000, 0⟩
    (.split 3 (-250000)
      (.split 2 (1293750)
        (.split 0 (-625000)
          (.split 1 (875000)
            (.split 3 (-375000) (.leaf true [(6, 2, 0)]) (.leaf false [(4, 0, 2)]))
            (.prune 0))
          (.split 1 (875000) (.leaf false [(4, 0, 2), (8, 0, 2)]) (.prune 0)))
        (.split 0 (-625000)
          (.split 1 (875000)
            (.split 3 (-375000) (.leaf false [(4, 0, 2)]) (.leaf false [(4, 0, 2)]))
            (.prune 0))
          (.leaf false [(4, 0, 2)])))
      (.split 2 (1293750)
        (.split 0 (-625000)
          (.split 1 (875000) (.leaf false [(9, 0, 2)]) (.prune 0))
          (.leaf false []))
        (.split 0 (-625000) (.leaf false [(4, 1, 2)]) (.leaf false []))))
    = true := by
  decide +kernel

lemma sub_734 : checkTree
    ⟨-1000000, -750000, 250000, 500000, 948750, 1035000, 250000, 500000⟩
    (.split 0 (-875000)
      (.split 1 (375000)
        (.split 3 (375000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
        (.split 3 (375000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)])))
      (.split 1 (375000)
        (.split 3 (375000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
        (.leaf false [(9, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_785 : checkTree
    ⟨-1000000, -750000, 0, 250000, 1293750, 1380000, 250000, 500000⟩
    (.split 0 (-875000)
      (.split 1 (125000)
        (.split 3 (375000) (.leaf false [(2, 2, 0)]) (.leaf false []))
        (.split 3 (375000) (.leaf false []) (.leaf false [])))
      (.split 1 (125000)
        (.split 3 (375000) (.leaf false [(2, 2, 0)]) (.leaf false [(2, 2, 1)]))
        (.split 3 (375000) (.leaf false [(2, 2, 1)]) (.leaf false []))))
    = true := by
  decide +kernel

lemma sub_801 : checkTree
    ⟨-1000000, -750000, 250000, 500000, 1207500, 1380000, 500000, 750000⟩
    (.split 2 (1293750)
      (.split 0 (-875000)
        (.split 1 (375000)
          (.split 3 (625000) (.leaf false []) (.leaf false [(17, 2, 0)]))
          (.split 3 (625000) (.leaf false []) (.leaf false [(17, 0, 2)])))
        (.split 1 (375000)
          (.split 3 (625000) (.leaf false [(17, 0, 2)]) (.leaf false []))
          (.split 3 (625000) (.leaf false [(17, 0, 2)]) (.leaf false []))))
      (.split 0 (-875000)
        (.split 1 (375000)
          (.split 3 (625000)
            (.split 2 (1336875)
              (.leaf false [])
              (.split 0 (-937500) (.leaf false []) (.leaf false [])))
            (.leaf false []))
          (.split 3 (625000) (.leaf false [(17, 2, 0)]) (.leaf false [])))
        (.split 1 (375000)
          (.split 3 (625000) (.leaf false []) (.leaf false []))
          (.split 3 (625000) (.leaf false []) (.leaf false [])))))
    = true := by
  decide +kernel

end Depth1.Cover.S07
end
