/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S03`

Verified subtrees (`12` subtrees, kernel weight `431`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S03

open Depth1.CoverCheck

lemma sub_227 : checkTree
    ⟨-625000, -500000, -500000, -250000, 1121250, 1207500, -250000, 0⟩
    (.split 1 (-375000)
      (.split 3 (-125000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 3 (-125000) (.leaf false [(4, 2, 1), (8, 0, 2)]) (.leaf false [(4, 2, 1)])))
    = true := by
  decide +kernel

lemma sub_233 : checkTree
    ⟨-750000, -500000, -250000, 0, 1121250, 1207500, -250000, 0⟩
    (.split 0 (-625000)
      (.split 1 (-125000)
        (.split 3 (-125000)
          (.leaf false [(4, 2, 1), (8, 0, 2)])
          (.leaf false [(4, 2, 1), (8, 0, 2)]))
        (.split 3 (-125000) (.leaf false [(4, 2, 1), (8, 0, 2)]) (.leaf false [(4, 2, 1)])))
      (.split 1 (-125000)
        (.split 3 (-125000)
          (.split 2 (1164375) (.leaf false [(4, 2, 1)]) (.prune 2))
          (.leaf false [(4, 2, 1)]))
        (.prune 2)))
    = true := by
  decide +kernel

lemma sub_314 : checkTree
    ⟨-625000, -500000, -125000, 0, 690000, 776250, 0, 250000⟩
    (.split 3 (125000)
      (.split 2 (733125)
        (.split 0 (-562500)
          (.leaf false [(9, 0, 2)])
          (.split 1 (-62500) (.prune 3) (.prune 3)))
        (.split 0 (-562500)
          (.leaf false [(8, 0, 2), (9, 0, 2)])
          (.split 1 (-62500) (.prune 3) (.prune 3))))
      (.split 2 (733125)
        (.split 0 (-562500)
          (.leaf false [(9, 0, 2)])
          (.split 1 (-62500) (.prune 3) (.prune 3)))
        (.split 0 (-562500)
          (.leaf false [(9, 0, 2)])
          (.split 1 (-62500) (.prune 3) (.prune 3)))))
    = true := by
  decide +kernel

lemma sub_345 : checkTree
    ⟨-1000000, -750000, -500000, 0, 690000, 862500, 500000, 1000000⟩
    (.split 1 (-250000)
      (.prune 1)
      (.split 3 (750000)
        (.split 2 (776250)
          (.prune 1)
          (.split 0 (-875000)
            (.prune 1)
            (.split 1 (-125000)
              (.prune 1)
              (.split 3 (625000)
                (.split 2 (819375) (.prune 1) (.leaf false [(9, 0, 2)]))
                (.split 2 (819375)
                  (.prune 1)
                  (.split 0 (-812500) (.prune 1) (.leaf false [(9, 1, 2)])))))))
        (.split 2 (776250)
          (.prune 1)
          (.split 0 (-875000)
            (.prune 1)
            (.split 1 (-125000)
              (.prune 1)
              (.split 3 (875000) (.leaf false [(9, 1, 2)]) (.leaf false [])))))))
    = true := by
  decide +kernel

lemma sub_350 : checkTree
    ⟨-750000, -500000, -500000, -250000, 690000, 862500, 750000, 1000000⟩
    (.split 2 (776250)
      (.split 0 (-625000)
        (.prune 1)
        (.split 1 (-375000)
          (.prune 1)
          (.split 3 (875000)
            (.split 2 (733125) (.prune 1) (.leaf false [(9, 1, 2)]))
            (.split 2 (733125) (.prune 1) (.leaf false [(9, 1, 2)])))))
      (.split 0 (-625000)
        (.split 1 (-375000)
          (.split 3 (875000) (.leaf false [(9, 2, 1)]) (.leaf false [(9, 2, 1)]))
          (.split 3 (875000)
            (.split 2 (819375) (.leaf false [(9, 2, 1)]) (.leaf false [(9, 1, 2)]))
            (.leaf false [(9, 1, 2)])))
        (.split 1 (-375000)
          (.split 3 (875000) (.leaf false [(9, 2, 1)]) (.leaf false [(9, 1, 2)]))
          (.split 3 (875000) (.leaf false [(9, 1, 2)]) (.leaf false [(9, 1, 2)])))))
    = true := by
  decide +kernel

lemma sub_360 : checkTree
    ⟨-1000000, -750000, -500000, -250000, 948750, 1035000, 500000, 750000⟩
    (.split 0 (-875000)
      (.split 1 (-375000) (.leaf true [(7, 2, 0)]) (.leaf true [(7, 2, 0)]))
      (.split 1 (-375000)
        (.split 3 (625000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 1)]))
        (.split 3 (625000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 1)]))))
    = true := by
  decide +kernel

lemma sub_468 : checkTree
    ⟨-750000, -500000, -250000, 0, 1035000, 1207500, 750000, 1000000⟩
    (.split 2 (1121250)
      (.split 0 (-625000)
        (.split 1 (-125000)
          (.split 3 (875000) (.leaf false []) (.leaf false []))
          (.leaf false [(17, 0, 2)]))
        (.split 1 (-125000)
          (.leaf false [(2, 2, 1), (17, 0, 2)])
          (.split 3 (875000)
            (.split 2 (1078125)
              (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3)))
              (.split 0 (-562500) (.leaf false []) (.prune 2)))
            (.split 2 (1078125)
              (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3)))
              (.split 0 (-562500) (.leaf false []) (.prune 2))))))
      (.split 0 (-625000)
        (.split 1 (-125000)
          (.split 3 (875000) (.leaf false [(17, 0, 2)]) (.leaf false [(17, 0, 2)]))
          (.leaf false [(2, 2, 1), (17, 0, 2), (22, 1, 2)]))
        (.split 1 (-125000) (.leaf false [(2, 2, 1)]) (.prune 2))))
    = true := by
  decide +kernel

lemma sub_584 : checkTree
    ⟨-750000, -625000, 250000, 500000, 1121250, 1207500, -750000, -500000⟩
    (.split 1 (375000)
      (.split 3 (-625000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 0, 2), (8, 0, 2)]))
      (.split 3 (-625000)
        (.leaf false [(4, 0, 2), (8, 0, 2)])
        (.leaf false [(4, 0, 2), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_610 : checkTree
    ⟨-875000, -750000, 125000, 250000, 1035000, 1121250, -500000, -250000⟩
    (.split 3 (-375000)
      (.split 2 (1078125)
        (.leaf false [(4, 2, 1), (8, 2, 1)])
        (.leaf false [(4, 2, 1), (8, 2, 1)]))
      (.leaf false [(4, 0, 2), (8, 0, 2)]))
    = true := by
  decide +kernel

lemma sub_658 : checkTree
    ⟨-875000, -750000, 0, 250000, 1293750, 1380000, -500000, -250000⟩
    (.split 1 (125000)
      (.split 3 (-375000)
        (.split 2 (1336875)
          (.split 0 (-812500) (.leaf false [(4, 2, 1), (8, 0, 2)]) (.prune 2))
          (.prune 2))
        (.split 2 (1336875)
          (.split 0 (-812500) (.leaf false [(4, 0, 2), (8, 0, 2)]) (.prune 2))
          (.prune 2)))
      (.split 3 (-375000)
        (.split 2 (1336875) (.leaf false [(4, 0, 2), (8, 0, 2)]) (.prune 2))
        (.split 2 (1336875) (.leaf false [(4, 0, 2), (8, 0, 2)]) (.prune 2))))
    = true := by
  decide +kernel

lemma sub_732 : checkTree
    ⟨-1000000, -750000, 250000, 500000, 948750, 1035000, 0, 250000⟩
    (.split 0 (-875000)
      (.split 1 (375000)
        (.split 3 (125000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
        (.split 3 (125000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)])))
      (.split 1 (375000)
        (.split 3 (125000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
        (.leaf false [(9, 0, 2), (29, 2, 0)])))
    = true := by
  decide +kernel

lemma sub_774 : checkTree
    ⟨-750000, -500000, 0, 250000, 1035000, 1207500, 0, 250000⟩
    (.split 2 (1121250)
      (.split 0 (-625000)
        (.split 1 (125000)
          (.split 3 (125000) (.leaf false [(16, 0, 2)]) (.leaf false [(16, 0, 2)]))
          (.split 3 (125000) (.leaf false []) (.leaf false [(16, 0, 2)])))
        (.split 1 (125000)
          (.split 3 (125000)
            (.split 2 (1078125)
              (.split 0 (-562500) (.leaf false []) (.prune 3))
              (.split 0 (-562500) (.leaf false []) (.prune 2)))
            (.split 2 (1078125)
              (.split 0 (-562500) (.leaf false []) (.prune 3))
              (.split 0 (-562500) (.leaf false []) (.prune 2))))
          (.leaf false [(16, 0, 2)])))
      (.split 0 (-625000)
        (.split 1 (125000)
          (.split 3 (125000) (.leaf false [(16, 0, 2)]) (.leaf false []))
          (.split 3 (125000) (.leaf false [(16, 0, 2)]) (.leaf false [])))
        (.split 1 (125000) (.prune 2) (.leaf false [(2, 2, 0), (16, 0, 2)]))))
    = true := by
  decide +kernel

end Depth1.Cover.S03
end
