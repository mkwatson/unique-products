/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S39`

Verified subtrees (`12` subtrees, kernel weight `431`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S39

open Depth1.CoverCheck

lemma sub_61 : checkTree
    ⟨-625000, -500000, -250000, -125000, 776250, 862500, -125000, 0⟩
    (.split 2 (819375)
      (.split 0 (-562500)
        (.leaf false [(8, 2, 1)])
        (.split 1 (-187500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
      (.leaf false [(8, 0, 2)]))
    = true := by
  decide +kernel

lemma sub_76 : checkTree
    ⟨-875000, -750000, -250000, -125000, 948750, 1035000, -500000, -250000⟩
    (.split 3 (-375000)
      (.split 2 (991875)
        (.split 0 (-812500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 0, 2)]))
        (.split 0 (-812500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 0, 2)])))
      (.split 2 (991875)
        (.split 0 (-812500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
        (.split 0 (-812500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))))
    = true := by
  decide +kernel

lemma sub_155 : checkTree
    ⟨-1000000, -875000, -250000, 0, 1121250, 1207500, -750000, -500000⟩
    (.split 1 (-125000)
      (.split 3 (-625000)
        (.split 2 (1164375)
          (.split 0 (-937500) (.leaf true [(6, 0, 2)]) (.leaf false [(8, 0, 2), (153, 0, 2)]))
          (.leaf false [(8, 0, 2), (153, 0, 2)]))
        (.leaf false [(8, 0, 2), (153, 0, 2)]))
      (.split 3 (-625000) (.leaf false [(8, 0, 2), (153, 0, 2)]) (.leaf false [(8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_165 : checkTree
    ⟨-1000000, -750000, -500000, -250000, 1293750, 1380000, -1000000, -750000⟩
    (.split 0 (-875000)
      (.split 1 (-375000)
        (.split 3 (-875000) (.leaf true []) (.leaf true []))
        (.split 3 (-875000)
          (.split 2 (1336875)
            (.leaf false [(14, 0, 2)])
            (.split 0 (-937500) (.leaf true []) (.leaf false [(14, 0, 2)])))
          (.split 2 (1336875)
            (.leaf false [(14, 0, 2)])
            (.split 0 (-937500) (.leaf true []) (.leaf false [(14, 0, 2)])))))
      (.split 1 (-375000)
        (.split 3 (-875000)
          (.leaf false [(14, 0, 2)])
          (.split 2 (1336875) (.leaf false [(24, 1, 2)]) (.leaf false [(14, 0, 2)])))
        (.split 3 (-875000) (.leaf false [(14, 0, 2)]) (.leaf false [(14, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_262 : checkTree
    ⟨-1000000, -875000, -125000, 0, 1207500, 1293750, -250000, -125000⟩
    (.split 2 (1250625)
      (.split 0 (-937500)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 0 (-937500)
        (.split 1 (-62500)
          (.leaf false [(4, 2, 1), (8, 0, 2)])
          (.leaf false [(4, 0, 2), (8, 0, 2)]))
        (.split 1 (-62500)
          (.leaf false [(4, 2, 1), (8, 0, 2)])
          (.leaf false [(4, 0, 2), (8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_291 : checkTree
    ⟨-1000000, -500000, -1000000, -500000, 690000, 862500, 0, 500000⟩
    (.split 0 (-750000)
      (.prune 1)
      (.split 1 (-750000)
        (.prune 1)
        (.split 3 (250000)
          (.split 2 (776250)
            (.prune 1)
            (.split 0 (-625000)
              (.prune 1)
              (.split 1 (-625000)
                (.prune 1)
                (.split 3 (125000)
                  (.split 2 (819375) (.prune 1) (.leaf false [(8, 2, 0)]))
                  (.leaf true [(37, 2, 0)])))))
          (.split 2 (776250)
            (.prune 1)
            (.split 0 (-625000)
              (.prune 1)
              (.split 1 (-625000)
                (.prune 1)
                (.split 3 (375000)
                  (.split 2 (819375) (.prune 1) (.leaf false [(9, 0, 2)]))
                  (.split 2 (819375)
                    (.prune 1)
                    (.split 0 (-562500) (.prune 1) (.leaf false [(9, 0, 2)]))))))))))
    = true := by
  decide +kernel

lemma sub_420 : checkTree
    ⟨-875000, -750000, -250000, 0, 1035000, 1121250, 250000, 500000⟩
    (.split 1 (-125000)
      (.split 3 (375000)
        (.leaf false [(9, 0, 2), (16, 2, 1)])
        (.leaf false [(9, 0, 2), (16, 2, 1)]))
      (.split 3 (375000)
        (.split 2 (1078125)
          (.leaf false [(9, 0, 2)])
          (.split 0 (-812500) (.leaf false []) (.leaf false [])))
        (.leaf false [(9, 0, 2), (16, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_495 : checkTree
    ⟨-625000, -500000, 0, 250000, 776250, 862500, -750000, -500000⟩
    (.split 1 (125000)
      (.split 3 (-625000)
        (.split 2 (819375)
          (.split 0 (-562500) (.leaf false [(8, 2, 0)]) (.prune 3))
          (.split 0 (-562500) (.leaf false [(8, 0, 2)]) (.prune 3)))
        (.split 2 (819375)
          (.split 0 (-562500) (.leaf false [(8, 2, 0)]) (.prune 3))
          (.split 0 (-562500) (.leaf false [(8, 0, 2)]) (.prune 3))))
      (.split 3 (-625000)
        (.split 2 (819375) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)]))
        (.split 2 (819375) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))))
    = true := by
  decide +kernel

lemma sub_528 : checkTree
    ⟨-875000, -750000, 0, 250000, 862500, 948750, -250000, 0⟩
    (.split 1 (125000)
      (.split 3 (-125000)
        (.split 2 (905625) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
        (.leaf false [(8, 0, 2), (9, 0, 2)]))
      (.split 3 (-125000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 0, 2), (9, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_612 : checkTree
    ⟨-1000000, -875000, 0, 125000, 1121250, 1164375, -375000, -250000⟩
    (.split 0 (-937500)
      (.split 1 (62500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
      (.split 1 (62500)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 0, 2), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_613 : checkTree
    ⟨-1000000, -875000, 0, 125000, 1164375, 1207500, -375000, -250000⟩
    (.split 0 (-937500)
      (.split 1 (62500)
        (.split 3 (-312500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.split 3 (-312500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
      (.leaf false [(4, 2, 1), (8, 0, 2)]))
    = true := by
  decide +kernel

lemma sub_780 : checkTree
    ⟨-1000000, -875000, 0, 125000, 1293750, 1380000, 0, 125000⟩
    (.split 2 (1336875)
      (.split 0 (-937500)
        (.split 1 (62500) (.leaf false [(4, 1, 2), (152, 2, 1)]) (.leaf false []))
        (.leaf false [(4, 1, 2), (16, 0, 2)]))
      (.split 0 (-937500)
        (.split 1 (62500) (.leaf false [(4, 1, 2), (152, 2, 1)]) (.leaf false []))
        (.leaf false [(4, 1, 2), (16, 0, 2)])))
    = true := by
  decide +kernel

end Depth1.Cover.S39
end
