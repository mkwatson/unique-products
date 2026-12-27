/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S35`

Verified subtrees (`12` subtrees, kernel weight `431`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S35

open Depth1.CoverCheck

lemma sub_24 : checkTree
    ⟨-1000000, -750000, -500000, 0, 690000, 862500, -1000000, -500000⟩
    (.split 1 (-250000)
      (.prune 1)
      (.split 3 (-750000)
        (.split 2 (776250)
          (.prune 1)
          (.split 0 (-875000) (.prune 1) (.leaf false [(7, 1, 2), (8, 2, 0)])))
        (.split 2 (776250)
          (.prune 1)
          (.split 0 (-875000)
            (.prune 1)
            (.split 1 (-125000)
              (.prune 1)
              (.split 3 (-625000)
                (.leaf false [(8, 2, 0)])
                (.split 2 (819375) (.prune 1) (.leaf false [(8, 2, 0)]))))))))
    = true := by
  decide +kernel

lemma sub_241 : checkTree
    ⟨-875000, -750000, -500000, -250000, 1293750, 1380000, -500000, -250000⟩
    (.split 1 (-375000)
      (.split 3 (-375000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.split 2 (1336875)
          (.leaf false [(4, 2, 1), (8, 0, 2)])
          (.leaf false [(4, 2, 1), (8, 0, 2)])))
      (.split 3 (-375000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.split 2 (1336875)
          (.leaf false [(4, 2, 1), (8, 0, 2)])
          (.split 0 (-812500) (.leaf false [(4, 2, 1), (8, 0, 2)]) (.prune 2)))))
    = true := by
  decide +kernel

lemma sub_254 : checkTree
    ⟨-1000000, -875000, -125000, 0, 1250625, 1293750, -500000, -375000⟩
    (.split 0 (-937500)
      (.split 1 (-62500)
        (.split 3 (-437500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.split 3 (-437500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
      (.leaf false [(4, 2, 1), (8, 0, 2)]))
    = true := by
  decide +kernel

lemma sub_258 : checkTree
    ⟨-1000000, -875000, -125000, 0, 1293750, 1380000, -500000, -375000⟩
    (.split 2 (1336875)
      (.split 0 (-937500)
        (.split 1 (-62500)
          (.leaf false [(4, 2, 1), (8, 0, 2)])
          (.leaf false [(4, 2, 1), (8, 0, 2)]))
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.leaf false [(4, 2, 1), (8, 0, 2)]))
    = true := by
  decide +kernel

lemma sub_282 : checkTree
    ⟨-500000, -250000, -750000, -500000, 1035000, 1121250, -250000, 0⟩
    (.split 0 (-375000)
      (.split 1 (-625000)
        (.split 3 (-125000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.split 3 (-125000)
          (.leaf false [(4, 2, 1), (8, 0, 2)])
          (.leaf false [(4, 2, 1), (8, 0, 2)])))
      (.split 1 (-625000)
        (.split 3 (-125000) (.leaf false [(4, 1, 2)]) (.leaf false [(8, 0, 2)]))
        (.prune 3)))
    = true := by
  decide +kernel

lemma sub_290 : checkTree
    ⟨-500000, 0, -500000, 0, 1035000, 1380000, -500000, 0⟩
    (.split 2 (1207500)
      (.split 0 (-250000)
        (.split 1 (-250000)
          (.split 3 (-250000)
            (.split 2 (1121250)
              (.split 0 (-375000)
                (.split 1 (-375000)
                  (.split 3 (-375000) (.leaf false [(4, 1, 2)]) (.leaf false [(4, 2, 1)]))
                  (.split 3 (-375000)
                    (.split 2 (1078125)
                      (.split 0 (-437500)
                        (.split 1 (-312500) (.prune 3) (.prune 3))
                        (.prune 3))
                      (.split 0 (-437500)
                        (.split 1 (-312500) (.prune 3) (.prune 2))
                        (.prune 2)))
                    (.split 2 (1078125)
                      (.split 0 (-437500)
                        (.split 1 (-312500) (.prune 3) (.prune 3))
                        (.prune 3))
                      (.split 0 (-437500)
                        (.split 1 (-312500) (.prune 3) (.prune 2))
                        (.prune 2)))))
                (.prune 3))
              (.split 0 (-375000)
                (.split 1 (-375000)
                  (.split 3 (-375000) (.leaf false [(4, 1, 2)]) (.leaf false [(4, 2, 1)]))
                  (.prune 2))
                (.prune 2)))
            (.split 2 (1121250)
              (.split 0 (-375000)
                (.split 1 (-375000)
                  (.split 3 (-125000)
                    (.leaf false [(4, 2, 1)])
                    (.leaf false [(4, 2, 1), (8, 0, 2)]))
                  (.split 3 (-125000)
                    (.split 2 (1078125)
                      (.split 0 (-437500)
                        (.split 1 (-312500) (.prune 3) (.prune 3))
                        (.prune 3))
                      (.split 0 (-437500)
                        (.split 1 (-312500) (.prune 3) (.prune 2))
                        (.prune 2)))
                    (.split 2 (1078125)
                      (.split 0 (-437500)
                        (.split 1 (-312500) (.prune 3) (.prune 3))
                        (.prune 3))
                      (.split 0 (-437500)
                        (.split 1 (-312500) (.prune 3) (.prune 2))
                        (.prune 2)))))
                (.prune 3))
              (.split 0 (-375000)
                (.split 1 (-375000)
                  (.split 3 (-125000) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 2, 1)]))
                  (.prune 2))
                (.prune 2))))
          (.prune 3))
        (.prune 2))
      (.prune 2))
    = true := by
  decide +kernel

lemma sub_313 : checkTree
    ⟨-625000, -500000, -250000, -125000, 690000, 776250, 0, 250000⟩
    (.split 3 (125000)
      (.split 2 (733125)
        (.leaf false [(8, 2, 1), (9, 0, 2)])
        (.leaf false [(8, 0, 2), (9, 0, 2)]))
      (.split 2 (733125)
        (.split 0 (-562500)
          (.prune 1)
          (.split 1 (-187500) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)])))
        (.leaf false [(9, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_320 : checkTree
    ⟨-625000, -500000, -250000, 0, 776250, 862500, 250000, 500000⟩
    (.split 1 (-125000)
      (.split 3 (375000)
        (.leaf false [(9, 0, 2)])
        (.split 2 (819375) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)])))
      (.split 3 (375000)
        (.split 2 (819375)
          (.split 0 (-562500)
            (.leaf false [(9, 0, 2)])
            (.split 1 (-62500) (.prune 3) (.prune 3)))
          (.split 0 (-562500)
            (.leaf false [(9, 0, 2)])
            (.split 1 (-62500) (.prune 3) (.prune 3))))
        (.split 2 (819375)
          (.split 0 (-562500)
            (.leaf false [(9, 0, 2)])
            (.split 1 (-62500) (.prune 3) (.prune 3)))
          (.split 0 (-562500)
            (.leaf false [(9, 0, 2)])
            (.split 1 (-62500) (.prune 3) (.prune 3))))))
    = true := by
  decide +kernel

lemma sub_444 : checkTree
    ⟨-1000000, -875000, -250000, -125000, 1293750, 1380000, 0, 125000⟩
    (.split 2 (1336875)
      (.split 0 (-937500)
        (.split 1 (-187500) (.leaf false [(16, 0, 2)]) (.leaf false [(16, 0, 2)]))
        (.split 1 (-187500) (.leaf false [(4, 1, 2)]) (.leaf false [(4, 1, 2)])))
      (.split 0 (-937500)
        (.split 1 (-187500) (.leaf false [(4, 0, 1)]) (.leaf false [(4, 1, 2), (16, 0, 2)]))
        (.split 1 (-187500) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 1, 2)]))))
    = true := by
  decide +kernel

lemma sub_529 : checkTree
    ⟨-1000000, -875000, 0, 250000, 948750, 1035000, -250000, 0⟩
    (.split 1 (125000)
      (.split 3 (-125000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 0, 2), (9, 0, 2)]))
      (.split 3 (-125000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2), (9, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_552 : checkTree
    ⟨-750000, -500000, 500000, 750000, 862500, 1035000, -1000000, -750000⟩
    (.split 2 (948750)
      (.split 0 (-625000)
        (.split 1 (625000) (.leaf false [(8, 2, 1)]) (.leaf false []))
        (.leaf false [(8, 2, 1)]))
      (.split 0 (-625000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))
    = true := by
  decide +kernel

lemma sub_605 : checkTree
    ⟨-750000, -500000, 250000, 500000, 1207500, 1293750, -750000, -500000⟩
    (.split 0 (-625000)
      (.split 1 (375000)
        (.split 3 (-625000)
          (.leaf false [(4, 0, 2), (8, 0, 2)])
          (.leaf false [(4, 0, 2), (8, 0, 2)]))
        (.split 3 (-625000)
          (.leaf false [(4, 0, 2), (8, 0, 2)])
          (.leaf false [(4, 0, 2), (8, 0, 2)])))
      (.split 1 (375000)
        (.prune 2)
        (.split 3 (-625000) (.leaf false [(4, 0, 2), (8, 0, 2)]) (.leaf false [(4, 0, 2)]))))
    = true := by
  decide +kernel

end Depth1.Cover.S35
end
