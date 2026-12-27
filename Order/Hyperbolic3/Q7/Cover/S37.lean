/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S37`

Verified subtrees (`12` subtrees, kernel weight `431`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S37

open Depth1.CoverCheck

lemma sub_159 : checkTree
    ⟨-750000, -500000, -250000, 0, 1035000, 1121250, -1000000, -750000⟩
    (.split 0 (-625000)
      (.split 1 (-125000)
        (.leaf false [(14, 0, 2), (24, 1, 2)])
        (.leaf false [(8, 2, 0), (14, 0, 2), (24, 1, 2)]))
      (.split 1 (-125000)
        (.leaf false [(5, 2, 1), (14, 0, 2)])
        (.split 3 (-875000)
          (.split 2 (1078125)
            (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3)))
            (.split 0 (-562500) (.leaf false []) (.prune 2)))
          (.split 2 (1078125)
            (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3)))
            (.split 0 (-562500) (.leaf false []) (.prune 2))))))
    = true := by
  decide +kernel

lemma sub_247 : checkTree
    ⟨-1000000, -875000, -375000, -250000, 1293750, 1380000, -125000, 0⟩
    (.split 2 (1336875)
      (.split 0 (-937500) (.leaf true [(3, 1, 2)]) (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 0 (-937500)
        (.split 1 (-312500) (.leaf true [(3, 1, 2)]) (.leaf true [(3, 1, 2)]))
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_303 : checkTree
    ⟨-750000, -500000, -750000, -500000, 862500, 1035000, 500000, 750000⟩
    (.split 2 (948750)
      (.split 0 (-625000)
        (.split 1 (-625000)
          (.split 3 (625000)
            (.split 2 (905625) (.prune 1) (.split 0 (-687500) (.prune 1) (.leaf true [])))
            (.leaf true []))
          (.split 3 (625000)
            (.split 2 (905625)
              (.split 0 (-687500) (.prune 1) (.leaf false [(9, 0, 2)]))
              (.leaf false [(9, 0, 2)]))
            (.split 2 (905625) (.leaf false [(9, 2, 1)]) (.leaf true []))))
        (.split 1 (-625000)
          (.split 3 (625000)
            (.split 2 (905625) (.leaf false [(9, 1, 2)]) (.leaf true []))
            (.leaf true []))
          (.split 3 (625000)
            (.split 2 (905625) (.leaf false [(9, 1, 2)]) (.leaf false [(9, 0, 2)]))
            (.leaf true []))))
      (.split 0 (-625000)
        (.split 1 (-625000)
          (.split 3 (625000) (.leaf true []) (.leaf true []))
          (.split 3 (625000) (.leaf true []) (.leaf true [])))
        (.split 1 (-625000)
          (.split 3 (625000) (.leaf true []) (.leaf true []))
          (.split 3 (625000) (.leaf true []) (.leaf true [])))))
    = true := by
  decide +kernel

lemma sub_326 : checkTree
    ⟨-1000000, -875000, -250000, 0, 862500, 948750, 0, 250000⟩
    (.split 1 (-125000)
      (.split 3 (125000)
        (.leaf false [(8, 0, 2), (9, 0, 2)])
        (.leaf false [(9, 0, 2), (138, 1, 2)]))
      (.split 3 (125000)
        (.leaf false [(8, 0, 2), (9, 0, 2)])
        (.leaf false [(9, 0, 2), (138, 1, 2)])))
    = true := by
  decide +kernel

lemma sub_453 : checkTree
    ⟨-1000000, -875000, -125000, 0, 1293750, 1380000, 250000, 500000⟩
    (.split 3 (375000)
      (.split 2 (1336875)
        (.split 0 (-937500)
          (.split 1 (-62500) (.leaf false [(16, 0, 2)]) (.leaf false [(16, 0, 2)]))
          (.leaf false [(2, 2, 0)]))
        (.leaf false [(2, 2, 0), (16, 0, 2)]))
      (.leaf false [(2, 2, 1)]))
    = true := by
  decide +kernel

lemma sub_454 : checkTree
    ⟨-875000, -750000, -250000, 0, 1293750, 1380000, 250000, 500000⟩
    (.split 1 (-125000)
      (.split 3 (375000) (.leaf false [(2, 2, 0)]) (.leaf false [(2, 2, 0)]))
      (.split 3 (375000)
        (.leaf false [(2, 2, 0)])
        (.split 2 (1336875) (.leaf false [(2, 2, 0)]) (.prune 2))))
    = true := by
  decide +kernel

lemma sub_490 : checkTree
    ⟨-500000, 0, -500000, 0, 1035000, 1380000, 500000, 1000000⟩
    (.split 2 (1207500)
      (.split 0 (-250000)
        (.split 1 (-250000)
          (.split 3 (750000)
            (.split 2 (1121250)
              (.split 0 (-375000)
                (.split 1 (-375000)
                  (.leaf false [(9, 1, 2)])
                  (.split 3 (625000)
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
                (.split 1 (-375000) (.leaf false [(2, 2, 0)]) (.prune 2))
                (.prune 2)))
            (.split 2 (1121250)
              (.split 0 (-375000)
                (.split 1 (-375000)
                  (.leaf false [(2, 2, 0)])
                  (.split 3 (875000)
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
                (.split 1 (-375000) (.leaf false [(2, 2, 0)]) (.prune 2))
                (.prune 2))))
          (.prune 3))
        (.prune 2))
      (.prune 2))
    = true := by
  decide +kernel

lemma sub_533 : checkTree
    ⟨-1000000, -750000, 250000, 500000, 862500, 948750, -250000, 0⟩
    (.split 0 (-875000)
      (.split 1 (375000)
        (.split 3 (-125000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 0, 2), (9, 0, 2)]))
        (.prune 1))
      (.split 1 (375000)
        (.split 3 (-125000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2), (9, 0, 2)]))
        (.split 3 (-125000) (.leaf false [(8, 0, 2)]) (.leaf false [(9, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_561 : checkTree
    ⟨-750000, -500000, 500000, 750000, 948750, 1035000, -500000, -250000⟩
    (.split 0 (-625000)
      (.split 1 (625000)
        (.split 3 (-375000) (.leaf false [(8, 0, 2)]) (.leaf false [(4, 0, 2), (8, 0, 2)]))
        (.leaf false [(4, 0, 2), (8, 2, 1)]))
      (.split 1 (625000)
        (.split 3 (-375000)
          (.leaf false [(4, 0, 2), (8, 0, 2)])
          (.leaf false [(4, 0, 2), (8, 0, 2)]))
        (.leaf false [(4, 0, 2), (8, 2, 1)])))
    = true := by
  decide +kernel

lemma sub_577 : checkTree
    ⟨-750000, -625000, 0, 250000, 1035000, 1121250, -750000, -500000⟩
    (.split 1 (125000)
      (.split 3 (-625000) (.leaf false [(8, 0, 2)]) (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 3 (-625000) (.leaf false [(8, 0, 2)]) (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_579 : checkTree
    ⟨-750000, -500000, 0, 250000, 1121250, 1207500, -750000, -500000⟩
    (.split 0 (-625000)
      (.split 1 (125000)
        (.split 3 (-625000)
          (.leaf false [(4, 2, 1), (8, 0, 2)])
          (.leaf false [(4, 2, 1), (8, 0, 2)]))
        (.split 3 (-625000)
          (.leaf false [(4, 2, 1), (8, 0, 2)])
          (.leaf false [(4, 2, 1), (8, 0, 2)])))
      (.split 1 (125000)
        (.prune 2)
        (.split 3 (-625000)
          (.leaf false [(4, 0, 2), (8, 0, 2)])
          (.leaf false [(4, 0, 2), (8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_630 : checkTree
    ⟨-1000000, -750000, 250000, 500000, 1121250, 1207500, -250000, 0⟩
    (.split 0 (-875000)
      (.split 1 (375000)
        (.split 3 (-125000) (.leaf false [(4, 0, 2), (8, 0, 2)]) (.leaf false [(4, 1, 2)]))
        (.split 3 (-125000) (.leaf false [(4, 0, 2), (8, 0, 2)]) (.leaf false [(4, 1, 2)])))
      (.split 1 (375000)
        (.split 3 (-125000) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 1, 2)]))
        (.split 3 (-125000) (.leaf false [(4, 2, 1)]) (.leaf false []))))
    = true := by
  decide +kernel

end Depth1.Cover.S37
end
