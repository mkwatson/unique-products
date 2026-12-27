/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S20`

Verified subtrees (`23` subtrees, kernel weight `428`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S20

open Depth1.CoverCheck

lemma sub_2 : checkTree
    ⟨-500000, 0, -1000000, 0, 345000, 690000, -1000000, 0⟩
    (.split 1 (-500000)
      (.split 3 (-500000)
        (.split 2 (517500) (.prune 1) (.split 0 (-250000) (.prune 1) (.prune 1)))
        (.split 2 (517500) (.prune 1) (.split 0 (-250000) (.prune 1) (.prune 1))))
      (.split 3 (-500000)
        (.split 2 (517500)
          (.split 0 (-250000) (.split 1 (-250000) (.prune 1) (.prune 3)) (.prune 3))
          (.split 0 (-250000)
            (.split 1 (-250000)
              (.split 3 (-750000)
                (.split 2 (603750)
                  (.split 0 (-375000) (.prune 1) (.prune 3))
                  (.split 0 (-375000)
                    (.split 1 (-375000)
                      (.prune 1)
                      (.split 3 (-875000)
                        (.split 2 (646875)
                          (.prune 1)
                          (.split 0 (-437500) (.prune 1) (.prune 3)))
                        (.split 2 (646875)
                          (.prune 1)
                          (.split 0 (-437500) (.prune 1) (.prune 3)))))
                    (.prune 3)))
                (.split 2 (603750)
                  (.split 0 (-375000) (.prune 1) (.prune 3))
                  (.split 0 (-375000)
                    (.split 1 (-375000)
                      (.prune 1)
                      (.split 3 (-625000)
                        (.split 2 (646875)
                          (.prune 1)
                          (.split 0 (-437500) (.prune 1) (.prune 3)))
                        (.split 2 (646875)
                          (.prune 1)
                          (.split 0 (-437500) (.prune 1) (.prune 3)))))
                    (.prune 3))))
              (.prune 3))
            (.prune 3)))
        (.split 2 (517500)
          (.split 0 (-250000) (.split 1 (-250000) (.prune 1) (.prune 3)) (.prune 3))
          (.split 0 (-250000)
            (.split 1 (-250000)
              (.split 3 (-250000)
                (.split 2 (603750)
                  (.split 0 (-375000) (.prune 1) (.prune 3))
                  (.split 0 (-375000)
                    (.split 1 (-375000)
                      (.prune 1)
                      (.split 3 (-375000)
                        (.split 2 (646875)
                          (.prune 1)
                          (.split 0 (-437500) (.prune 1) (.prune 3)))
                        (.split 2 (646875)
                          (.prune 1)
                          (.split 0 (-437500) (.prune 1) (.prune 3)))))
                    (.prune 3)))
                (.split 2 (603750)
                  (.split 0 (-375000) (.prune 1) (.prune 3))
                  (.split 0 (-375000)
                    (.split 1 (-375000)
                      (.prune 1)
                      (.split 3 (-125000)
                        (.split 2 (646875)
                          (.prune 1)
                          (.split 0 (-437500) (.prune 1) (.prune 3)))
                        (.split 2 (646875)
                          (.prune 1)
                          (.split 0 (-437500) (.prune 1) (.prune 3)))))
                    (.prune 3))))
              (.prune 3))
            (.prune 3)))))
    = true := by
  decide +kernel

lemma sub_7 : checkTree
    ⟨-1000000, 0, 0, 1000000, 0, 690000, 0, 1000000⟩
    (.split 2 (345000)
      (.split 0 (-500000) (.prune 1) (.split 1 (500000) (.prune 3) (.prune 1)))
      (.split 0 (-500000)
        (.split 1 (500000)
          (.split 3 (500000)
            (.split 2 (517500)
              (.prune 1)
              (.split 0 (-750000)
                (.prune 1)
                (.split 1 (250000)
                  (.split 3 (250000)
                    (.split 2 (603750)
                      (.prune 1)
                      (.split 0 (-625000)
                        (.prune 1)
                        (.split 1 (125000) (.prune 1) (.prune 1))))
                    (.split 2 (603750)
                      (.prune 1)
                      (.split 0 (-625000)
                        (.prune 1)
                        (.split 1 (125000) (.prune 1) (.prune 1)))))
                  (.prune 1))))
            (.split 2 (517500)
              (.prune 1)
              (.split 0 (-750000)
                (.prune 1)
                (.split 1 (250000)
                  (.split 3 (750000)
                    (.split 2 (603750)
                      (.prune 1)
                      (.split 0 (-625000)
                        (.prune 1)
                        (.split 1 (125000) (.prune 1) (.prune 1))))
                    (.split 2 (603750)
                      (.prune 1)
                      (.split 0 (-625000)
                        (.prune 1)
                        (.split 1 (125000) (.prune 1) (.prune 1)))))
                  (.prune 1)))))
          (.prune 1))
        (.split 1 (500000)
          (.prune 3)
          (.split 3 (500000)
            (.split 2 (517500) (.prune 1) (.split 0 (-250000) (.prune 1) (.prune 1)))
            (.split 2 (517500) (.prune 1) (.split 0 (-250000) (.prune 1) (.prune 1)))))))
    = true := by
  decide +kernel

lemma sub_8 : checkTree
    ⟨0, 1000000, -1000000, 1000000, 0, 690000, -1000000, 1000000⟩
    (.split 1 (0) (.prune 3) (.prune 3))
    = true := by
  decide +kernel

lemma sub_15 : checkTree
    ⟨-1000000, -750000, -1000000, -750000, 862500, 1035000, -500000, 0⟩
    (.prune 0)
    = true := by
  decide +kernel

lemma sub_136 : checkTree
    ⟨-1000000, -875000, -750000, -500000, 1293750, 1380000, -250000, 0⟩
    (.split 1 (-625000) (.prune 0) (.prune 0))
    = true := by
  decide +kernel

lemma sub_144 : checkTree
    ⟨-750000, -625000, -750000, -500000, 1207500, 1293750, -250000, 0⟩
    (.split 1 (-625000)
      (.split 3 (-125000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 3 (-125000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_292 : checkTree
    ⟨-1000000, -750000, -1000000, -750000, 862500, 1035000, 0, 500000⟩
    (.prune 0)
    = true := by
  decide +kernel

lemma sub_304 : checkTree
    ⟨-750000, -500000, -750000, -500000, 862500, 1035000, 750000, 1000000⟩
    (.split 2 (948750)
      (.split 0 (-625000)
        (.split 1 (-625000)
          (.split 3 (875000) (.leaf true []) (.leaf true []))
          (.split 3 (875000) (.leaf true []) (.leaf true [])))
        (.split 1 (-625000)
          (.leaf true [])
          (.split 3 (875000) (.leaf true []) (.leaf true []))))
      (.split 0 (-625000) (.leaf true [(7, 2, 0)]) (.leaf true [])))
    = true := by
  decide +kernel

lemma sub_368 : checkTree
    ⟨-750000, -500000, -500000, -250000, 862500, 1035000, 750000, 1000000⟩
    (.split 2 (948750)
      (.split 0 (-625000)
        (.split 1 (-375000)
          (.split 3 (875000) (.leaf false [(9, 0, 1)]) (.leaf true []))
          (.leaf false [(9, 1, 2)]))
        (.split 1 (-375000) (.leaf false [(9, 1, 2)]) (.leaf false [(9, 1, 2)])))
      (.split 0 (-625000)
        (.split 1 (-375000) (.leaf false [(9, 0, 1)]) (.leaf false [(9, 1, 2)]))
        (.split 1 (-375000) (.leaf true [(14, 1, 2)]) (.leaf false [(2, 2, 0)]))))
    = true := by
  decide +kernel

lemma sub_385 : checkTree
    ⟨-500000, -250000, -250000, 0, 690000, 862500, 500000, 1000000⟩
    (.prune 3)
    = true := by
  decide +kernel

lemma sub_396 : checkTree
    ⟨-1000000, -750000, -1000000, -750000, 1207500, 1380000, 0, 500000⟩
    (.prune 0)
    = true := by
  decide +kernel

lemma sub_421 : checkTree
    ⟨-1000000, -875000, -250000, -125000, 1121250, 1207500, 250000, 500000⟩
    (.split 3 (375000)
      (.split 2 (1164375)
        (.leaf false [(9, 0, 2), (16, 2, 1)])
        (.leaf false [(9, 0, 2), (16, 2, 1), (29, 0, 2)]))
      (.leaf false [(9, 0, 2), (16, 2, 1)]))
    = true := by
  decide +kernel

lemma sub_511 : checkTree
    ⟨-750000, -500000, 250000, 500000, 948750, 1035000, -750000, -500000⟩
    (.split 0 (-625000)
      (.split 1 (375000)
        (.split 3 (-625000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
        (.split 3 (-625000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))
      (.split 1 (375000)
        (.split 3 (-625000)
          (.leaf false [(4, 0, 2), (8, 0, 2)])
          (.leaf false [(4, 0, 2), (8, 0, 2)]))
        (.leaf false [(4, 2, 1), (8, 2, 1)])))
    = true := by
  decide +kernel

lemma sub_558 : checkTree
    ⟨-1000000, -750000, 500000, 750000, 862500, 1035000, -250000, 0⟩
    (.split 2 (948750)
      (.split 0 (-875000)
        (.prune 1)
        (.split 1 (625000)
          (.split 3 (-125000) (.leaf false [(8, 0, 2)]) (.leaf false [(9, 0, 2)]))
          (.prune 1)))
      (.split 0 (-875000)
        (.split 1 (625000) (.prune 0) (.prune 0))
        (.split 1 (625000)
          (.split 3 (-125000) (.leaf false [(8, 0, 2)]) (.leaf false [(9, 0, 2)]))
          (.split 3 (-125000) (.leaf false []) (.leaf false [(9, 0, 2)])))))
    = true := by
  decide +kernel

lemma sub_565 : checkTree
    ⟨-500000, 0, 0, 1000000, 690000, 1035000, -1000000, 0⟩
    (.split 1 (500000)
      (.prune 3)
      (.split 3 (-500000)
        (.split 2 (862500)
          (.split 0 (-250000) (.split 1 (750000) (.prune 3) (.prune 1)) (.prune 3))
          (.split 0 (-250000) (.split 1 (750000) (.prune 3) (.prune 3)) (.prune 3)))
        (.split 2 (862500)
          (.split 0 (-250000) (.split 1 (750000) (.prune 3) (.prune 1)) (.prune 3))
          (.split 0 (-250000) (.split 1 (750000) (.prune 3) (.prune 3)) (.prune 3)))))
    = true := by
  decide +kernel

lemma sub_573 : checkTree
    ⟨-1000000, -750000, 250000, 500000, 1035000, 1121250, -750000, -500000⟩
    (.split 0 (-875000)
      (.split 1 (375000)
        (.split 3 (-625000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
        (.split 3 (-625000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))
      (.split 1 (375000)
        (.split 3 (-625000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
        (.split 3 (-625000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))))
    = true := by
  decide +kernel

lemma sub_591 : checkTree
    ⟨-1000000, -875000, 0, 250000, 1293750, 1380000, -750000, -500000⟩
    (.split 1 (125000)
      (.split 3 (-625000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 3 (-625000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.split 2 (1336875)
          (.split 0 (-937500)
            (.split 1 (187500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
            (.leaf false [(4, 2, 1), (8, 0, 2)]))
          (.leaf false [(4, 2, 1), (8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_653 : checkTree
    ⟨-1000000, -875000, 0, 125000, 1293750, 1336875, -375000, -250000⟩
    (.split 0 (-937500)
      (.split 1 (62500)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 0, 2), (8, 0, 2)]))
      (.split 1 (62500)
        (.leaf false [(4, 0, 2), (8, 0, 2)])
        (.leaf false [(4, 0, 2), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_680 : checkTree
    ⟨-1000000, -750000, 500000, 750000, 1035000, 1207500, -1000000, -750000⟩
    (.split 2 (1121250)
      (.split 0 (-875000)
        (.split 1 (625000) (.prune 0) (.prune 0))
        (.split 1 (625000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))
      (.split 0 (-875000)
        (.split 1 (625000) (.prune 0) (.prune 0))
        (.split 1 (625000)
          (.split 3 (-875000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 2, 1)]))
          (.leaf false [(8, 2, 1)]))))
    = true := by
  decide +kernel

lemma sub_693 : checkTree
    ⟨-1000000, -750000, 750000, 1000000, 1207500, 1380000, -1000000, -500000⟩
    (.prune 0)
    = true := by
  decide +kernel

lemma sub_717 : checkTree
    ⟨-750000, -500000, 500000, 750000, 1207500, 1380000, -250000, 0⟩
    (.split 2 (1293750)
      (.split 0 (-625000)
        (.split 1 (625000)
          (.split 3 (-125000) (.leaf false [(4, 1, 2)]) (.leaf false []))
          (.leaf false [(4, 1, 2)]))
        (.split 1 (625000) (.leaf false []) (.leaf false [])))
      (.split 0 (-625000)
        (.split 1 (625000)
          (.split 3 (-125000)
            (.split 2 (1336875) (.leaf false [(4, 1, 2)]) (.leaf false [(4, 1, 2)]))
            (.leaf false []))
          (.split 3 (-125000) (.leaf false [(4, 1, 2)]) (.leaf false [])))
        (.split 1 (625000) (.prune 2) (.leaf false []))))
    = true := by
  decide +kernel

lemma sub_808 : checkTree
    ⟨-1000000, -750000, 500000, 1000000, 1035000, 1207500, 500000, 1000000⟩
    (.split 1 (750000)
      (.split 3 (750000)
        (.split 2 (1121250)
          (.split 0 (-875000)
            (.split 1 (625000) (.prune 0) (.prune 0))
            (.split 1 (625000)
              (.leaf false [(9, 1, 2), (17, 2, 0)])
              (.leaf false [(9, 1, 2), (17, 2, 0)])))
          (.split 0 (-875000)
            (.split 1 (625000) (.prune 0) (.prune 0))
            (.split 1 (625000) (.leaf false [(17, 2, 0)]) (.leaf false [(17, 2, 0)]))))
        (.split 2 (1121250)
          (.leaf false [(6, 2, 0), (17, 0, 2)])
          (.split 0 (-875000) (.leaf false [(6, 2, 0)]) (.leaf false [(6, 2, 0)]))))
      (.prune 0))
    = true := by
  decide +kernel

lemma sub_813 : checkTree
    ⟨-500000, 0, 0, 1000000, 1035000, 1380000, 0, 1000000⟩
    (.split 1 (500000)
      (.prune 3)
      (.split 3 (500000)
        (.split 2 (1207500)
          (.split 0 (-250000) (.split 1 (750000) (.prune 3) (.prune 3)) (.prune 3))
          (.split 0 (-250000) (.split 1 (750000) (.prune 3) (.prune 3)) (.prune 3)))
        (.split 2 (1207500)
          (.split 0 (-250000) (.split 1 (750000) (.prune 3) (.prune 3)) (.prune 3))
          (.split 0 (-250000) (.split 1 (750000) (.prune 3) (.prune 3)) (.prune 3)))))
    = true := by
  decide +kernel

end Depth1.Cover.S20
end
