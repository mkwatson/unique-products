/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S21`

Verified subtrees (`23` subtrees, kernel weight `428`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S21

open Depth1.CoverCheck

lemma sub_0 : checkTree
    ⟨-1000000, 0, -1000000, 0, 0, 345000, -1000000, 0⟩
    (.split 0 (-500000)
      (.prune 1)
      (.split 1 (-500000)
        (.prune 1)
        (.split 3 (-500000)
          (.split 2 (172500)
            (.split 0 (-250000) (.prune 1) (.prune 3))
            (.split 0 (-250000) (.prune 1) (.prune 3)))
          (.split 2 (172500)
            (.split 0 (-250000) (.prune 1) (.prune 3))
            (.split 0 (-250000) (.prune 1) (.prune 3))))))
    = true := by
  decide +kernel

lemma sub_1 : checkTree
    ⟨-1000000, -500000, -1000000, 0, 345000, 690000, -1000000, 0⟩
    (.split 1 (-500000)
      (.prune 1)
      (.split 3 (-500000)
        (.split 2 (517500)
          (.prune 1)
          (.split 0 (-750000)
            (.prune 1)
            (.split 1 (-250000)
              (.prune 1)
              (.split 3 (-750000)
                (.split 2 (603750)
                  (.prune 1)
                  (.split 0 (-625000) (.prune 1) (.split 1 (-125000) (.prune 1) (.prune 1))))
                (.split 2 (603750)
                  (.prune 1)
                  (.split 0 (-625000) (.prune 1) (.split 1 (-125000) (.prune 1) (.prune 1))))))))
        (.split 2 (517500)
          (.prune 1)
          (.split 0 (-750000)
            (.prune 1)
            (.split 1 (-250000)
              (.prune 1)
              (.split 3 (-250000)
                (.split 2 (603750)
                  (.prune 1)
                  (.split 0 (-625000) (.prune 1) (.split 1 (-125000) (.prune 1) (.prune 1))))
                (.split 2 (603750)
                  (.prune 1)
                  (.split 0 (-625000) (.prune 1) (.split 1 (-125000) (.prune 1) (.prune 1))))))))))
    = true := by
  decide +kernel

lemma sub_5 : checkTree
    ⟨-500000, 0, -1000000, 0, 345000, 690000, 0, 1000000⟩
    (.split 1 (-500000)
      (.split 3 (500000)
        (.split 2 (517500) (.prune 1) (.split 0 (-250000) (.prune 1) (.prune 1)))
        (.split 2 (517500) (.prune 1) (.split 0 (-250000) (.prune 1) (.prune 1))))
      (.split 3 (500000)
        (.split 2 (517500)
          (.split 0 (-250000) (.split 1 (-250000) (.prune 1) (.prune 3)) (.prune 3))
          (.split 0 (-250000)
            (.split 1 (-250000)
              (.split 3 (250000)
                (.split 2 (603750)
                  (.split 0 (-375000) (.prune 1) (.prune 3))
                  (.split 0 (-375000)
                    (.split 1 (-375000)
                      (.prune 1)
                      (.split 3 (125000)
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
                      (.split 3 (375000)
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
              (.split 3 (750000)
                (.split 2 (603750)
                  (.split 0 (-375000) (.prune 1) (.prune 3))
                  (.split 0 (-375000)
                    (.split 1 (-375000)
                      (.prune 1)
                      (.split 3 (625000)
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
                      (.split 3 (875000)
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

lemma sub_102 : checkTree
    ⟨-500000, 0, -1000000, -500000, 690000, 1035000, -1000000, -500000⟩
    (.split 2 (862500)
      (.split 0 (-250000)
        (.split 1 (-750000)
          (.prune 1)
          (.split 3 (-750000)
            (.split 2 (776250)
              (.split 0 (-375000) (.prune 1) (.split 1 (-625000) (.prune 1) (.prune 3)))
              (.split 0 (-375000)
                (.split 1 (-625000) (.leaf true []) (.leaf true []))
                (.split 1 (-625000) (.leaf true []) (.prune 3))))
            (.split 2 (776250)
              (.split 0 (-375000) (.prune 1) (.split 1 (-625000) (.prune 1) (.prune 3)))
              (.split 0 (-375000)
                (.split 1 (-625000)
                  (.split 3 (-625000) (.leaf false []) (.leaf false []))
                  (.leaf false []))
                (.split 1 (-625000) (.leaf true []) (.prune 3))))))
        (.split 1 (-750000)
          (.split 3 (-750000)
            (.split 2 (776250) (.prune 1) (.leaf true []))
            (.split 2 (776250) (.prune 1) (.leaf true [])))
          (.prune 3)))
      (.split 0 (-250000)
        (.split 1 (-750000)
          (.split 3 (-750000)
            (.leaf true [])
            (.split 2 (948750)
              (.split 0 (-375000) (.leaf true []) (.leaf true []))
              (.leaf true [])))
          (.split 3 (-750000)
            (.split 2 (948750)
              (.split 0 (-375000)
                (.split 1 (-625000) (.leaf true []) (.leaf false [(7, 1, 2)]))
                (.leaf false [(7, 1, 2)]))
              (.split 0 (-375000)
                (.split 1 (-625000) (.leaf true []) (.leaf false []))
                (.leaf false [])))
            (.split 2 (948750)
              (.split 0 (-375000)
                (.split 1 (-625000) (.leaf false [(7, 1, 2)]) (.leaf false []))
                (.leaf true [(6, 1, 0)]))
              (.split 0 (-375000)
                (.leaf true [(6, 1, 0)])
                (.leaf true [(2, 1, 2), (6, 1, 0)])))))
        (.split 1 (-750000) (.split 3 (-750000) (.leaf true []) (.leaf true [])) (.prune 3))))
    = true := by
  decide +kernel

lemma sub_116 : checkTree
    ⟨-1000000, -750000, -1000000, -750000, 1035000, 1207500, -500000, 0⟩
    (.prune 0)
    = true := by
  decide +kernel

lemma sub_119 : checkTree
    ⟨-1000000, -875000, -750000, -500000, 1121250, 1207500, -250000, 0⟩
    (.split 1 (-625000) (.prune 0) (.prune 0))
    = true := by
  decide +kernel

lemma sub_186 : checkTree
    ⟨-1000000, -875000, -500000, -375000, 1035000, 1121250, -250000, 0⟩
    (.split 3 (-125000)
      (.leaf true [(6, 1, 2)])
      (.split 2 (1078125)
        (.split 0 (-937500)
          (.leaf false [(8, 2, 1)])
          (.split 1 (-437500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 1)])))
        (.split 0 (-937500)
          (.leaf true [(6, 1, 2)])
          (.split 1 (-437500)
            (.split 3 (-62500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 0, 2)]))
            (.split 3 (-62500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))))))
    = true := by
  decide +kernel

lemma sub_197 : checkTree
    ⟨-875000, -750000, -500000, -375000, 1121250, 1207500, -250000, 0⟩
    (.split 3 (-125000)
      (.split 2 (1164375)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 2 (1164375)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_217 : checkTree
    ⟨-1000000, -875000, -250000, -125000, 1121250, 1207500, -125000, 0⟩
    (.leaf false [(4, 2, 1), (8, 0, 2), (16, 0, 2)])
    = true := by
  decide +kernel

lemma sub_298 : checkTree
    ⟨-750000, -500000, -750000, -500000, 862500, 948750, 250000, 500000⟩
    (.split 0 (-625000)
      (.split 1 (-625000)
        (.split 3 (375000)
          (.split 2 (905625) (.prune 1) (.leaf false [(9, 0, 2)]))
          (.split 2 (905625) (.prune 1) (.leaf false [(9, 0, 2)])))
        (.split 3 (375000)
          (.leaf false [(9, 0, 2)])
          (.split 2 (905625)
            (.split 0 (-687500) (.prune 1) (.leaf false [(9, 0, 2)]))
            (.leaf false [(9, 0, 2)]))))
      (.split 1 (-625000)
        (.split 3 (375000)
          (.leaf false [(9, 0, 2)])
          (.split 2 (905625) (.leaf false [(9, 1, 2)]) (.leaf false [(9, 0, 2)])))
        (.split 3 (375000) (.leaf true [(7, 1, 2)]) (.leaf false [(9, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_354 : checkTree
    ⟨-750000, -625000, -250000, -125000, 776250, 862500, 500000, 750000⟩
    (.split 3 (625000)
      (.split 2 (819375)
        (.split 0 (-687500) (.prune 1) (.leaf false [(9, 0, 2)]))
        (.leaf false [(9, 0, 2)]))
      (.split 2 (819375)
        (.split 0 (-687500) (.prune 1) (.leaf false [(9, 1, 2)]))
        (.split 0 (-687500) (.leaf false [(9, 1, 2)]) (.leaf false [(9, 1, 2)]))))
    = true := by
  decide +kernel

lemma sub_381 : checkTree
    ⟨-500000, -250000, -250000, 0, 690000, 862500, 0, 500000⟩
    (.prune 3)
    = true := by
  decide +kernel

lemma sub_386 : checkTree
    ⟨-250000, 0, -500000, 0, 690000, 862500, 500000, 1000000⟩
    (.prune 3)
    = true := by
  decide +kernel

lemma sub_401 : checkTree
    ⟨-750000, -500000, -750000, -500000, 1293750, 1380000, 0, 250000⟩
    (.split 0 (-625000)
      (.split 1 (-625000)
        (.split 3 (125000) (.leaf true [(3, 2, 0)]) (.leaf false [(8, 0, 1)]))
        (.split 3 (125000) (.leaf false [(4, 2, 1), (8, 0, 2)]) (.leaf false [])))
      (.split 1 (-625000)
        (.split 3 (125000) (.leaf true [(3, 2, 0)]) (.leaf false []))
        (.prune 2)))
    = true := by
  decide +kernel

lemma sub_452 : checkTree
    ⟨-1000000, -875000, -250000, -125000, 1293750, 1380000, 250000, 500000⟩
    (.split 3 (375000)
      (.split 2 (1336875)
        (.split 0 (-937500)
          (.split 1 (-187500) (.leaf false [(16, 2, 1)]) (.leaf false [(16, 2, 1)]))
          (.leaf false [(16, 0, 2)]))
        (.split 0 (-937500)
          (.split 1 (-187500) (.leaf false [(16, 0, 2)]) (.leaf false [(16, 0, 2)]))
          (.leaf false [])))
      (.split 2 (1336875)
        (.leaf false [(2, 2, 0)])
        (.split 0 (-937500) (.leaf false [(2, 2, 0)]) (.leaf false [(2, 2, 0)]))))
    = true := by
  decide +kernel

lemma sub_559 : checkTree
    ⟨-1000000, -750000, 750000, 1000000, 862500, 1035000, -500000, 0⟩
    (.prune 0)
    = true := by
  decide +kernel

lemma sub_594 : checkTree
    ⟨-1000000, -750000, 250000, 500000, 1293750, 1380000, -1000000, -750000⟩
    (.split 0 (-875000)
      (.split 1 (375000)
        (.split 3 (-875000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.split 3 (-875000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
      (.split 1 (375000)
        (.split 3 (-875000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.split 3 (-875000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_654 : checkTree
    ⟨-1000000, -875000, 0, 125000, 1336875, 1380000, -375000, -250000⟩
    (.split 0 (-937500)
      (.split 1 (62500)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 0, 2), (8, 0, 2)]))
      (.split 1 (62500)
        (.leaf false [(4, 0, 2), (8, 0, 2)])
        (.leaf false [(4, 0, 2), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_690 : checkTree
    ⟨-1000000, -875000, 500000, 750000, 1293750, 1380000, -750000, -500000⟩
    (.split 1 (625000) (.prune 0) (.prune 0))
    = true := by
  decide +kernel

lemma sub_704 : checkTree
    ⟨-1000000, -750000, 750000, 1000000, 1035000, 1207500, -500000, 0⟩
    (.prune 0)
    = true := by
  decide +kernel

lemma sub_719 : checkTree
    ⟨-500000, 0, 0, 1000000, 1035000, 1380000, -1000000, 0⟩
    (.split 1 (500000)
      (.prune 3)
      (.split 3 (-500000)
        (.split 2 (1207500)
          (.split 0 (-250000) (.split 1 (750000) (.prune 3) (.prune 3)) (.prune 3))
          (.split 0 (-250000) (.split 1 (750000) (.prune 3) (.prune 3)) (.prune 3)))
        (.split 2 (1207500)
          (.split 0 (-250000) (.split 1 (750000) (.prune 3) (.prune 3)) (.prune 3))
          (.split 0 (-250000) (.split 1 (750000) (.prune 3) (.prune 3)) (.prune 3)))))
    = true := by
  decide +kernel

lemma sub_750 : checkTree
    ⟨-1000000, -750000, 250000, 500000, 862500, 948750, 500000, 750000⟩
    (.split 0 (-875000)
      (.split 1 (375000)
        (.split 3 (625000)
          (.split 2 (905625)
            (.prune 1)
            (.split 0 (-937500) (.prune 1) (.leaf false [(9, 0, 1)])))
          (.leaf false [(9, 1, 2)]))
        (.prune 1))
      (.split 1 (375000)
        (.split 3 (625000)
          (.split 2 (905625)
            (.split 0 (-812500) (.prune 1) (.leaf false [(9, 1, 2)]))
            (.leaf false [(9, 1, 2)]))
          (.leaf false [(9, 1, 2)]))
        (.split 3 (625000)
          (.split 2 (905625) (.prune 1) (.leaf false [(9, 1, 2)]))
          (.leaf false []))))
    = true := by
  decide +kernel

lemma sub_752 : checkTree
    ⟨-1000000, -750000, 250000, 500000, 862500, 1035000, 750000, 1000000⟩
    (.split 2 (948750)
      (.split 0 (-875000)
        (.leaf false [(6, 2, 0), (17, 2, 0), (50, 0, 2)])
        (.leaf false [(6, 2, 0), (17, 2, 0)]))
      (.leaf false [(6, 2, 0), (17, 2, 0)]))
    = true := by
  decide +kernel

end Depth1.Cover.S21
end
