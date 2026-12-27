/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S22`

Verified subtrees (`23` subtrees, kernel weight `428`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S22

open Depth1.CoverCheck

lemma sub_3 : checkTree
    ⟨-1000000, 0, -1000000, 0, 0, 345000, 0, 1000000⟩
    (.split 0 (-500000)
      (.prune 1)
      (.split 1 (-500000)
        (.prune 1)
        (.split 3 (500000)
          (.split 2 (172500)
            (.split 0 (-250000) (.prune 1) (.prune 3))
            (.split 0 (-250000) (.prune 1) (.prune 3)))
          (.split 2 (172500)
            (.split 0 (-250000) (.prune 1) (.prune 3))
            (.split 0 (-250000) (.prune 1) (.prune 3))))))
    = true := by
  decide +kernel

lemma sub_4 : checkTree
    ⟨-1000000, -500000, -1000000, 0, 345000, 690000, 0, 1000000⟩
    (.split 1 (-500000)
      (.prune 1)
      (.split 3 (500000)
        (.split 2 (517500)
          (.prune 1)
          (.split 0 (-750000)
            (.prune 1)
            (.split 1 (-250000)
              (.prune 1)
              (.split 3 (250000)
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
              (.split 3 (750000)
                (.split 2 (603750)
                  (.prune 1)
                  (.split 0 (-625000) (.prune 1) (.split 1 (-125000) (.prune 1) (.prune 1))))
                (.split 2 (603750)
                  (.prune 1)
                  (.split 0 (-625000) (.prune 1) (.split 1 (-125000) (.prune 1) (.prune 1))))))))))
    = true := by
  decide +kernel

lemma sub_6 : checkTree
    ⟨-1000000, 0, 0, 1000000, 0, 690000, -1000000, 0⟩
    (.split 2 (345000)
      (.split 0 (-500000) (.prune 1) (.split 1 (500000) (.prune 3) (.prune 1)))
      (.split 0 (-500000)
        (.split 1 (500000)
          (.split 3 (-500000)
            (.split 2 (517500)
              (.prune 1)
              (.split 0 (-750000)
                (.prune 1)
                (.split 1 (250000)
                  (.split 3 (-750000)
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
                  (.split 3 (-250000)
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
          (.split 3 (-500000)
            (.split 2 (517500) (.prune 1) (.split 0 (-250000) (.prune 1) (.prune 1)))
            (.split 2 (517500) (.prune 1) (.split 0 (-250000) (.prune 1) (.prune 1)))))))
    = true := by
  decide +kernel

lemma sub_37 : checkTree
    ⟨-750000, -500000, -250000, 0, 862500, 1035000, -1000000, -750000⟩
    (.split 2 (948750)
      (.split 0 (-625000)
        (.split 1 (-125000) (.leaf false []) (.leaf false []))
        (.split 1 (-125000)
          (.leaf false [])
          (.split 3 (-875000)
            (.split 2 (905625)
              (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3)))
              (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3))))
            (.split 2 (905625)
              (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3)))
              (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3)))))))
      (.split 0 (-625000)
        (.split 1 (-125000) (.leaf false []) (.leaf false [(8, 2, 0), (14, 0, 2)]))
        (.split 1 (-125000)
          (.leaf false [(14, 0, 2), (24, 1, 2)])
          (.split 3 (-875000)
            (.split 2 (991875)
              (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3)))
              (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3))))
            (.split 2 (991875)
              (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3)))
              (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3))))))))
    = true := by
  decide +kernel

lemma sub_130 : checkTree
    ⟨-1000000, -750000, -1000000, -750000, 1207500, 1380000, -500000, 0⟩
    (.prune 0)
    = true := by
  decide +kernel

lemma sub_133 : checkTree
    ⟨-1000000, -875000, -750000, -500000, 1207500, 1293750, -250000, 0⟩
    (.split 1 (-625000) (.prune 0) (.prune 0))
    = true := by
  decide +kernel

lemma sub_161 : checkTree
    ⟨-750000, -625000, -250000, 0, 1035000, 1121250, -750000, -500000⟩
    (.split 1 (-125000)
      (.split 3 (-625000) (.leaf false [(8, 0, 2)]) (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 3 (-625000) (.leaf false [(8, 0, 2)]) (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_224 : checkTree
    ⟨-750000, -625000, -500000, -250000, 1035000, 1121250, -250000, 0⟩
    (.split 1 (-375000)
      (.split 3 (-125000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 3 (-125000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_263 : checkTree
    ⟨-1000000, -875000, -125000, 0, 1207500, 1293750, -125000, 0⟩
    (.leaf false [(4, 2, 1), (8, 0, 2), (16, 0, 2)])
    = true := by
  decide +kernel

lemma sub_342 : checkTree
    ⟨-750000, -500000, -250000, 0, 948750, 1035000, 0, 250000⟩
    (.split 0 (-625000)
      (.split 1 (-125000)
        (.split 3 (125000)
          (.leaf false [(4, 2, 1), (8, 0, 2), (16, 0, 2)])
          (.leaf false [(16, 2, 1)]))
        (.split 3 (125000) (.leaf false [(4, 1, 2), (16, 0, 2)]) (.leaf false [(16, 2, 1)])))
      (.split 1 (-125000)
        (.split 3 (125000) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 1, 2)]))
        (.split 3 (125000)
          (.split 2 (991875)
            (.split 0 (-562500)
              (.leaf false [(4, 1, 2)])
              (.split 1 (-62500) (.prune 3) (.prune 3)))
            (.split 0 (-562500)
              (.leaf false [(4, 1, 2)])
              (.split 1 (-62500) (.prune 3) (.prune 3))))
          (.split 2 (991875)
            (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3)))
            (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3)))))))
    = true := by
  decide +kernel

lemma sub_382 : checkTree
    ⟨-250000, 0, -500000, 0, 690000, 862500, 0, 500000⟩
    (.prune 3)
    = true := by
  decide +kernel

lemma sub_388 : checkTree
    ⟨-1000000, -750000, -1000000, -750000, 1035000, 1207500, 0, 500000⟩
    (.prune 0)
    = true := by
  decide +kernel

lemma sub_459 : checkTree
    ⟨-1000000, -750000, -250000, 0, 1035000, 1121250, 500000, 750000⟩
    (.split 0 (-875000)
      (.split 1 (-125000)
        (.split 3 (625000) (.leaf false [(9, 0, 1)]) (.leaf false [(9, 0, 1)]))
        (.split 3 (625000)
          (.leaf false [(9, 0, 2)])
          (.split 2 (1078125) (.leaf false [(9, 0, 1)]) (.leaf false [(9, 1, 2)]))))
      (.split 1 (-125000)
        (.split 3 (625000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 1, 2)]))
        (.split 3 (625000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 1, 2)]))))
    = true := by
  decide +kernel

lemma sub_534 : checkTree
    ⟨-1000000, -875000, 250000, 500000, 948750, 1035000, -250000, 0⟩
    (.split 1 (375000)
      (.split 3 (-125000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2), (9, 0, 2)]))
      (.split 3 (-125000) (.leaf false [(8, 0, 2)]) (.leaf false [(9, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_607 : checkTree
    ⟨-1000000, -875000, 0, 125000, 1035000, 1121250, -500000, -250000⟩
    (.split 3 (-375000)
      (.split 2 (1078125)
        (.leaf false [(8, 2, 1)])
        (.split 0 (-937500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))
      (.split 2 (1078125)
        (.split 0 (-937500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
        (.split 0 (-937500)
          (.leaf false [(8, 2, 1)])
          (.split 1 (62500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))))
    = true := by
  decide +kernel

lemma sub_665 : checkTree
    ⟨-1000000, -875000, 250000, 375000, 1250625, 1293750, -500000, -375000⟩
    (.split 0 (-937500)
      (.split 1 (312500)
        (.leaf false [(4, 0, 2), (8, 2, 1)])
        (.leaf false [(4, 0, 2), (8, 2, 1)]))
      (.split 1 (312500)
        (.leaf false [(4, 0, 2), (8, 0, 2)])
        (.leaf false [(4, 0, 2), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_682 : checkTree
    ⟨-1000000, -750000, 750000, 1000000, 1035000, 1207500, -1000000, -500000⟩
    (.prune 0)
    = true := by
  decide +kernel

lemma sub_703 : checkTree
    ⟨-1000000, -750000, 500000, 750000, 1035000, 1207500, -250000, 0⟩
    (.split 2 (1121250)
      (.split 0 (-875000)
        (.split 1 (625000) (.prune 0) (.prune 0))
        (.split 1 (625000)
          (.leaf false [(4, 1, 2), (8, 0, 2), (9, 0, 2)])
          (.leaf false [(4, 1, 2), (9, 0, 2), (34, 0, 2)])))
      (.split 0 (-875000)
        (.split 1 (625000) (.prune 0) (.prune 0))
        (.split 1 (625000)
          (.split 3 (-125000) (.leaf false [(4, 1, 2)]) (.leaf false []))
          (.leaf false [(4, 1, 2), (9, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_714 : checkTree
    ⟨-1000000, -750000, 750000, 1000000, 1207500, 1380000, -500000, 0⟩
    (.prune 0)
    = true := by
  decide +kernel

lemma sub_742 : checkTree
    ⟨-750000, -625000, 0, 250000, 776250, 862500, 500000, 750000⟩
    (.split 1 (125000)
      (.split 3 (625000)
        (.split 2 (819375)
          (.split 0 (-687500)
            (.split 1 (62500) (.prune 1) (.prune 1))
            (.split 1 (62500) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)])))
          (.split 0 (-687500)
            (.split 1 (62500) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
            (.leaf false [(9, 1, 2)])))
        (.leaf false [(9, 1, 2)]))
      (.split 3 (625000)
        (.split 2 (819375)
          (.split 0 (-687500) (.prune 1) (.leaf false [(9, 1, 2)]))
          (.split 0 (-687500) (.leaf false [(9, 1, 2)]) (.leaf false [(9, 1, 2)])))
        (.leaf false [(9, 1, 2)])))
    = true := by
  decide +kernel

lemma sub_766 : checkTree
    ⟨-500000, 0, 0, 1000000, 690000, 1035000, 0, 1000000⟩
    (.split 1 (500000)
      (.prune 3)
      (.split 3 (500000)
        (.split 2 (862500)
          (.split 0 (-250000) (.split 1 (750000) (.prune 3) (.prune 1)) (.prune 3))
          (.split 0 (-250000) (.split 1 (750000) (.prune 3) (.prune 3)) (.prune 3)))
        (.split 2 (862500)
          (.split 0 (-250000) (.split 1 (750000) (.prune 3) (.prune 1)) (.prune 3))
          (.split 0 (-250000) (.split 1 (750000) (.prune 3) (.prune 3)) (.prune 3)))))
    = true := by
  decide +kernel

lemma sub_788 : checkTree
    ⟨-1000000, -750000, 250000, 500000, 1207500, 1380000, 250000, 500000⟩
    (.split 2 (1293750)
      (.split 0 (-875000)
        (.split 1 (375000) (.leaf false [(2, 2, 1), (9, 0, 2)]) (.leaf false [(9, 0, 2)]))
        (.split 1 (375000) (.leaf false [(2, 2, 1)]) (.leaf false [])))
      (.split 0 (-875000)
        (.split 1 (375000)
          (.split 3 (375000) (.leaf false []) (.leaf false []))
          (.leaf false [(2, 2, 1)]))
        (.split 1 (375000)
          (.split 3 (375000) (.leaf false []) (.leaf false []))
          (.split 3 (375000) (.leaf false []) (.leaf false [])))))
    = true := by
  decide +kernel

lemma sub_814 : checkTree
    ⟨0, 1000000, -1000000, 1000000, 690000, 1380000, -1000000, 1000000⟩
    (.split 1 (0) (.prune 3) (.prune 3))
    = true := by
  decide +kernel

end Depth1.Cover.S22
end
