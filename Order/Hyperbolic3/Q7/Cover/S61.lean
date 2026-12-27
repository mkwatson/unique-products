/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S61`

Verified subtrees (`12` subtrees, kernel weight `432`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S61

open Depth1.CoverCheck

lemma sub_80 : checkTree
    ⟨-1000000, -875000, -250000, 0, 948750, 1035000, -250000, 0⟩
    (.split 1 (-125000)
      (.split 3 (-125000)
        (.split 2 (991875) (.leaf false [(8, 2, 1)]) (.leaf true [(6, 1, 2)]))
        (.split 2 (991875) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))
      (.split 3 (-125000)
        (.split 2 (991875) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
        (.leaf false [(8, 0, 2), (9, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_87 : checkTree
    ⟨-750000, -625000, -500000, -375000, 862500, 948750, -250000, 0⟩
    (.split 3 (-125000)
      (.split 2 (905625)
        (.leaf false [(8, 2, 0)])
        (.split 0 (-687500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)])))
      (.split 2 (905625)
        (.split 0 (-687500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)]))
        (.leaf false [(8, 2, 0)])))
    = true := by
  decide +kernel

lemma sub_221 : checkTree
    ⟨-625000, -500000, -500000, -250000, 1035000, 1121250, -500000, -250000⟩
    (.split 1 (-375000)
      (.leaf false [(4, 2, 1), (8, 0, 2)])
      (.split 3 (-375000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_280 : checkTree
    ⟨-500000, -250000, -1000000, -750000, 1035000, 1207500, -500000, 0⟩
    (.split 3 (-250000)
      (.split 2 (1121250)
        (.split 0 (-375000)
          (.split 1 (-875000) (.prune 4) (.leaf true [(6, 1, 2)]))
          (.leaf false [(4, 0, 1)]))
        (.split 0 (-375000)
          (.split 1 (-875000) (.prune 4) (.leaf false [(4, 2, 1)]))
          (.split 1 (-875000) (.prune 4) (.leaf true []))))
      (.split 2 (1121250)
        (.split 0 (-375000)
          (.split 1 (-875000)
            (.prune 4)
            (.split 3 (-125000) (.leaf true []) (.leaf false [(8, 0, 2)])))
          (.split 1 (-875000)
            (.prune 4)
            (.split 3 (-125000) (.leaf false []) (.leaf true []))))
        (.split 0 (-375000)
          (.split 1 (-875000)
            (.prune 4)
            (.split 3 (-125000) (.leaf true []) (.leaf false [(8, 0, 2)])))
          (.split 1 (-875000)
            (.prune 4)
            (.split 3 (-125000) (.leaf true []) (.leaf false [(8, 0, 2)]))))))
    = true := by
  decide +kernel

lemma sub_366 : checkTree
    ⟨-750000, -500000, -500000, -250000, 862500, 948750, 500000, 750000⟩
    (.split 0 (-625000)
      (.split 1 (-375000)
        (.split 3 (625000)
          (.split 2 (905625) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
          (.split 2 (905625) (.leaf false [(9, 2, 1)]) (.leaf true [])))
        (.split 3 (625000)
          (.leaf false [(9, 0, 2)])
          (.split 2 (905625)
            (.split 0 (-687500) (.leaf false [(9, 0, 1)]) (.leaf false [(9, 0, 1)]))
            (.leaf false [(9, 1, 2)]))))
      (.split 1 (-375000)
        (.split 3 (625000) (.leaf false [(9, 0, 2)]) (.leaf true []))
        (.split 3 (625000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 1, 2)]))))
    = true := by
  decide +kernel

lemma sub_387 : checkTree
    ⟨-500000, 0, -500000, 0, 862500, 1035000, 500000, 1000000⟩
    (.split 0 (-250000)
      (.split 1 (-250000)
        (.split 3 (750000)
          (.split 2 (948750)
            (.split 0 (-375000)
              (.split 1 (-375000)
                (.leaf false [(9, 1, 2), (16, 0, 2)])
                (.split 3 (625000)
                  (.split 2 (905625)
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))
                  (.split 2 (905625)
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))))
              (.prune 3))
            (.split 0 (-375000)
              (.split 1 (-375000)
                (.leaf false [(9, 1, 2), (16, 0, 2)])
                (.split 3 (625000)
                  (.split 2 (991875)
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))
                  (.split 2 (991875)
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))))
              (.prune 3)))
          (.split 2 (948750)
            (.split 0 (-375000)
              (.split 1 (-375000)
                (.leaf false [(9, 1, 2)])
                (.split 3 (875000)
                  (.split 2 (905625)
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))
                  (.split 2 (905625)
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))))
              (.prune 3))
            (.split 0 (-375000)
              (.split 1 (-375000)
                (.leaf false [])
                (.split 3 (875000)
                  (.split 2 (991875)
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))
                  (.split 2 (991875)
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))))
              (.prune 3))))
        (.prune 3))
      (.prune 3))
    = true := by
  decide +kernel

lemma sub_501 : checkTree
    ⟨-1000000, -750000, 250000, 500000, 862500, 1035000, -1000000, -750000⟩
    (.split 2 (948750)
      (.split 0 (-875000)
        (.split 1 (375000) (.leaf false [(8, 2, 0)]) (.prune 1))
        (.split 1 (375000)
          (.leaf false [(8, 2, 0)])
          (.split 3 (-875000) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 1)]))))
      (.split 0 (-875000)
        (.split 1 (375000) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)]))
        (.split 1 (375000)
          (.leaf false [(8, 2, 0)])
          (.split 3 (-875000) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)])))))
    = true := by
  decide +kernel

lemma sub_538 : checkTree
    ⟨-750000, -625000, 0, 250000, 948750, 1035000, -500000, -250000⟩
    (.split 1 (125000)
      (.split 3 (-375000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 3 (-375000)
        (.leaf false [(4, 2, 1), (8, 2, 1)])
        (.leaf false [(4, 0, 2), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_606 : checkTree
    ⟨-750000, -500000, 250000, 500000, 1293750, 1380000, -750000, -500000⟩
    (.split 0 (-625000)
      (.split 1 (375000)
        (.prune 2)
        (.split 3 (-625000)
          (.leaf false [(4, 0, 2), (8, 0, 2)])
          (.leaf false [(4, 0, 2), (8, 0, 2)])))
      (.prune 2))
    = true := by
  decide +kernel

lemma sub_711 : checkTree
    ⟨-1000000, -750000, 500000, 750000, 1207500, 1293750, -500000, -250000⟩
    (.split 0 (-875000)
      (.split 1 (625000) (.prune 0) (.prune 0))
      (.split 1 (625000)
        (.split 3 (-375000)
          (.leaf false [(4, 0, 2), (8, 0, 2)])
          (.leaf false [(4, 0, 2), (8, 0, 2)]))
        (.split 3 (-375000) (.leaf false [(4, 0, 2), (8, 0, 2)]) (.leaf false [(4, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_726 : checkTree
    ⟨-750000, -500000, 250000, 500000, 690000, 862500, 250000, 500000⟩
    (.split 2 (776250)
      (.split 0 (-625000)
        (.prune 1)
        (.split 1 (375000)
          (.split 3 (375000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
          (.prune 1)))
      (.split 0 (-625000)
        (.split 1 (375000)
          (.split 3 (375000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
          (.split 3 (375000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)])))
        (.split 1 (375000)
          (.split 3 (375000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
          (.split 3 (375000) (.leaf false []) (.leaf false [])))))
    = true := by
  decide +kernel

lemma sub_807 : checkTree
    ⟨-1000000, -500000, 500000, 1000000, 1207500, 1380000, 0, 500000⟩
    (.split 0 (-750000)
      (.split 1 (750000)
        (.split 3 (250000)
          (.split 2 (1293750)
            (.split 0 (-875000)
              (.split 1 (625000) (.prune 0) (.prune 0))
              (.split 1 (625000)
                (.split 3 (125000) (.leaf false []) (.leaf false []))
                (.split 3 (125000) (.leaf false []) (.leaf false []))))
            (.split 0 (-875000)
              (.split 1 (625000) (.prune 0) (.prune 0))
              (.split 1 (625000)
                (.split 3 (125000) (.leaf false []) (.leaf false []))
                (.split 3 (125000) (.leaf false []) (.leaf false [])))))
          (.split 2 (1293750)
            (.split 0 (-875000)
              (.split 1 (625000) (.prune 0) (.prune 0))
              (.split 1 (625000) (.leaf false []) (.leaf false [])))
            (.split 0 (-875000)
              (.split 1 (625000) (.prune 0) (.prune 0))
              (.split 1 (625000) (.leaf false []) (.leaf false [])))))
        (.prune 0))
      (.split 1 (750000)
        (.split 3 (250000)
          (.split 2 (1293750)
            (.split 0 (-625000)
              (.split 1 (625000)
                (.split 3 (125000) (.leaf false []) (.leaf false []))
                (.split 3 (125000) (.leaf false []) (.leaf false [])))
              (.split 1 (625000) (.leaf false []) (.leaf false [])))
            (.split 0 (-625000)
              (.split 1 (625000)
                (.split 3 (125000) (.leaf false []) (.leaf false []))
                (.split 3 (125000) (.leaf false []) (.leaf false [])))
              (.split 1 (625000) (.prune 2) (.leaf false []))))
          (.split 2 (1293750)
            (.split 0 (-625000)
              (.split 1 (625000) (.leaf false []) (.leaf false []))
              (.split 1 (625000) (.leaf false [(17, 0, 2)]) (.leaf false [])))
            (.split 0 (-625000)
              (.split 1 (625000)
                (.split 3 (375000) (.leaf false []) (.leaf false []))
                (.split 3 (375000) (.leaf false []) (.leaf false [])))
              (.split 1 (625000) (.prune 2) (.leaf false [])))))
        (.split 3 (250000)
          (.split 2 (1293750)
            (.split 0 (-625000)
              (.split 1 (875000)
                (.split 3 (125000) (.leaf false []) (.leaf false []))
                (.prune 0))
              (.leaf false []))
            (.split 0 (-625000)
              (.split 1 (875000)
                (.split 3 (125000) (.leaf false []) (.leaf false []))
                (.prune 0))
              (.leaf false [])))
          (.split 2 (1293750)
            (.split 0 (-625000)
              (.split 1 (875000) (.leaf false []) (.prune 0))
              (.leaf false [(17, 2, 0)]))
            (.split 0 (-625000)
              (.split 1 (875000)
                (.split 3 (375000) (.leaf false []) (.leaf false []))
                (.prune 0))
              (.split 1 (875000) (.leaf false []) (.prune 0)))))))
    = true := by
  decide +kernel

end Depth1.Cover.S61
end
