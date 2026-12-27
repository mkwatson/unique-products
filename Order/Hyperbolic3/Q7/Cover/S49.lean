/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S49`

Verified subtrees (`12` subtrees, kernel weight `431`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S49

open Depth1.CoverCheck

lemma sub_22 : checkTree
    ⟨-750000, -625000, -750000, -500000, 948750, 1035000, -250000, 0⟩
    (.split 1 (-625000)
      (.split 3 (-125000)
        (.split 2 (991875)
          (.leaf false [(8, 2, 0)])
          (.split 0 (-687500)
            (.leaf true [])
            (.split 1 (-687500) (.leaf true []) (.leaf true []))))
        (.leaf false [(8, 2, 0)]))
      (.split 3 (-125000)
        (.split 2 (991875)
          (.split 0 (-687500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)]))
          (.split 0 (-687500)
            (.split 1 (-562500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)]))
            (.leaf false [(8, 0, 2)])))
        (.split 2 (991875)
          (.leaf false [(8, 2, 0)])
          (.split 0 (-687500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)])))))
    = true := by
  decide +kernel

lemma sub_45 : checkTree
    ⟨-750000, -625000, -500000, -250000, 776250, 862500, -250000, 0⟩
    (.split 1 (-375000)
      (.split 3 (-125000)
        (.split 2 (819375) (.prune 1) (.leaf false [(8, 2, 0)]))
        (.split 2 (819375)
          (.prune 1)
          (.split 0 (-687500) (.prune 1) (.leaf false [(8, 2, 0)]))))
      (.split 3 (-125000)
        (.split 2 (819375)
          (.split 0 (-687500)
            (.prune 1)
            (.split 1 (-312500) (.prune 1) (.leaf false [(8, 2, 0)])))
          (.split 0 (-687500)
            (.split 1 (-312500) (.prune 1) (.leaf false [(8, 2, 0)]))
            (.split 1 (-312500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)]))))
        (.split 2 (819375)
          (.split 0 (-687500) (.prune 1) (.leaf false [(8, 2, 1)]))
          (.split 0 (-687500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))))
    = true := by
  decide +kernel

lemma sub_97 : checkTree
    ⟨-750000, -625000, -250000, -125000, 862500, 948750, -250000, 0⟩
    (.split 3 (-125000)
      (.split 2 (905625)
        (.split 0 (-687500)
          (.leaf false [(8, 2, 1)])
          (.split 1 (-187500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
        (.split 0 (-687500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
      (.split 2 (905625) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_111 : checkTree
    ⟨-500000, 0, -500000, 0, 862500, 1035000, -500000, 0⟩
    (.split 0 (-250000)
      (.split 1 (-250000)
        (.split 3 (-250000)
          (.split 2 (948750)
            (.split 0 (-375000)
              (.split 1 (-375000)
                (.leaf false [(4, 2, 1), (8, 0, 2)])
                (.split 3 (-375000)
                  (.split 2 (905625)
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))
                  (.split 2 (905625)
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))))
              (.prune 3))
            (.split 0 (-375000)
              (.split 1 (-375000)
                (.leaf false [(4, 2, 1), (8, 0, 2)])
                (.split 3 (-375000)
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
                (.split 3 (-125000)
                  (.leaf false [(4, 2, 1), (8, 0, 2)])
                  (.leaf false [(8, 0, 2)]))
                (.split 3 (-125000)
                  (.split 2 (905625)
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))
                  (.split 2 (905625)
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3))
                    (.split 0 (-437500) (.split 1 (-312500) (.prune 3) (.prune 3)) (.prune 3)))))
              (.prune 3))
            (.split 0 (-375000)
              (.split 1 (-375000)
                (.split 3 (-125000)
                  (.leaf false [(4, 2, 1), (8, 0, 2)])
                  (.leaf false [(4, 2, 1), (8, 0, 2)]))
                (.split 3 (-125000)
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

lemma sub_324 : checkTree
    ⟨-1000000, -750000, -500000, -250000, 862500, 948750, 250000, 500000⟩
    (.split 0 (-875000)
      (.split 1 (-375000)
        (.prune 1)
        (.split 3 (375000)
          (.leaf true [(7, 2, 0)])
          (.split 2 (905625) (.prune 1) (.leaf false [(9, 0, 2), (138, 2, 1)]))))
      (.split 1 (-375000)
        (.split 3 (375000)
          (.split 2 (905625) (.prune 1) (.leaf false [(9, 0, 2)]))
          (.split 2 (905625) (.prune 1) (.leaf false [(9, 0, 2), (138, 1, 2)])))
        (.split 3 (375000)
          (.leaf false [(9, 0, 2)])
          (.split 2 (905625) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)])))))
    = true := by
  decide +kernel

lemma sub_473 : checkTree
    ⟨-1000000, -750000, -250000, 0, 1207500, 1293750, 500000, 750000⟩
    (.split 0 (-875000)
      (.split 1 (-125000)
        (.split 3 (625000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
        (.split 3 (625000)
          (.leaf false [])
          (.split 2 (1250625) (.leaf false []) (.leaf false []))))
      (.split 1 (-125000)
        (.split 3 (625000) (.leaf false [(2, 2, 0)]) (.leaf false [(2, 2, 1), (17, 0, 2)]))
        (.split 3 (625000) (.leaf false [(2, 2, 1)]) (.leaf false [(17, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_557 : checkTree
    ⟨-1000000, -750000, 500000, 750000, 862500, 1035000, -500000, -250000⟩
    (.split 2 (948750)
      (.split 0 (-875000)
        (.prune 1)
        (.split 1 (625000)
          (.split 3 (-375000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
          (.prune 1)))
      (.split 0 (-875000)
        (.split 1 (625000) (.prune 0) (.prune 0))
        (.split 1 (625000)
          (.split 3 (-375000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 0, 2)]))
          (.split 3 (-375000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 0, 2)])))))
    = true := by
  decide +kernel

lemma sub_562 : checkTree
    ⟨-750000, -500000, 500000, 750000, 862500, 948750, -250000, 0⟩
    (.split 0 (-625000)
      (.split 1 (625000)
        (.split 3 (-125000) (.leaf false []) (.leaf false [(9, 0, 2)]))
        (.split 3 (-125000) (.leaf false []) (.leaf false [(9, 0, 2)])))
      (.split 1 (625000)
        (.split 3 (-125000) (.leaf false []) (.leaf false []))
        (.split 3 (-125000) (.leaf false []) (.leaf false [(9, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_640 : checkTree
    ⟨-625000, -500000, 250000, 500000, 1121250, 1207500, -500000, -250000⟩
    (.split 1 (375000)
      (.split 3 (-375000) (.leaf false [(4, 0, 2)]) (.leaf false [(4, 0, 2)]))
      (.split 3 (-375000) (.leaf false [(4, 0, 2)]) (.leaf false [(4, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_737 : checkTree
    ⟨-750000, -500000, 0, 250000, 948750, 1035000, 250000, 500000⟩
    (.split 0 (-625000)
      (.split 1 (125000)
        (.split 3 (375000) (.leaf false []) (.leaf false [(9, 0, 2)]))
        (.leaf false [(2, 2, 1), (9, 0, 2), (16, 0, 2)]))
      (.split 1 (125000)
        (.split 3 (375000)
          (.split 2 (991875)
            (.split 0 (-562500) (.leaf false []) (.prune 3))
            (.split 0 (-562500) (.leaf false []) (.prune 3)))
          (.split 2 (991875)
            (.split 0 (-562500) (.leaf false []) (.prune 3))
            (.split 0 (-562500) (.leaf false []) (.prune 3))))
        (.leaf false [(2, 2, 1), (9, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_753 : checkTree
    ⟨-750000, -500000, 0, 250000, 862500, 948750, 500000, 750000⟩
    (.split 0 (-625000)
      (.split 1 (125000)
        (.split 3 (625000)
          (.split 2 (905625) (.leaf false [(9, 1, 2)]) (.leaf false [(9, 1, 2)]))
          (.leaf false [(9, 1, 2)]))
        (.split 3 (625000) (.leaf false [(9, 1, 2)]) (.leaf false [])))
      (.split 1 (125000)
        (.split 3 (625000)
          (.split 2 (905625)
            (.split 0 (-562500) (.leaf false [(9, 1, 2)]) (.prune 3))
            (.split 0 (-562500) (.leaf false []) (.prune 3)))
          (.split 2 (905625)
            (.split 0 (-562500) (.leaf false []) (.prune 3))
            (.split 0 (-562500) (.leaf false []) (.prune 3))))
        (.leaf false [(9, 1, 2), (17, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_798 : checkTree
    ⟨-750000, -500000, 250000, 500000, 1035000, 1207500, 750000, 1000000⟩
    (.split 2 (1121250)
      (.split 0 (-625000) (.leaf false [(6, 2, 0), (22, 1, 2)]) (.leaf false [(6, 2, 0)]))
      (.split 0 (-625000) (.leaf false [(6, 2, 0)]) (.leaf false [(3, 2, 1), (6, 2, 0)])))
    = true := by
  decide +kernel

end Depth1.Cover.S49
end
