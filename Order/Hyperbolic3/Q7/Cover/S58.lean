/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S58`

Verified subtrees (`13` subtrees, kernel weight `433`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S58

open Depth1.CoverCheck

lemma sub_64 : checkTree
    ⟨-1000000, -875000, -500000, -250000, 948750, 1035000, -500000, -250000⟩
    (.split 1 (-375000)
      (.split 3 (-375000)
        (.split 2 (991875)
          (.leaf false [(8, 2, 0)])
          (.split 0 (-937500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)])))
        (.leaf true [(6, 1, 2)]))
      (.split 3 (-375000) (.leaf true [(6, 1, 2)]) (.leaf true [(6, 1, 2)])))
    = true := by
  decide +kernel

lemma sub_160 : checkTree
    ⟨-750000, -500000, -250000, 0, 1121250, 1207500, -1000000, -750000⟩
    (.split 0 (-625000)
      (.split 1 (-125000)
        (.leaf false [(14, 0, 2), (24, 1, 2)])
        (.leaf false [(8, 0, 2), (14, 0, 2)]))
      (.split 1 (-125000) (.leaf false [(4, 0, 2), (5, 2, 1)]) (.prune 2)))
    = true := by
  decide +kernel

lemma sub_163 : checkTree
    ⟨-750000, -500000, -250000, 0, 1121250, 1207500, -750000, -500000⟩
    (.split 0 (-625000)
      (.split 1 (-125000)
        (.split 3 (-625000) (.leaf false []) (.leaf false [(4, 2, 1), (8, 0, 2)]))
        (.split 3 (-625000)
          (.leaf false [(4, 0, 2), (8, 0, 2)])
          (.leaf false [(4, 2, 1), (8, 0, 2)])))
      (.split 1 (-125000)
        (.split 3 (-625000) (.leaf false [(4, 0, 2)]) (.leaf false [(4, 0, 2)]))
        (.prune 2)))
    = true := by
  decide +kernel

lemma sub_234 : checkTree
    ⟨-1000000, -875000, -500000, -375000, 1207500, 1293750, -500000, -250000⟩
    (.split 3 (-375000)
      (.split 2 (1250625)
        (.split 0 (-937500) (.leaf true [(6, 1, 2)]) (.leaf false [(8, 0, 2)]))
        (.split 0 (-937500) (.leaf true [(6, 1, 2)]) (.leaf true [(6, 2, 0)])))
      (.split 2 (1250625)
        (.split 0 (-937500) (.leaf true [(6, 1, 2)]) (.leaf true [(6, 1, 2)]))
        (.split 0 (-937500) (.leaf true [(6, 1, 2)]) (.leaf false [(4, 2, 1), (8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_289 : checkTree
    ⟨-500000, 0, -500000, 0, 1035000, 1380000, -1000000, -500000⟩
    (.split 2 (1207500)
      (.split 0 (-250000)
        (.split 1 (-250000)
          (.split 3 (-750000)
            (.split 2 (1121250)
              (.split 0 (-375000)
                (.split 1 (-375000)
                  (.leaf false [(5, 2, 0)])
                  (.split 3 (-875000)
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
                (.split 1 (-375000) (.leaf false [(5, 2, 0), (14, 0, 2)]) (.prune 2))
                (.prune 2)))
            (.split 2 (1121250)
              (.split 0 (-375000)
                (.split 1 (-375000)
                  (.leaf false [(4, 0, 2), (5, 2, 1)])
                  (.split 3 (-625000)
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
                  (.leaf false [(4, 0, 2), (5, 2, 1), (14, 2, 1)])
                  (.prune 2))
                (.prune 2))))
          (.prune 3))
        (.prune 2))
      (.prune 2))
    = true := by
  decide +kernel

lemma sub_300 : checkTree
    ⟨-1000000, -500000, -1000000, -500000, 690000, 862500, 500000, 1000000⟩
    (.split 0 (-750000)
      (.prune 1)
      (.split 1 (-750000)
        (.prune 1)
        (.split 3 (750000)
          (.split 2 (776250)
            (.prune 1)
            (.split 0 (-625000)
              (.prune 1)
              (.split 1 (-625000)
                (.prune 1)
                (.split 3 (625000)
                  (.split 2 (819375)
                    (.prune 1)
                    (.split 0 (-562500) (.prune 1) (.leaf false [(9, 1, 2)])))
                  (.split 2 (819375) (.prune 1) (.leaf true []))))))
          (.split 2 (776250)
            (.prune 1)
            (.split 0 (-625000)
              (.prune 1)
              (.split 1 (-625000)
                (.prune 1)
                (.split 3 (875000) (.leaf true []) (.leaf true []))))))))
    = true := by
  decide +kernel

lemma sub_306 : checkTree
    ⟨-750000, -500000, -500000, -250000, 690000, 776250, 0, 250000⟩
    (.split 0 (-625000)
      (.prune 1)
      (.split 1 (-375000)
        (.prune 1)
        (.split 3 (125000)
          (.split 2 (733125) (.prune 1) (.leaf false [(8, 2, 1)]))
          (.split 2 (733125) (.prune 1) (.leaf false [(9, 0, 2)])))))
    = true := by
  decide +kernel

lemma sub_332 : checkTree
    ⟨-1000000, -750000, -250000, 0, 948750, 1035000, 250000, 500000⟩
    (.split 0 (-875000)
      (.split 1 (-125000)
        (.split 3 (375000)
          (.leaf false [(9, 0, 2), (138, 1, 2)])
          (.leaf false [(9, 0, 2), (138, 1, 2)]))
        (.split 3 (375000) (.leaf false [(9, 0, 2), (138, 1, 2)]) (.leaf false [(9, 0, 2)])))
      (.split 1 (-125000)
        (.split 3 (375000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
        (.split 3 (375000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_369 : checkTree
    ⟨-750000, -500000, -250000, 0, 862500, 948750, 500000, 750000⟩
    (.split 0 (-625000)
      (.split 1 (-125000)
        (.split 3 (625000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 1, 2)]))
        (.split 3 (625000)
          (.split 2 (905625)
            (.split 0 (-687500) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
            (.leaf false [(9, 0, 2)]))
          (.leaf false [(9, 1, 2)])))
      (.split 1 (-125000)
        (.split 3 (625000) (.leaf false [(9, 1, 2)]) (.leaf false [(9, 1, 2)]))
        (.split 3 (625000)
          (.split 2 (905625)
            (.split 0 (-562500)
              (.leaf false [(9, 0, 2)])
              (.split 1 (-62500) (.prune 3) (.prune 3)))
            (.split 0 (-562500)
              (.leaf false [(9, 0, 2)])
              (.split 1 (-62500) (.prune 3) (.prune 3))))
          (.split 2 (905625)
            (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3)))
            (.split 0 (-562500) (.leaf false []) (.split 1 (-62500) (.prune 3) (.prune 3)))))))
    = true := by
  decide +kernel

lemma sub_411 : checkTree
    ⟨-875000, -750000, -500000, -250000, 1035000, 1121250, 250000, 500000⟩
    (.split 1 (-375000)
      (.split 3 (375000)
        (.leaf false [(9, 0, 2), (16, 2, 1)])
        (.leaf false [(9, 0, 2), (16, 2, 1)]))
      (.split 3 (375000)
        (.leaf false [(9, 0, 2), (16, 2, 1)])
        (.leaf false [(9, 0, 2), (16, 2, 1)])))
    = true := by
  decide +kernel

lemma sub_439 : checkTree
    ⟨-1000000, -875000, -250000, -125000, 1207500, 1293750, 0, 125000⟩
    (.split 2 (1250625)
      (.split 0 (-937500) (.leaf false [(16, 0, 2)]) (.leaf false [(4, 2, 1), (16, 0, 2)]))
      (.split 0 (-937500)
        (.split 1 (-187500) (.leaf false []) (.leaf false []))
        (.leaf false [(4, 2, 1), (16, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_761 : checkTree
    ⟨-750000, -500000, 500000, 750000, 862500, 1035000, 250000, 500000⟩
    (.split 2 (948750)
      (.split 0 (-625000)
        (.split 1 (625000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
        (.split 1 (625000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)])))
      (.split 0 (-625000)
        (.split 1 (625000) (.leaf false [(9, 0, 2)]) (.leaf false [(9, 0, 2)]))
        (.split 1 (625000) (.leaf false []) (.leaf false []))))
    = true := by
  decide +kernel

lemma sub_795 : checkTree
    ⟨-1000000, -750000, 250000, 500000, 1035000, 1207500, 750000, 1000000⟩
    (.split 2 (1121250)
      (.split 0 (-875000)
        (.split 1 (375000) (.leaf false [(17, 2, 0)]) (.leaf false [(6, 2, 0), (17, 0, 2)]))
        (.leaf false [(6, 2, 0), (17, 2, 0)]))
      (.split 0 (-875000)
        (.split 1 (375000) (.leaf false [(17, 2, 0)]) (.leaf false [(6, 2, 0), (17, 0, 2)]))
        (.split 1 (375000) (.leaf false []) (.leaf false [(6, 2, 0)]))))
    = true := by
  decide +kernel

end Depth1.Cover.S58
end
