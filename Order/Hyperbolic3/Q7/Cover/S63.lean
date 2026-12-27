/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S63`

Verified subtrees (`12` subtrees, kernel weight `432`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S63

open Depth1.CoverCheck

lemma sub_21 : checkTree
    ⟨-750000, -500000, -750000, -500000, 862500, 948750, -250000, 0⟩
    (.split 0 (-625000)
      (.split 1 (-625000)
        (.split 3 (-125000) (.leaf true []) (.leaf false [(8, 2, 0)]))
        (.split 3 (-125000)
          (.split 2 (905625) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)]))
          (.split 2 (905625) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)]))))
      (.split 1 (-625000)
        (.split 3 (-125000) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)]))
        (.split 3 (-125000)
          (.split 2 (905625) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)]))
          (.leaf false [(8, 2, 0)]))))
    = true := by
  decide +kernel

lemma sub_53 : checkTree
    ⟨-625000, -500000, -250000, -125000, 776250, 862500, -500000, -250000⟩
    (.split 3 (-375000)
      (.split 2 (819375) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 0, 2)]))
      (.split 2 (819375)
        (.split 0 (-562500)
          (.split 1 (-187500) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 2, 0)]))
          (.split 1 (-187500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
        (.split 0 (-562500)
          (.leaf false [(8, 2, 0)])
          (.split 1 (-187500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))))
    = true := by
  decide +kernel

lemma sub_89 : checkTree
    ⟨-625000, -500000, -500000, -250000, 862500, 948750, -250000, 0⟩
    (.split 1 (-375000)
      (.split 3 (-125000)
        (.split 2 (905625) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 0, 2)]))
        (.leaf false [(8, 2, 0)]))
      (.split 3 (-125000)
        (.split 2 (905625) (.leaf false [(8, 0, 2)]) (.leaf false [(4, 2, 1), (8, 0, 2)]))
        (.split 2 (905625) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_138 : checkTree
    ⟨-875000, -750000, -625000, -500000, 1293750, 1380000, -250000, 0⟩
    (.split 3 (-125000)
      (.split 2 (1336875)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 2 (1336875) (.leaf false [(4, 2, 1), (8, 0, 2)]) (.leaf true [(3, 2, 0)])))
    = true := by
  decide +kernel

lemma sub_188 : checkTree
    ⟨-1000000, -875000, -375000, -250000, 1035000, 1121250, -125000, 0⟩
    (.split 2 (1078125)
      (.split 0 (-937500)
        (.leaf false [(8, 2, 1)])
        (.split 1 (-312500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 0, 2)])))
      (.split 0 (-937500)
        (.split 1 (-312500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 0, 2)]))
        (.leaf false [(8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_252 : checkTree
    ⟨-1000000, -875000, -250000, -125000, 1250625, 1293750, -375000, -250000⟩
    (.split 0 (-937500)
      (.split 1 (-187500)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.leaf false [(4, 2, 1), (8, 0, 2)]))
    = true := by
  decide +kernel

lemma sub_305 : checkTree
    ⟨-1000000, -750000, -500000, 0, 690000, 862500, 0, 500000⟩
    (.split 1 (-250000)
      (.prune 1)
      (.split 3 (250000)
        (.split 2 (776250)
          (.prune 1)
          (.split 0 (-875000)
            (.prune 1)
            (.split 1 (-125000)
              (.prune 1)
              (.split 3 (125000)
                (.leaf false [(8, 0, 2), (9, 0, 2)])
                (.split 2 (819375) (.prune 1) (.leaf false [(9, 0, 2)]))))))
        (.split 2 (776250)
          (.prune 1)
          (.split 0 (-875000)
            (.prune 1)
            (.split 1 (-125000)
              (.prune 1)
              (.split 3 (375000)
                (.split 2 (819375) (.prune 1) (.leaf false [(9, 0, 2)]))
                (.split 2 (819375) (.prune 1) (.leaf false [(9, 0, 2)]))))))))
    = true := by
  decide +kernel

lemma sub_508 : checkTree
    ⟨-625000, -500000, 0, 250000, 948750, 1035000, -750000, -500000⟩
    (.split 1 (125000)
      (.split 3 (-625000)
        (.split 2 (991875)
          (.split 0 (-562500) (.leaf false [(8, 0, 2)]) (.prune 3))
          (.split 0 (-562500) (.leaf false [(8, 0, 2)]) (.prune 3)))
        (.split 2 (991875)
          (.split 0 (-562500) (.leaf false [(8, 0, 2)]) (.prune 3))
          (.split 0 (-562500) (.leaf false [(4, 0, 2), (8, 0, 2)]) (.prune 3))))
      (.split 3 (-625000)
        (.leaf false [(4, 0, 2), (8, 0, 2)])
        (.leaf false [(4, 0, 2), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_515 : checkTree
    ⟨-625000, -500000, 0, 250000, 776250, 862500, -500000, -250000⟩
    (.split 1 (125000)
      (.split 3 (-375000)
        (.split 2 (819375)
          (.split 0 (-562500) (.leaf false [(8, 2, 1)]) (.prune 3))
          (.split 0 (-562500) (.leaf false [(8, 2, 1)]) (.prune 3)))
        (.split 2 (819375)
          (.split 0 (-562500) (.leaf false [(8, 2, 1)]) (.prune 3))
          (.split 0 (-562500) (.leaf false [(8, 0, 2)]) (.prune 3))))
      (.split 3 (-375000)
        (.split 2 (819375) (.leaf false [(8, 2, 1)]) (.leaf false [(4, 2, 1), (8, 2, 1)]))
        (.split 2 (819375)
          (.leaf false [(4, 2, 1), (8, 2, 1)])
          (.leaf false [(4, 2, 1), (8, 2, 1)]))))
    = true := by
  decide +kernel

lemma sub_546 : checkTree
    ⟨-750000, -625000, 250000, 500000, 948750, 1035000, -500000, -250000⟩
    (.split 1 (375000)
      (.split 3 (-375000)
        (.leaf false [(4, 0, 2), (8, 2, 1)])
        (.leaf false [(4, 0, 2), (8, 0, 2)]))
      (.split 3 (-375000)
        (.leaf false [(4, 0, 2), (8, 2, 1)])
        (.leaf false [(4, 0, 2), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_671 : checkTree
    ⟨-1000000, -875000, 250000, 375000, 1293750, 1380000, -375000, -250000⟩
    (.split 2 (1336875)
      (.leaf false [(4, 0, 2), (8, 0, 2)])
      (.leaf false [(4, 0, 2), (8, 0, 2)]))
    = true := by
  decide +kernel

lemma sub_771 : checkTree
    ⟨-1000000, -750000, 0, 250000, 1121250, 1207500, 250000, 500000⟩
    (.split 0 (-875000)
      (.split 1 (125000)
        (.split 3 (375000)
          (.split 2 (1164375)
            (.leaf false [(9, 0, 2), (16, 2, 1)])
            (.split 0 (-937500) (.leaf false [(16, 2, 1)]) (.leaf false [(16, 0, 2)])))
          (.leaf false [(9, 0, 2)]))
        (.split 3 (375000)
          (.split 2 (1164375)
            (.leaf false [])
            (.split 0 (-937500) (.leaf false []) (.leaf false [])))
          (.leaf false [])))
      (.split 1 (125000)
        (.split 3 (375000) (.leaf false [(16, 0, 2)]) (.leaf false []))
        (.split 3 (375000) (.leaf false []) (.leaf false []))))
    = true := by
  decide +kernel

end Depth1.Cover.S63
end
