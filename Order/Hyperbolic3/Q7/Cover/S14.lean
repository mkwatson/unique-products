/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S14`

Verified subtrees (`12` subtrees, kernel weight `430`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S14

open Depth1.CoverCheck

lemma sub_35 : checkTree
    ⟨-750000, -500000, -500000, -250000, 862500, 1035000, -1000000, -750000⟩
    (.split 2 (948750)
      (.split 0 (-625000)
        (.leaf false [(7, 1, 2)])
        (.split 1 (-375000) (.leaf false []) (.leaf false [])))
      (.split 0 (-625000)
        (.split 1 (-375000) (.leaf false [(7, 1, 2)]) (.leaf false []))
        (.split 1 (-375000) (.leaf false []) (.leaf false []))))
    = true := by
  decide +kernel

lemma sub_84 : checkTree
    ⟨-625000, -500000, -500000, -250000, 862500, 948750, -500000, -250000⟩
    (.split 1 (-375000)
      (.split 3 (-375000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
      (.split 3 (-375000) (.leaf false [(8, 0, 2)]) (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_230 : checkTree
    ⟨-750000, -500000, -250000, 0, 1121250, 1207500, -500000, -250000⟩
    (.split 0 (-625000)
      (.split 1 (-125000)
        (.split 3 (-375000)
          (.leaf false [(4, 2, 1), (8, 0, 2)])
          (.leaf false [(4, 2, 1), (8, 0, 2)]))
        (.split 3 (-375000)
          (.leaf false [(4, 2, 1), (8, 0, 2)])
          (.leaf false [(4, 2, 1), (8, 0, 2)])))
      (.split 1 (-125000)
        (.split 3 (-375000)
          (.leaf false [(4, 2, 1)])
          (.split 2 (1164375) (.leaf false [(4, 2, 1)]) (.prune 2)))
        (.prune 2)))
    = true := by
  decide +kernel

lemma sub_330 : checkTree
    ⟨-1000000, -875000, -250000, 0, 862500, 948750, 250000, 500000⟩
    (.split 1 (-125000)
      (.split 3 (375000)
        (.split 2 (905625) (.prune 1) (.leaf false [(9, 0, 2), (138, 1, 2)]))
        (.split 2 (905625) (.prune 1) (.leaf false [(9, 0, 2), (138, 1, 2)])))
      (.split 3 (375000)
        (.leaf false [(9, 0, 2), (138, 1, 2)])
        (.leaf false [(9, 0, 2), (138, 1, 2)])))
    = true := by
  decide +kernel

lemma sub_378 : checkTree
    ⟨-500000, 0, -1000000, -500000, 862500, 1035000, 500000, 1000000⟩
    (.split 0 (-250000)
      (.split 1 (-750000)
        (.split 3 (750000) (.leaf true [(7, 2, 0)]) (.leaf true [(7, 2, 0)]))
        (.split 3 (750000)
          (.split 2 (948750)
            (.split 0 (-375000)
              (.split 1 (-625000)
                (.split 3 (625000) (.leaf true []) (.leaf true []))
                (.split 3 (625000) (.leaf true []) (.leaf true [])))
              (.split 1 (-625000) (.leaf false [(9, 1, 2)]) (.prune 3)))
            (.split 0 (-375000)
              (.split 1 (-625000) (.leaf true []) (.leaf false [(9, 1, 2), (16, 2, 1)]))
              (.split 1 (-625000) (.leaf true []) (.prune 3))))
          (.split 2 (948750)
            (.split 0 (-375000)
              (.split 1 (-625000) (.leaf true []) (.leaf true []))
              (.leaf true []))
            (.split 0 (-375000) (.leaf true []) (.leaf true [])))))
      (.split 1 (-750000)
        (.split 3 (750000) (.leaf true [(7, 2, 0)]) (.leaf true []))
        (.prune 3)))
    = true := by
  decide +kernel

lemma sub_393 : checkTree
    ⟨-750000, -500000, -750000, -500000, 1035000, 1121250, 0, 250000⟩
    (.split 0 (-625000)
      (.split 1 (-625000)
        (.split 3 (125000) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 0, 2)]))
        (.split 3 (125000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
      (.split 1 (-625000)
        (.split 3 (125000) (.leaf false [(8, 2, 0)]) (.leaf false [(8, 0, 2)]))
        (.split 3 (125000) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_485 : checkTree
    ⟨-500000, -250000, -750000, -500000, 1207500, 1380000, 0, 500000⟩
    (.split 3 (250000)
      (.split 2 (1293750)
        (.split 0 (-375000)
          (.split 1 (-625000)
            (.leaf true [(3, 2, 0)])
            (.split 3 (125000) (.leaf false [(4, 2, 1)]) (.leaf false [])))
          (.split 1 (-625000) (.leaf true [(3, 2, 0)]) (.prune 2)))
        (.split 0 (-375000)
          (.split 1 (-625000) (.leaf true [(3, 2, 0)]) (.prune 2))
          (.prune 2)))
      (.split 2 (1293750)
        (.split 0 (-375000)
          (.split 1 (-625000) (.leaf false []) (.leaf false [(4, 1, 2)]))
          (.split 1 (-625000) (.leaf false []) (.prune 2)))
        (.split 0 (-375000) (.split 1 (-625000) (.leaf false []) (.prune 2)) (.prune 2))))
    = true := by
  decide +kernel

lemma sub_569 : checkTree
    ⟨-1000000, -875000, 0, 250000, 1121250, 1207500, -750000, -500000⟩
    (.split 1 (125000)
      (.split 3 (-625000)
        (.leaf false [(8, 0, 2)])
        (.split 2 (1164375)
          (.split 0 (-937500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 0, 2)]))
          (.split 0 (-937500)
            (.split 1 (62500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
            (.leaf false [(8, 0, 2)]))))
      (.split 3 (-625000)
        (.split 2 (1164375) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.split 2 (1164375)
          (.leaf false [(8, 2, 1)])
          (.split 0 (-937500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 0, 2)])))))
    = true := by
  decide +kernel

lemma sub_598 : checkTree
    ⟨-875000, -750000, 375000, 500000, 1207500, 1293750, -750000, -500000⟩
    (.split 3 (-625000)
      (.split 2 (1250625) (.leaf false [(8, 0, 2)]) (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 2 (1250625)
        (.leaf false [(4, 0, 2), (8, 2, 1)])
        (.leaf false [(4, 0, 2), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_615 : checkTree
    ⟨-1000000, -875000, 125000, 250000, 1121250, 1207500, -375000, -250000⟩
    (.split 2 (1164375)
      (.split 0 (-937500)
        (.split 1 (187500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
        (.leaf false [(4, 0, 2), (8, 0, 2)]))
      (.split 0 (-937500)
        (.split 1 (187500)
          (.split 3 (-312500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
          (.split 3 (-312500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
        (.leaf false [(4, 0, 2), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_628 : checkTree
    ⟨-1000000, -875000, 250000, 500000, 1035000, 1121250, -250000, 0⟩
    (.split 1 (375000)
      (.split 3 (-125000)
        (.leaf false [(4, 0, 2), (8, 0, 2)])
        (.leaf false [(4, 1, 2), (9, 0, 2)]))
      (.split 3 (-125000)
        (.leaf false [(4, 0, 2), (8, 0, 2)])
        (.leaf false [(4, 1, 2), (9, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_712 : checkTree
    ⟨-1000000, -750000, 500000, 750000, 1293750, 1380000, -500000, -250000⟩
    (.split 0 (-875000)
      (.split 1 (625000) (.prune 0) (.prune 0))
      (.split 1 (625000)
        (.split 3 (-375000) (.leaf false [(4, 0, 2), (8, 0, 2)]) (.leaf false [(4, 0, 2)]))
        (.split 3 (-375000) (.leaf false [(4, 0, 2), (8, 0, 2)]) (.leaf false [(4, 0, 2)]))))
    = true := by
  decide +kernel

end Depth1.Cover.S14
end
