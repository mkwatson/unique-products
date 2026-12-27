/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Q7.CoverCheck

/-!
# Depth-2 cover certificate shard `S29`

Verified subtrees (`12` subtrees, kernel weight `432`) of the
4D depth-2 cover at `g = C`.
-/

@[expose] public section

namespace Depth1.Cover.S29

open Depth1.CoverCheck

lemma sub_256 : checkTree
    ⟨-875000, -750000, -250000, 0, 1207500, 1293750, -500000, -250000⟩
    (.split 1 (-125000)
      (.split 3 (-375000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)]))
      (.split 3 (-375000)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.split 2 (1250625)
          (.leaf false [(4, 2, 1), (8, 0, 2)])
          (.leaf false [(4, 2, 1), (8, 0, 2)]))))
    = true := by
  decide +kernel

lemma sub_276 : checkTree
    ⟨-500000, -250000, -750000, -500000, 1035000, 1207500, -1000000, -750000⟩
    (.split 2 (1121250)
      (.split 0 (-375000)
        (.split 1 (-625000) (.leaf false []) (.leaf false [(5, 2, 0)]))
        (.leaf false [(14, 2, 1)]))
      (.split 0 (-375000)
        (.split 1 (-625000) (.leaf false []) (.leaf false [(5, 2, 0)]))
        (.split 1 (-625000) (.leaf false []) (.prune 3))))
    = true := by
  decide +kernel

lemma sub_338 : checkTree
    ⟨-750000, -625000, -500000, -250000, 948750, 1035000, 250000, 500000⟩
    (.split 1 (-375000)
      (.split 3 (375000) (.leaf false [(9, 0, 2), (16, 2, 1)]) (.leaf false [(9, 0, 2)]))
      (.split 3 (375000) (.leaf false [(9, 0, 2), (16, 2, 1)]) (.leaf false [(9, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_479 : checkTree
    ⟨-750000, -500000, -250000, 0, 1207500, 1380000, 500000, 1000000⟩
    (.split 3 (750000)
      (.split 2 (1293750)
        (.split 0 (-625000)
          (.split 1 (-125000)
            (.split 3 (625000) (.leaf false [(2, 2, 0)]) (.leaf false [(2, 2, 1)]))
            (.split 3 (625000) (.leaf false [(2, 2, 1)]) (.leaf false [(2, 2, 1)])))
          (.prune 2))
        (.prune 2))
      (.split 2 (1293750)
        (.split 0 (-625000)
          (.split 1 (-125000) (.leaf false [(2, 2, 1), (17, 0, 2)]) (.leaf false [(2, 2, 1)]))
          (.prune 2))
        (.prune 2)))
    = true := by
  decide +kernel

lemma sub_493 : checkTree
    ⟨-750000, -500000, 0, 250000, 690000, 776250, -750000, -500000⟩
    (.split 0 (-625000)
      (.split 1 (125000)
        (.split 3 (-625000)
          (.leaf false [(8, 2, 0)])
          (.split 2 (733125)
            (.prune 1)
            (.split 0 (-687500) (.prune 1) (.leaf false [(8, 2, 0)]))))
        (.prune 1))
      (.split 1 (125000)
        (.split 3 (-625000)
          (.split 2 (733125)
            (.split 0 (-562500) (.leaf false [(8, 2, 0)]) (.prune 3))
            (.split 0 (-562500) (.leaf false [(8, 2, 0)]) (.prune 3)))
          (.split 2 (733125)
            (.split 0 (-562500) (.split 1 (62500) (.prune 1) (.prune 1)) (.prune 3))
            (.split 0 (-562500) (.leaf false [(8, 2, 0)]) (.prune 3))))
        (.split 3 (-625000)
          (.split 2 (733125)
            (.split 0 (-562500) (.prune 1) (.prune 3))
            (.leaf false [(8, 2, 0)]))
          (.split 2 (733125) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))))
    = true := by
  decide +kernel

lemma sub_520 : checkTree
    ⟨-750000, -500000, 250000, 500000, 690000, 862500, -500000, -250000⟩
    (.split 2 (776250)
      (.split 0 (-625000)
        (.prune 1)
        (.split 1 (375000)
          (.split 3 (-375000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
          (.prune 1)))
      (.split 0 (-625000)
        (.split 1 (375000)
          (.split 3 (-375000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
          (.split 3 (-375000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))
        (.split 1 (375000)
          (.split 3 (-375000) (.leaf false [(8, 2, 1)]) (.leaf false [(4, 2, 1), (8, 2, 1)]))
          (.split 3 (-375000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))))
    = true := by
  decide +kernel

lemma sub_524 : checkTree
    ⟨-1000000, -750000, 0, 250000, 862500, 948750, -500000, -250000⟩
    (.split 0 (-875000)
      (.split 1 (125000)
        (.split 3 (-375000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
        (.split 3 (-375000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))
      (.split 1 (125000)
        (.split 3 (-375000)
          (.split 2 (905625) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
          (.split 2 (905625) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)])))
        (.split 3 (-375000) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))))
    = true := by
  decide +kernel

lemma sub_588 : checkTree
    ⟨-1000000, -875000, 0, 125000, 1207500, 1293750, -750000, -500000⟩
    (.split 3 (-625000)
      (.leaf false [(8, 0, 2)])
      (.split 2 (1250625)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_608 : checkTree
    ⟨-1000000, -875000, 125000, 250000, 1035000, 1121250, -500000, -250000⟩
    (.split 3 (-375000)
      (.split 2 (1078125) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
      (.split 2 (1078125)
        (.split 0 (-937500) (.leaf false [(8, 2, 1)]) (.leaf false [(8, 2, 1)]))
        (.split 0 (-937500) (.leaf false [(8, 2, 1)]) (.leaf false [(4, 0, 2), (8, 2, 1)]))))
    = true := by
  decide +kernel

lemma sub_636 : checkTree
    ⟨-750000, -500000, 0, 250000, 1121250, 1207500, -250000, 0⟩
    (.split 0 (-625000)
      (.split 1 (125000)
        (.split 3 (-125000)
          (.split 2 (1164375) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 2, 1)]))
          (.leaf false [(4, 2, 1), (16, 0, 2)]))
        (.split 3 (-125000)
          (.split 2 (1164375) (.leaf false [(4, 2, 1)]) (.leaf false [(4, 2, 1)]))
          (.leaf false [(4, 1, 2)])))
      (.split 1 (125000)
        (.prune 2)
        (.split 3 (-125000)
          (.split 2 (1164375) (.leaf false [(4, 1, 2)]) (.prune 2))
          (.leaf false []))))
    = true := by
  decide +kernel

lemma sub_643 : checkTree
    ⟨-1000000, -875000, 0, 125000, 1207500, 1250625, -500000, -375000⟩
    (.split 0 (-937500)
      (.split 1 (62500)
        (.split 3 (-437500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)]))
        (.split 3 (-437500) (.leaf false [(8, 0, 2)]) (.leaf false [(8, 0, 2)])))
      (.split 1 (62500)
        (.leaf false [(4, 2, 1), (8, 0, 2)])
        (.leaf false [(4, 2, 1), (8, 0, 2)])))
    = true := by
  decide +kernel

lemma sub_789 : checkTree
    ⟨-750000, -500000, 0, 250000, 1207500, 1380000, 0, 500000⟩
    (.split 3 (250000)
      (.split 2 (1293750)
        (.split 0 (-625000)
          (.split 1 (125000)
            (.split 3 (125000) (.leaf false []) (.leaf false []))
            (.split 3 (125000) (.leaf false []) (.leaf false [(2, 2, 0)])))
          (.prune 2))
        (.prune 2))
      (.split 2 (1293750)
        (.split 0 (-625000)
          (.split 1 (125000)
            (.split 3 (375000) (.leaf false [(2, 2, 0)]) (.leaf false [(2, 2, 1)]))
            (.split 3 (375000) (.leaf false [(2, 2, 1)]) (.leaf false [(2, 2, 1)])))
          (.prune 2))
        (.prune 2)))
    = true := by
  decide +kernel

end Depth1.Cover.S29
end
