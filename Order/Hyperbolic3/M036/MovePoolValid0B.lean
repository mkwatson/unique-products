module
public import Order.Hyperbolic3.M036.MovePoolValidUtil
public import Order.Hyperbolic3.M036.MovePoolData0B

/-!
# Generated data: `ClusterTree` soundness shard `MovePoolValid0B` (scaling `α_0`, part `B`)

Generated data module certifying Bloch-anchor and leaf-matrix bounds for
`MovePoolData0B` via `decide +kernel`.
-/

@[expose] public section
namespace M036.MovePoolValid0B
set_option maxRecDepth 65536
open M036.MovePoolEngine M036.MovePoolValidUtil M036.MovePoolData0B

private theorem v_5_0_root :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [] tree_5_0 = true := by decide +kernel
theorem valid_5_0 :
    checkClusterNode (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] tree_5_0 = true :=
  v_5_0_root

private theorem v_5_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0] tree_5_1 = true := by decide +kernel
private theorem v_5_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1] tree_5_1 = true := by decide +kernel
private theorem v_5_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2] tree_5_1 = true := by decide +kernel
private theorem v_5_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3] tree_5_1 = true := by decide +kernel
theorem valid_5_1 :
    checkClusterNode (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] tree_5_1 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) v_5_1_0 v_5_1_1 v_5_1_2 v_5_1_3)

private theorem v_5_2_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0] tree_5_2 = true := by decide +kernel
private theorem v_5_2_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1] tree_5_2 = true := by decide +kernel
private theorem v_5_2_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2] tree_5_2 = true := by decide +kernel
private theorem v_5_2_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3] tree_5_2 = true := by decide +kernel
private theorem v_5_2_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0] tree_5_2 = true := by decide +kernel
private theorem v_5_2_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1] tree_5_2 = true := by decide +kernel
private theorem v_5_2_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2] tree_5_2 = true := by decide +kernel
private theorem v_5_2_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3] tree_5_2 = true := by decide +kernel
private theorem v_5_2_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0] tree_5_2 = true := by decide +kernel
private theorem v_5_2_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1] tree_5_2 = true := by decide +kernel
private theorem v_5_2_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2] tree_5_2 = true := by decide +kernel
private theorem v_5_2_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3] tree_5_2 = true := by decide +kernel
private theorem v_5_2_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0] tree_5_2 = true := by decide +kernel
private theorem v_5_2_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1] tree_5_2 = true := by decide +kernel
private theorem v_5_2_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2] tree_5_2 = true := by decide +kernel
private theorem v_5_2_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3] tree_5_2 = true := by decide +kernel
theorem valid_5_2 :
    checkClusterNode (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] tree_5_2 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) (checkClusterPath_split4 (p := [0]) (by decide +kernel) v_5_2_0_0 v_5_2_0_1 v_5_2_0_2 v_5_2_0_3) (checkClusterPath_split4 (p := [1]) (by decide +kernel) v_5_2_1_0 v_5_2_1_1 v_5_2_1_2 v_5_2_1_3) (checkClusterPath_split4 (p := [2]) (by decide +kernel) v_5_2_2_0 v_5_2_2_1 v_5_2_2_2 v_5_2_2_3) (checkClusterPath_split4 (p := [3]) (by decide +kernel) v_5_2_3_0 v_5_2_3_1 v_5_2_3_2 v_5_2_3_3))

private theorem v_5_3_0_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 0] tree_5_3 = true := by decide +kernel
private theorem v_5_3_0_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 1] tree_5_3 = true := by decide +kernel
private theorem v_5_3_0_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 2] tree_5_3 = true := by decide +kernel
private theorem v_5_3_0_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 3] tree_5_3 = true := by decide +kernel
private theorem v_5_3_0_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 0] tree_5_3 = true := by decide +kernel
private theorem v_5_3_0_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 1] tree_5_3 = true := by decide +kernel
private theorem v_5_3_0_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 2] tree_5_3 = true := by decide +kernel
private theorem v_5_3_0_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 3] tree_5_3 = true := by decide +kernel
private theorem v_5_3_0_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 0] tree_5_3 = true := by decide +kernel
private theorem v_5_3_0_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 1] tree_5_3 = true := by decide +kernel
private theorem v_5_3_0_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 2] tree_5_3 = true := by decide +kernel
private theorem v_5_3_0_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 3] tree_5_3 = true := by decide +kernel
private theorem v_5_3_0_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 0] tree_5_3 = true := by decide +kernel
private theorem v_5_3_0_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 1] tree_5_3 = true := by decide +kernel
private theorem v_5_3_0_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 2] tree_5_3 = true := by decide +kernel
private theorem v_5_3_0_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 3] tree_5_3 = true := by decide +kernel
private theorem v_5_3_1_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 0] tree_5_3 = true := by decide +kernel
private theorem v_5_3_1_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 1] tree_5_3 = true := by decide +kernel
private theorem v_5_3_1_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 2] tree_5_3 = true := by decide +kernel
private theorem v_5_3_1_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 3] tree_5_3 = true := by decide +kernel
private theorem v_5_3_1_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 0] tree_5_3 = true := by decide +kernel
private theorem v_5_3_1_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 1] tree_5_3 = true := by decide +kernel
private theorem v_5_3_1_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 2] tree_5_3 = true := by decide +kernel
private theorem v_5_3_1_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 3] tree_5_3 = true := by decide +kernel
private theorem v_5_3_1_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 0] tree_5_3 = true := by decide +kernel
private theorem v_5_3_1_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 1] tree_5_3 = true := by decide +kernel
private theorem v_5_3_1_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 2] tree_5_3 = true := by decide +kernel
private theorem v_5_3_1_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 3] tree_5_3 = true := by decide +kernel
private theorem v_5_3_1_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 0] tree_5_3 = true := by decide +kernel
private theorem v_5_3_1_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 1] tree_5_3 = true := by decide +kernel
private theorem v_5_3_1_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 2] tree_5_3 = true := by decide +kernel
private theorem v_5_3_1_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 3] tree_5_3 = true := by decide +kernel
private theorem v_5_3_2_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 0] tree_5_3 = true := by decide +kernel
private theorem v_5_3_2_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 1] tree_5_3 = true := by decide +kernel
private theorem v_5_3_2_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 2] tree_5_3 = true := by decide +kernel
private theorem v_5_3_2_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 3] tree_5_3 = true := by decide +kernel
private theorem v_5_3_2_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 0] tree_5_3 = true := by decide +kernel
private theorem v_5_3_2_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 1] tree_5_3 = true := by decide +kernel
private theorem v_5_3_2_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 2] tree_5_3 = true := by decide +kernel
private theorem v_5_3_2_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 3] tree_5_3 = true := by decide +kernel
private theorem v_5_3_2_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 0] tree_5_3 = true := by decide +kernel
private theorem v_5_3_2_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 1] tree_5_3 = true := by decide +kernel
private theorem v_5_3_2_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 2] tree_5_3 = true := by decide +kernel
private theorem v_5_3_2_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 3] tree_5_3 = true := by decide +kernel
private theorem v_5_3_2_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 0] tree_5_3 = true := by decide +kernel
private theorem v_5_3_2_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 1] tree_5_3 = true := by decide +kernel
private theorem v_5_3_2_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 2] tree_5_3 = true := by decide +kernel
private theorem v_5_3_2_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 3] tree_5_3 = true := by decide +kernel
private theorem v_5_3_3_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 0] tree_5_3 = true := by decide +kernel
private theorem v_5_3_3_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 1] tree_5_3 = true := by decide +kernel
private theorem v_5_3_3_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 2] tree_5_3 = true := by decide +kernel
private theorem v_5_3_3_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 3] tree_5_3 = true := by decide +kernel
private theorem v_5_3_3_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 0] tree_5_3 = true := by decide +kernel
private theorem v_5_3_3_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 1] tree_5_3 = true := by decide +kernel
private theorem v_5_3_3_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 2] tree_5_3 = true := by decide +kernel
private theorem v_5_3_3_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 3] tree_5_3 = true := by decide +kernel
private theorem v_5_3_3_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 0] tree_5_3 = true := by decide +kernel
private theorem v_5_3_3_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 1] tree_5_3 = true := by decide +kernel
private theorem v_5_3_3_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 2] tree_5_3 = true := by decide +kernel
private theorem v_5_3_3_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 3] tree_5_3 = true := by decide +kernel
private theorem v_5_3_3_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 0] tree_5_3 = true := by decide +kernel
private theorem v_5_3_3_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 1] tree_5_3 = true := by decide +kernel
private theorem v_5_3_3_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 2] tree_5_3 = true := by decide +kernel
private theorem v_5_3_3_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 3] tree_5_3 = true := by decide +kernel
theorem valid_5_3 :
    checkClusterNode (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] tree_5_3 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) (checkClusterPath_split4 (p := [0]) (by decide +kernel) (checkClusterPath_split4 (p := [0, 0]) (by decide +kernel) v_5_3_0_0_0 v_5_3_0_0_1 v_5_3_0_0_2 v_5_3_0_0_3) (checkClusterPath_split4 (p := [0, 1]) (by decide +kernel) v_5_3_0_1_0 v_5_3_0_1_1 v_5_3_0_1_2 v_5_3_0_1_3) (checkClusterPath_split4 (p := [0, 2]) (by decide +kernel) v_5_3_0_2_0 v_5_3_0_2_1 v_5_3_0_2_2 v_5_3_0_2_3) (checkClusterPath_split4 (p := [0, 3]) (by decide +kernel) v_5_3_0_3_0 v_5_3_0_3_1 v_5_3_0_3_2 v_5_3_0_3_3)) (checkClusterPath_split4 (p := [1]) (by decide +kernel) (checkClusterPath_split4 (p := [1, 0]) (by decide +kernel) v_5_3_1_0_0 v_5_3_1_0_1 v_5_3_1_0_2 v_5_3_1_0_3) (checkClusterPath_split4 (p := [1, 1]) (by decide +kernel) v_5_3_1_1_0 v_5_3_1_1_1 v_5_3_1_1_2 v_5_3_1_1_3) (checkClusterPath_split4 (p := [1, 2]) (by decide +kernel) v_5_3_1_2_0 v_5_3_1_2_1 v_5_3_1_2_2 v_5_3_1_2_3) (checkClusterPath_split4 (p := [1, 3]) (by decide +kernel) v_5_3_1_3_0 v_5_3_1_3_1 v_5_3_1_3_2 v_5_3_1_3_3)) (checkClusterPath_split4 (p := [2]) (by decide +kernel) (checkClusterPath_split4 (p := [2, 0]) (by decide +kernel) v_5_3_2_0_0 v_5_3_2_0_1 v_5_3_2_0_2 v_5_3_2_0_3) (checkClusterPath_split4 (p := [2, 1]) (by decide +kernel) v_5_3_2_1_0 v_5_3_2_1_1 v_5_3_2_1_2 v_5_3_2_1_3) (checkClusterPath_split4 (p := [2, 2]) (by decide +kernel) v_5_3_2_2_0 v_5_3_2_2_1 v_5_3_2_2_2 v_5_3_2_2_3) (checkClusterPath_split4 (p := [2, 3]) (by decide +kernel) v_5_3_2_3_0 v_5_3_2_3_1 v_5_3_2_3_2 v_5_3_2_3_3)) (checkClusterPath_split4 (p := [3]) (by decide +kernel) (checkClusterPath_split4 (p := [3, 0]) (by decide +kernel) v_5_3_3_0_0 v_5_3_3_0_1 v_5_3_3_0_2 v_5_3_3_0_3) (checkClusterPath_split4 (p := [3, 1]) (by decide +kernel) v_5_3_3_1_0 v_5_3_3_1_1 v_5_3_3_1_2 v_5_3_3_1_3) (checkClusterPath_split4 (p := [3, 2]) (by decide +kernel) v_5_3_3_2_0 v_5_3_3_2_1 v_5_3_3_2_2 v_5_3_3_2_3) (checkClusterPath_split4 (p := [3, 3]) (by decide +kernel) v_5_3_3_3_0 v_5_3_3_3_1 v_5_3_3_3_2 v_5_3_3_3_3)))

private theorem v_5_4_0_0_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 0, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_0_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 0, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_0_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 0, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_0_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 0, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_0_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 1, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_0_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 1, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_0_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 1, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_0_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 1, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_0_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 2, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_0_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 2, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_0_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 2, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_0_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 2, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_0_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 3, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_0_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 3, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_0_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 3, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_0_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 3, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_1_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 0, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_1_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 0, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_1_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 0, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_1_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 0, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_1_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 1, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_1_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 1, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_1_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 1, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_1_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 1, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_1_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 2, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_1_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 2, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_1_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 2, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_1_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 2, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_1_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 3, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_1_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 3, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_1_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 3, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_1_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 3, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_2_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 0, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_2_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 0, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_2_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 0, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_2_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 0, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_2_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 1, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_2_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 1, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_2_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 1, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_2_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 1, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_2_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 2, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_2_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 2, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_2_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 2, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_2_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 2, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_2_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 3, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_2_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 3, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_2_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 3, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_2_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 3, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_3_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 0, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_3_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 0, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_3_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 0, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_3_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 0, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_3_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 1, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_3_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 1, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_3_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 1, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_3_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 1, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_3_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 2, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_3_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 2, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_3_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 2, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_3_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 2, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_3_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 3, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_3_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 3, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_3_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 3, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_0_3_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 3, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_0_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 0, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_0_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 0, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_0_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 0, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_0_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 0, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_0_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 1, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_0_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 1, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_0_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 1, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_0_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 1, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_0_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 2, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_0_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 2, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_0_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 2, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_0_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 2, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_0_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 3, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_0_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 3, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_0_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 3, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_0_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 3, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_1_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 0, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_1_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 0, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_1_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 0, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_1_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 0, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_1_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 1, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_1_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 1, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_1_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 1, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_1_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 1, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_1_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 2, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_1_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 2, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_1_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 2, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_1_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 2, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_1_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 3, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_1_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 3, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_1_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 3, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_1_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 3, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_2_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 0, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_2_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 0, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_2_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 0, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_2_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 0, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_2_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 1, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_2_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 1, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_2_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 1, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_2_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 1, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_2_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 2, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_2_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 2, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_2_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 2, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_2_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 2, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_2_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 3, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_2_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 3, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_2_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 3, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_2_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 3, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_3_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 0, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_3_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 0, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_3_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 0, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_3_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 0, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_3_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 1, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_3_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 1, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_3_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 1, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_3_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 1, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_3_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 2, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_3_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 2, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_3_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 2, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_3_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 2, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_3_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 3, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_3_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 3, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_3_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 3, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_1_3_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 3, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_0_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 0, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_0_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 0, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_0_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 0, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_0_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 0, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_0_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 1, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_0_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 1, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_0_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 1, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_0_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 1, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_0_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 2, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_0_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 2, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_0_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 2, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_0_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 2, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_0_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 3, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_0_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 3, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_0_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 3, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_0_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 3, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_1_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 0, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_1_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 0, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_1_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 0, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_1_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 0, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_1_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 1, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_1_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 1, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_1_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 1, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_1_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 1, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_1_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 2, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_1_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 2, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_1_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 2, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_1_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 2, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_1_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 3, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_1_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 3, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_1_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 3, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_1_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 3, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_2_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 0, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_2_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 0, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_2_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 0, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_2_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 0, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_2_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 1, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_2_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 1, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_2_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 1, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_2_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 1, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_2_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 2, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_2_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 2, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_2_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 2, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_2_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 2, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_2_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 3, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_2_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 3, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_2_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 3, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_2_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 3, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_3_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 0, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_3_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 0, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_3_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 0, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_3_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 0, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_3_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 1, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_3_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 1, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_3_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 1, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_3_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 1, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_3_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 2, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_3_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 2, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_3_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 2, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_3_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 2, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_3_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 3, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_3_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 3, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_3_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 3, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_2_3_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 3, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_0_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 0, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_0_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 0, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_0_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 0, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_0_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 0, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_0_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 1, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_0_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 1, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_0_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 1, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_0_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 1, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_0_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 2, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_0_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 2, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_0_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 2, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_0_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 2, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_0_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 3, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_0_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 3, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_0_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 3, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_0_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 3, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_1_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 0, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_1_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 0, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_1_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 0, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_1_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 0, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_1_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 1, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_1_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 1, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_1_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 1, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_1_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 1, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_1_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 2, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_1_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 2, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_1_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 2, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_1_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 2, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_1_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 3, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_1_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 3, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_1_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 3, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_1_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 3, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_2_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 0, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_2_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 0, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_2_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 0, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_2_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 0, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_2_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 1, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_2_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 1, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_2_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 1, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_2_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 1, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_2_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 2, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_2_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 2, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_2_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 2, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_2_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 2, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_2_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 3, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_2_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 3, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_2_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 3, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_2_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 3, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_3_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 0, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_3_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 0, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_3_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 0, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_3_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 0, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_3_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 1, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_3_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 1, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_3_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 1, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_3_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 1, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_3_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 2, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_3_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 2, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_3_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 2, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_3_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 2, 3] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_3_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 3, 0] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_3_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 3, 1] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_3_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 3, 2] tree_5_4 = true := by decide +kernel
private theorem v_5_4_3_3_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 3, 3] tree_5_4 = true := by decide +kernel
theorem valid_5_4 :
    checkClusterNode (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] tree_5_4 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) (checkClusterPath_split4 (p := [0]) (by decide +kernel) (checkClusterPath_split4 (p := [0, 0]) (by decide +kernel) (checkClusterPath_split4 (p := [0, 0, 0]) (by decide +kernel) v_5_4_0_0_0_0 v_5_4_0_0_0_1 v_5_4_0_0_0_2 v_5_4_0_0_0_3) (checkClusterPath_split4 (p := [0, 0, 1]) (by decide +kernel) v_5_4_0_0_1_0 v_5_4_0_0_1_1 v_5_4_0_0_1_2 v_5_4_0_0_1_3) (checkClusterPath_split4 (p := [0, 0, 2]) (by decide +kernel) v_5_4_0_0_2_0 v_5_4_0_0_2_1 v_5_4_0_0_2_2 v_5_4_0_0_2_3) (checkClusterPath_split4 (p := [0, 0, 3]) (by decide +kernel) v_5_4_0_0_3_0 v_5_4_0_0_3_1 v_5_4_0_0_3_2 v_5_4_0_0_3_3)) (checkClusterPath_split4 (p := [0, 1]) (by decide +kernel) (checkClusterPath_split4 (p := [0, 1, 0]) (by decide +kernel) v_5_4_0_1_0_0 v_5_4_0_1_0_1 v_5_4_0_1_0_2 v_5_4_0_1_0_3) (checkClusterPath_split4 (p := [0, 1, 1]) (by decide +kernel) v_5_4_0_1_1_0 v_5_4_0_1_1_1 v_5_4_0_1_1_2 v_5_4_0_1_1_3) (checkClusterPath_split4 (p := [0, 1, 2]) (by decide +kernel) v_5_4_0_1_2_0 v_5_4_0_1_2_1 v_5_4_0_1_2_2 v_5_4_0_1_2_3) (checkClusterPath_split4 (p := [0, 1, 3]) (by decide +kernel) v_5_4_0_1_3_0 v_5_4_0_1_3_1 v_5_4_0_1_3_2 v_5_4_0_1_3_3)) (checkClusterPath_split4 (p := [0, 2]) (by decide +kernel) (checkClusterPath_split4 (p := [0, 2, 0]) (by decide +kernel) v_5_4_0_2_0_0 v_5_4_0_2_0_1 v_5_4_0_2_0_2 v_5_4_0_2_0_3) (checkClusterPath_split4 (p := [0, 2, 1]) (by decide +kernel) v_5_4_0_2_1_0 v_5_4_0_2_1_1 v_5_4_0_2_1_2 v_5_4_0_2_1_3) (checkClusterPath_split4 (p := [0, 2, 2]) (by decide +kernel) v_5_4_0_2_2_0 v_5_4_0_2_2_1 v_5_4_0_2_2_2 v_5_4_0_2_2_3) (checkClusterPath_split4 (p := [0, 2, 3]) (by decide +kernel) v_5_4_0_2_3_0 v_5_4_0_2_3_1 v_5_4_0_2_3_2 v_5_4_0_2_3_3)) (checkClusterPath_split4 (p := [0, 3]) (by decide +kernel) (checkClusterPath_split4 (p := [0, 3, 0]) (by decide +kernel) v_5_4_0_3_0_0 v_5_4_0_3_0_1 v_5_4_0_3_0_2 v_5_4_0_3_0_3) (checkClusterPath_split4 (p := [0, 3, 1]) (by decide +kernel) v_5_4_0_3_1_0 v_5_4_0_3_1_1 v_5_4_0_3_1_2 v_5_4_0_3_1_3) (checkClusterPath_split4 (p := [0, 3, 2]) (by decide +kernel) v_5_4_0_3_2_0 v_5_4_0_3_2_1 v_5_4_0_3_2_2 v_5_4_0_3_2_3) (checkClusterPath_split4 (p := [0, 3, 3]) (by decide +kernel) v_5_4_0_3_3_0 v_5_4_0_3_3_1 v_5_4_0_3_3_2 v_5_4_0_3_3_3))) (checkClusterPath_split4 (p := [1]) (by decide +kernel) (checkClusterPath_split4 (p := [1, 0]) (by decide +kernel) (checkClusterPath_split4 (p := [1, 0, 0]) (by decide +kernel) v_5_4_1_0_0_0 v_5_4_1_0_0_1 v_5_4_1_0_0_2 v_5_4_1_0_0_3) (checkClusterPath_split4 (p := [1, 0, 1]) (by decide +kernel) v_5_4_1_0_1_0 v_5_4_1_0_1_1 v_5_4_1_0_1_2 v_5_4_1_0_1_3) (checkClusterPath_split4 (p := [1, 0, 2]) (by decide +kernel) v_5_4_1_0_2_0 v_5_4_1_0_2_1 v_5_4_1_0_2_2 v_5_4_1_0_2_3) (checkClusterPath_split4 (p := [1, 0, 3]) (by decide +kernel) v_5_4_1_0_3_0 v_5_4_1_0_3_1 v_5_4_1_0_3_2 v_5_4_1_0_3_3)) (checkClusterPath_split4 (p := [1, 1]) (by decide +kernel) (checkClusterPath_split4 (p := [1, 1, 0]) (by decide +kernel) v_5_4_1_1_0_0 v_5_4_1_1_0_1 v_5_4_1_1_0_2 v_5_4_1_1_0_3) (checkClusterPath_split4 (p := [1, 1, 1]) (by decide +kernel) v_5_4_1_1_1_0 v_5_4_1_1_1_1 v_5_4_1_1_1_2 v_5_4_1_1_1_3) (checkClusterPath_split4 (p := [1, 1, 2]) (by decide +kernel) v_5_4_1_1_2_0 v_5_4_1_1_2_1 v_5_4_1_1_2_2 v_5_4_1_1_2_3) (checkClusterPath_split4 (p := [1, 1, 3]) (by decide +kernel) v_5_4_1_1_3_0 v_5_4_1_1_3_1 v_5_4_1_1_3_2 v_5_4_1_1_3_3)) (checkClusterPath_split4 (p := [1, 2]) (by decide +kernel) (checkClusterPath_split4 (p := [1, 2, 0]) (by decide +kernel) v_5_4_1_2_0_0 v_5_4_1_2_0_1 v_5_4_1_2_0_2 v_5_4_1_2_0_3) (checkClusterPath_split4 (p := [1, 2, 1]) (by decide +kernel) v_5_4_1_2_1_0 v_5_4_1_2_1_1 v_5_4_1_2_1_2 v_5_4_1_2_1_3) (checkClusterPath_split4 (p := [1, 2, 2]) (by decide +kernel) v_5_4_1_2_2_0 v_5_4_1_2_2_1 v_5_4_1_2_2_2 v_5_4_1_2_2_3) (checkClusterPath_split4 (p := [1, 2, 3]) (by decide +kernel) v_5_4_1_2_3_0 v_5_4_1_2_3_1 v_5_4_1_2_3_2 v_5_4_1_2_3_3)) (checkClusterPath_split4 (p := [1, 3]) (by decide +kernel) (checkClusterPath_split4 (p := [1, 3, 0]) (by decide +kernel) v_5_4_1_3_0_0 v_5_4_1_3_0_1 v_5_4_1_3_0_2 v_5_4_1_3_0_3) (checkClusterPath_split4 (p := [1, 3, 1]) (by decide +kernel) v_5_4_1_3_1_0 v_5_4_1_3_1_1 v_5_4_1_3_1_2 v_5_4_1_3_1_3) (checkClusterPath_split4 (p := [1, 3, 2]) (by decide +kernel) v_5_4_1_3_2_0 v_5_4_1_3_2_1 v_5_4_1_3_2_2 v_5_4_1_3_2_3) (checkClusterPath_split4 (p := [1, 3, 3]) (by decide +kernel) v_5_4_1_3_3_0 v_5_4_1_3_3_1 v_5_4_1_3_3_2 v_5_4_1_3_3_3))) (checkClusterPath_split4 (p := [2]) (by decide +kernel) (checkClusterPath_split4 (p := [2, 0]) (by decide +kernel) (checkClusterPath_split4 (p := [2, 0, 0]) (by decide +kernel) v_5_4_2_0_0_0 v_5_4_2_0_0_1 v_5_4_2_0_0_2 v_5_4_2_0_0_3) (checkClusterPath_split4 (p := [2, 0, 1]) (by decide +kernel) v_5_4_2_0_1_0 v_5_4_2_0_1_1 v_5_4_2_0_1_2 v_5_4_2_0_1_3) (checkClusterPath_split4 (p := [2, 0, 2]) (by decide +kernel) v_5_4_2_0_2_0 v_5_4_2_0_2_1 v_5_4_2_0_2_2 v_5_4_2_0_2_3) (checkClusterPath_split4 (p := [2, 0, 3]) (by decide +kernel) v_5_4_2_0_3_0 v_5_4_2_0_3_1 v_5_4_2_0_3_2 v_5_4_2_0_3_3)) (checkClusterPath_split4 (p := [2, 1]) (by decide +kernel) (checkClusterPath_split4 (p := [2, 1, 0]) (by decide +kernel) v_5_4_2_1_0_0 v_5_4_2_1_0_1 v_5_4_2_1_0_2 v_5_4_2_1_0_3) (checkClusterPath_split4 (p := [2, 1, 1]) (by decide +kernel) v_5_4_2_1_1_0 v_5_4_2_1_1_1 v_5_4_2_1_1_2 v_5_4_2_1_1_3) (checkClusterPath_split4 (p := [2, 1, 2]) (by decide +kernel) v_5_4_2_1_2_0 v_5_4_2_1_2_1 v_5_4_2_1_2_2 v_5_4_2_1_2_3) (checkClusterPath_split4 (p := [2, 1, 3]) (by decide +kernel) v_5_4_2_1_3_0 v_5_4_2_1_3_1 v_5_4_2_1_3_2 v_5_4_2_1_3_3)) (checkClusterPath_split4 (p := [2, 2]) (by decide +kernel) (checkClusterPath_split4 (p := [2, 2, 0]) (by decide +kernel) v_5_4_2_2_0_0 v_5_4_2_2_0_1 v_5_4_2_2_0_2 v_5_4_2_2_0_3) (checkClusterPath_split4 (p := [2, 2, 1]) (by decide +kernel) v_5_4_2_2_1_0 v_5_4_2_2_1_1 v_5_4_2_2_1_2 v_5_4_2_2_1_3) (checkClusterPath_split4 (p := [2, 2, 2]) (by decide +kernel) v_5_4_2_2_2_0 v_5_4_2_2_2_1 v_5_4_2_2_2_2 v_5_4_2_2_2_3) (checkClusterPath_split4 (p := [2, 2, 3]) (by decide +kernel) v_5_4_2_2_3_0 v_5_4_2_2_3_1 v_5_4_2_2_3_2 v_5_4_2_2_3_3)) (checkClusterPath_split4 (p := [2, 3]) (by decide +kernel) (checkClusterPath_split4 (p := [2, 3, 0]) (by decide +kernel) v_5_4_2_3_0_0 v_5_4_2_3_0_1 v_5_4_2_3_0_2 v_5_4_2_3_0_3) (checkClusterPath_split4 (p := [2, 3, 1]) (by decide +kernel) v_5_4_2_3_1_0 v_5_4_2_3_1_1 v_5_4_2_3_1_2 v_5_4_2_3_1_3) (checkClusterPath_split4 (p := [2, 3, 2]) (by decide +kernel) v_5_4_2_3_2_0 v_5_4_2_3_2_1 v_5_4_2_3_2_2 v_5_4_2_3_2_3) (checkClusterPath_split4 (p := [2, 3, 3]) (by decide +kernel) v_5_4_2_3_3_0 v_5_4_2_3_3_1 v_5_4_2_3_3_2 v_5_4_2_3_3_3))) (checkClusterPath_split4 (p := [3]) (by decide +kernel) (checkClusterPath_split4 (p := [3, 0]) (by decide +kernel) (checkClusterPath_split4 (p := [3, 0, 0]) (by decide +kernel) v_5_4_3_0_0_0 v_5_4_3_0_0_1 v_5_4_3_0_0_2 v_5_4_3_0_0_3) (checkClusterPath_split4 (p := [3, 0, 1]) (by decide +kernel) v_5_4_3_0_1_0 v_5_4_3_0_1_1 v_5_4_3_0_1_2 v_5_4_3_0_1_3) (checkClusterPath_split4 (p := [3, 0, 2]) (by decide +kernel) v_5_4_3_0_2_0 v_5_4_3_0_2_1 v_5_4_3_0_2_2 v_5_4_3_0_2_3) (checkClusterPath_split4 (p := [3, 0, 3]) (by decide +kernel) v_5_4_3_0_3_0 v_5_4_3_0_3_1 v_5_4_3_0_3_2 v_5_4_3_0_3_3)) (checkClusterPath_split4 (p := [3, 1]) (by decide +kernel) (checkClusterPath_split4 (p := [3, 1, 0]) (by decide +kernel) v_5_4_3_1_0_0 v_5_4_3_1_0_1 v_5_4_3_1_0_2 v_5_4_3_1_0_3) (checkClusterPath_split4 (p := [3, 1, 1]) (by decide +kernel) v_5_4_3_1_1_0 v_5_4_3_1_1_1 v_5_4_3_1_1_2 v_5_4_3_1_1_3) (checkClusterPath_split4 (p := [3, 1, 2]) (by decide +kernel) v_5_4_3_1_2_0 v_5_4_3_1_2_1 v_5_4_3_1_2_2 v_5_4_3_1_2_3) (checkClusterPath_split4 (p := [3, 1, 3]) (by decide +kernel) v_5_4_3_1_3_0 v_5_4_3_1_3_1 v_5_4_3_1_3_2 v_5_4_3_1_3_3)) (checkClusterPath_split4 (p := [3, 2]) (by decide +kernel) (checkClusterPath_split4 (p := [3, 2, 0]) (by decide +kernel) v_5_4_3_2_0_0 v_5_4_3_2_0_1 v_5_4_3_2_0_2 v_5_4_3_2_0_3) (checkClusterPath_split4 (p := [3, 2, 1]) (by decide +kernel) v_5_4_3_2_1_0 v_5_4_3_2_1_1 v_5_4_3_2_1_2 v_5_4_3_2_1_3) (checkClusterPath_split4 (p := [3, 2, 2]) (by decide +kernel) v_5_4_3_2_2_0 v_5_4_3_2_2_1 v_5_4_3_2_2_2 v_5_4_3_2_2_3) (checkClusterPath_split4 (p := [3, 2, 3]) (by decide +kernel) v_5_4_3_2_3_0 v_5_4_3_2_3_1 v_5_4_3_2_3_2 v_5_4_3_2_3_3)) (checkClusterPath_split4 (p := [3, 3]) (by decide +kernel) (checkClusterPath_split4 (p := [3, 3, 0]) (by decide +kernel) v_5_4_3_3_0_0 v_5_4_3_3_0_1 v_5_4_3_3_0_2 v_5_4_3_3_0_3) (checkClusterPath_split4 (p := [3, 3, 1]) (by decide +kernel) v_5_4_3_3_1_0 v_5_4_3_3_1_1 v_5_4_3_3_1_2 v_5_4_3_3_1_3) (checkClusterPath_split4 (p := [3, 3, 2]) (by decide +kernel) v_5_4_3_3_2_0 v_5_4_3_3_2_1 v_5_4_3_3_2_2 v_5_4_3_3_2_3) (checkClusterPath_split4 (p := [3, 3, 3]) (by decide +kernel) v_5_4_3_3_3_0 v_5_4_3_3_3_1 v_5_4_3_3_3_2 v_5_4_3_3_3_3))))

private theorem v_5_5_0_0_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 0, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_0_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 0, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_0_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 0, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_0_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 0, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_0_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 1, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_0_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 1, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_0_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 1, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_0_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 1, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_0_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 2, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_0_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 2, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_0_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 2, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_0_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 2, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_0_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 3, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_0_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 3, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_0_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 3, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_0_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 3, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_1_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 0, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_1_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 0, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_1_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 0, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_1_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 0, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_1_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 1, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_1_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 1, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_1_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 1, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_1_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 1, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_1_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 2, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_1_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 2, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_1_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 2, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_1_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 2, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_1_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 3, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_1_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 3, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_1_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 3, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_1_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 3, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_2_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 0, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_2_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 0, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_2_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 0, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_2_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 0, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_2_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 1, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_2_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 1, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_2_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 1, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_2_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 1, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_2_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 2, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_2_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 2, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_2_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 2, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_2_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 2, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_2_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 3, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_2_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 3, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_2_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 3, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_2_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 3, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_3_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 0, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_3_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 0, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_3_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 0, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_3_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 0, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_3_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 1, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_3_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 1, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_3_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 1, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_3_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 1, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_3_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 2, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_3_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 2, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_3_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 2, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_3_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 2, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_3_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 3, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_3_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 3, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_3_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 3, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_0_3_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 3, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_0_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 0, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_0_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 0, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_0_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 0, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_0_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 0, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_0_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 1, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_0_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 1, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_0_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 1, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_0_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 1, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_0_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 2, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_0_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 2, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_0_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 2, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_0_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 2, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_0_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 3, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_0_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 3, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_0_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 3, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_0_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 3, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_1_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 0, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_1_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 0, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_1_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 0, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_1_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 0, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_1_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 1, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_1_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 1, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_1_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 1, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_1_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 1, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_1_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 2, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_1_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 2, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_1_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 2, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_1_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 2, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_1_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 3, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_1_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 3, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_1_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 3, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_1_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 3, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_2_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 0, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_2_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 0, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_2_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 0, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_2_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 0, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_2_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 1, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_2_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 1, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_2_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 1, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_2_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 1, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_2_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 2, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_2_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 2, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_2_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 2, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_2_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 2, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_2_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 3, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_2_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 3, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_2_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 3, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_2_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 3, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_3_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 0, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_3_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 0, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_3_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 0, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_3_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 0, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_3_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 1, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_3_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 1, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_3_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 1, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_3_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 1, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_3_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 2, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_3_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 2, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_3_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 2, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_3_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 2, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_3_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 3, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_3_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 3, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_3_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 3, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_1_3_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 3, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_0_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 0, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_0_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 0, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_0_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 0, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_0_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 0, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_0_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 1, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_0_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 1, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_0_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 1, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_0_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 1, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_0_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 2, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_0_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 2, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_0_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 2, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_0_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 2, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_0_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 3, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_0_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 3, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_0_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 3, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_0_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 3, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_1_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 0, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_1_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 0, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_1_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 0, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_1_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 0, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_1_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 1, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_1_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 1, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_1_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 1, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_1_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 1, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_1_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 2, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_1_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 2, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_1_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 2, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_1_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 2, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_1_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 3, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_1_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 3, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_1_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 3, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_1_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 3, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_2_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 0, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_2_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 0, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_2_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 0, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_2_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 0, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_2_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 1, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_2_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 1, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_2_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 1, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_2_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 1, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_2_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 2, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_2_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 2, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_2_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 2, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_2_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 2, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_2_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 3, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_2_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 3, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_2_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 3, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_2_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 3, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_3_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 0, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_3_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 0, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_3_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 0, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_3_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 0, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_3_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 1, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_3_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 1, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_3_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 1, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_3_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 1, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_3_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 2, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_3_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 2, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_3_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 2, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_3_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 2, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_3_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 3, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_3_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 3, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_3_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 3, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_2_3_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 3, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_0_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 0, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_0_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 0, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_0_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 0, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_0_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 0, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_0_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 1, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_0_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 1, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_0_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 1, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_0_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 1, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_0_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 2, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_0_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 2, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_0_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 2, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_0_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 2, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_0_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 3, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_0_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 3, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_0_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 3, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_0_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 3, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_1_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 0, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_1_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 0, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_1_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 0, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_1_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 0, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_1_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 1, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_1_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 1, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_1_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 1, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_1_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 1, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_1_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 2, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_1_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 2, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_1_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 2, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_1_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 2, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_1_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 3, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_1_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 3, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_1_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 3, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_1_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 3, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_2_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 0, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_2_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 0, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_2_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 0, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_2_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 0, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_2_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 1, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_2_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 1, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_2_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 1, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_2_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 1, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_2_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 2, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_2_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 2, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_2_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 2, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_2_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 2, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_2_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 3, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_2_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 3, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_2_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 3, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_2_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 3, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_3_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 0, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_3_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 0, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_3_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 0, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_3_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 0, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_3_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 1, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_3_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 1, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_3_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 1, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_3_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 1, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_3_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 2, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_3_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 2, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_3_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 2, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_3_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 2, 3] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_3_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 3, 0] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_3_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 3, 1] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_3_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 3, 2] tree_5_5 = true := by decide +kernel
private theorem v_5_5_3_3_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 3, 3] tree_5_5 = true := by decide +kernel
theorem valid_5_5 :
    checkClusterNode (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] tree_5_5 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) (checkClusterPath_split4 (p := [0]) (by decide +kernel) (checkClusterPath_split4 (p := [0, 0]) (by decide +kernel) (checkClusterPath_split4 (p := [0, 0, 0]) (by decide +kernel) v_5_5_0_0_0_0 v_5_5_0_0_0_1 v_5_5_0_0_0_2 v_5_5_0_0_0_3) (checkClusterPath_split4 (p := [0, 0, 1]) (by decide +kernel) v_5_5_0_0_1_0 v_5_5_0_0_1_1 v_5_5_0_0_1_2 v_5_5_0_0_1_3) (checkClusterPath_split4 (p := [0, 0, 2]) (by decide +kernel) v_5_5_0_0_2_0 v_5_5_0_0_2_1 v_5_5_0_0_2_2 v_5_5_0_0_2_3) (checkClusterPath_split4 (p := [0, 0, 3]) (by decide +kernel) v_5_5_0_0_3_0 v_5_5_0_0_3_1 v_5_5_0_0_3_2 v_5_5_0_0_3_3)) (checkClusterPath_split4 (p := [0, 1]) (by decide +kernel) (checkClusterPath_split4 (p := [0, 1, 0]) (by decide +kernel) v_5_5_0_1_0_0 v_5_5_0_1_0_1 v_5_5_0_1_0_2 v_5_5_0_1_0_3) (checkClusterPath_split4 (p := [0, 1, 1]) (by decide +kernel) v_5_5_0_1_1_0 v_5_5_0_1_1_1 v_5_5_0_1_1_2 v_5_5_0_1_1_3) (checkClusterPath_split4 (p := [0, 1, 2]) (by decide +kernel) v_5_5_0_1_2_0 v_5_5_0_1_2_1 v_5_5_0_1_2_2 v_5_5_0_1_2_3) (checkClusterPath_split4 (p := [0, 1, 3]) (by decide +kernel) v_5_5_0_1_3_0 v_5_5_0_1_3_1 v_5_5_0_1_3_2 v_5_5_0_1_3_3)) (checkClusterPath_split4 (p := [0, 2]) (by decide +kernel) (checkClusterPath_split4 (p := [0, 2, 0]) (by decide +kernel) v_5_5_0_2_0_0 v_5_5_0_2_0_1 v_5_5_0_2_0_2 v_5_5_0_2_0_3) (checkClusterPath_split4 (p := [0, 2, 1]) (by decide +kernel) v_5_5_0_2_1_0 v_5_5_0_2_1_1 v_5_5_0_2_1_2 v_5_5_0_2_1_3) (checkClusterPath_split4 (p := [0, 2, 2]) (by decide +kernel) v_5_5_0_2_2_0 v_5_5_0_2_2_1 v_5_5_0_2_2_2 v_5_5_0_2_2_3) (checkClusterPath_split4 (p := [0, 2, 3]) (by decide +kernel) v_5_5_0_2_3_0 v_5_5_0_2_3_1 v_5_5_0_2_3_2 v_5_5_0_2_3_3)) (checkClusterPath_split4 (p := [0, 3]) (by decide +kernel) (checkClusterPath_split4 (p := [0, 3, 0]) (by decide +kernel) v_5_5_0_3_0_0 v_5_5_0_3_0_1 v_5_5_0_3_0_2 v_5_5_0_3_0_3) (checkClusterPath_split4 (p := [0, 3, 1]) (by decide +kernel) v_5_5_0_3_1_0 v_5_5_0_3_1_1 v_5_5_0_3_1_2 v_5_5_0_3_1_3) (checkClusterPath_split4 (p := [0, 3, 2]) (by decide +kernel) v_5_5_0_3_2_0 v_5_5_0_3_2_1 v_5_5_0_3_2_2 v_5_5_0_3_2_3) (checkClusterPath_split4 (p := [0, 3, 3]) (by decide +kernel) v_5_5_0_3_3_0 v_5_5_0_3_3_1 v_5_5_0_3_3_2 v_5_5_0_3_3_3))) (checkClusterPath_split4 (p := [1]) (by decide +kernel) (checkClusterPath_split4 (p := [1, 0]) (by decide +kernel) (checkClusterPath_split4 (p := [1, 0, 0]) (by decide +kernel) v_5_5_1_0_0_0 v_5_5_1_0_0_1 v_5_5_1_0_0_2 v_5_5_1_0_0_3) (checkClusterPath_split4 (p := [1, 0, 1]) (by decide +kernel) v_5_5_1_0_1_0 v_5_5_1_0_1_1 v_5_5_1_0_1_2 v_5_5_1_0_1_3) (checkClusterPath_split4 (p := [1, 0, 2]) (by decide +kernel) v_5_5_1_0_2_0 v_5_5_1_0_2_1 v_5_5_1_0_2_2 v_5_5_1_0_2_3) (checkClusterPath_split4 (p := [1, 0, 3]) (by decide +kernel) v_5_5_1_0_3_0 v_5_5_1_0_3_1 v_5_5_1_0_3_2 v_5_5_1_0_3_3)) (checkClusterPath_split4 (p := [1, 1]) (by decide +kernel) (checkClusterPath_split4 (p := [1, 1, 0]) (by decide +kernel) v_5_5_1_1_0_0 v_5_5_1_1_0_1 v_5_5_1_1_0_2 v_5_5_1_1_0_3) (checkClusterPath_split4 (p := [1, 1, 1]) (by decide +kernel) v_5_5_1_1_1_0 v_5_5_1_1_1_1 v_5_5_1_1_1_2 v_5_5_1_1_1_3) (checkClusterPath_split4 (p := [1, 1, 2]) (by decide +kernel) v_5_5_1_1_2_0 v_5_5_1_1_2_1 v_5_5_1_1_2_2 v_5_5_1_1_2_3) (checkClusterPath_split4 (p := [1, 1, 3]) (by decide +kernel) v_5_5_1_1_3_0 v_5_5_1_1_3_1 v_5_5_1_1_3_2 v_5_5_1_1_3_3)) (checkClusterPath_split4 (p := [1, 2]) (by decide +kernel) (checkClusterPath_split4 (p := [1, 2, 0]) (by decide +kernel) v_5_5_1_2_0_0 v_5_5_1_2_0_1 v_5_5_1_2_0_2 v_5_5_1_2_0_3) (checkClusterPath_split4 (p := [1, 2, 1]) (by decide +kernel) v_5_5_1_2_1_0 v_5_5_1_2_1_1 v_5_5_1_2_1_2 v_5_5_1_2_1_3) (checkClusterPath_split4 (p := [1, 2, 2]) (by decide +kernel) v_5_5_1_2_2_0 v_5_5_1_2_2_1 v_5_5_1_2_2_2 v_5_5_1_2_2_3) (checkClusterPath_split4 (p := [1, 2, 3]) (by decide +kernel) v_5_5_1_2_3_0 v_5_5_1_2_3_1 v_5_5_1_2_3_2 v_5_5_1_2_3_3)) (checkClusterPath_split4 (p := [1, 3]) (by decide +kernel) (checkClusterPath_split4 (p := [1, 3, 0]) (by decide +kernel) v_5_5_1_3_0_0 v_5_5_1_3_0_1 v_5_5_1_3_0_2 v_5_5_1_3_0_3) (checkClusterPath_split4 (p := [1, 3, 1]) (by decide +kernel) v_5_5_1_3_1_0 v_5_5_1_3_1_1 v_5_5_1_3_1_2 v_5_5_1_3_1_3) (checkClusterPath_split4 (p := [1, 3, 2]) (by decide +kernel) v_5_5_1_3_2_0 v_5_5_1_3_2_1 v_5_5_1_3_2_2 v_5_5_1_3_2_3) (checkClusterPath_split4 (p := [1, 3, 3]) (by decide +kernel) v_5_5_1_3_3_0 v_5_5_1_3_3_1 v_5_5_1_3_3_2 v_5_5_1_3_3_3))) (checkClusterPath_split4 (p := [2]) (by decide +kernel) (checkClusterPath_split4 (p := [2, 0]) (by decide +kernel) (checkClusterPath_split4 (p := [2, 0, 0]) (by decide +kernel) v_5_5_2_0_0_0 v_5_5_2_0_0_1 v_5_5_2_0_0_2 v_5_5_2_0_0_3) (checkClusterPath_split4 (p := [2, 0, 1]) (by decide +kernel) v_5_5_2_0_1_0 v_5_5_2_0_1_1 v_5_5_2_0_1_2 v_5_5_2_0_1_3) (checkClusterPath_split4 (p := [2, 0, 2]) (by decide +kernel) v_5_5_2_0_2_0 v_5_5_2_0_2_1 v_5_5_2_0_2_2 v_5_5_2_0_2_3) (checkClusterPath_split4 (p := [2, 0, 3]) (by decide +kernel) v_5_5_2_0_3_0 v_5_5_2_0_3_1 v_5_5_2_0_3_2 v_5_5_2_0_3_3)) (checkClusterPath_split4 (p := [2, 1]) (by decide +kernel) (checkClusterPath_split4 (p := [2, 1, 0]) (by decide +kernel) v_5_5_2_1_0_0 v_5_5_2_1_0_1 v_5_5_2_1_0_2 v_5_5_2_1_0_3) (checkClusterPath_split4 (p := [2, 1, 1]) (by decide +kernel) v_5_5_2_1_1_0 v_5_5_2_1_1_1 v_5_5_2_1_1_2 v_5_5_2_1_1_3) (checkClusterPath_split4 (p := [2, 1, 2]) (by decide +kernel) v_5_5_2_1_2_0 v_5_5_2_1_2_1 v_5_5_2_1_2_2 v_5_5_2_1_2_3) (checkClusterPath_split4 (p := [2, 1, 3]) (by decide +kernel) v_5_5_2_1_3_0 v_5_5_2_1_3_1 v_5_5_2_1_3_2 v_5_5_2_1_3_3)) (checkClusterPath_split4 (p := [2, 2]) (by decide +kernel) (checkClusterPath_split4 (p := [2, 2, 0]) (by decide +kernel) v_5_5_2_2_0_0 v_5_5_2_2_0_1 v_5_5_2_2_0_2 v_5_5_2_2_0_3) (checkClusterPath_split4 (p := [2, 2, 1]) (by decide +kernel) v_5_5_2_2_1_0 v_5_5_2_2_1_1 v_5_5_2_2_1_2 v_5_5_2_2_1_3) (checkClusterPath_split4 (p := [2, 2, 2]) (by decide +kernel) v_5_5_2_2_2_0 v_5_5_2_2_2_1 v_5_5_2_2_2_2 v_5_5_2_2_2_3) (checkClusterPath_split4 (p := [2, 2, 3]) (by decide +kernel) v_5_5_2_2_3_0 v_5_5_2_2_3_1 v_5_5_2_2_3_2 v_5_5_2_2_3_3)) (checkClusterPath_split4 (p := [2, 3]) (by decide +kernel) (checkClusterPath_split4 (p := [2, 3, 0]) (by decide +kernel) v_5_5_2_3_0_0 v_5_5_2_3_0_1 v_5_5_2_3_0_2 v_5_5_2_3_0_3) (checkClusterPath_split4 (p := [2, 3, 1]) (by decide +kernel) v_5_5_2_3_1_0 v_5_5_2_3_1_1 v_5_5_2_3_1_2 v_5_5_2_3_1_3) (checkClusterPath_split4 (p := [2, 3, 2]) (by decide +kernel) v_5_5_2_3_2_0 v_5_5_2_3_2_1 v_5_5_2_3_2_2 v_5_5_2_3_2_3) (checkClusterPath_split4 (p := [2, 3, 3]) (by decide +kernel) v_5_5_2_3_3_0 v_5_5_2_3_3_1 v_5_5_2_3_3_2 v_5_5_2_3_3_3))) (checkClusterPath_split4 (p := [3]) (by decide +kernel) (checkClusterPath_split4 (p := [3, 0]) (by decide +kernel) (checkClusterPath_split4 (p := [3, 0, 0]) (by decide +kernel) v_5_5_3_0_0_0 v_5_5_3_0_0_1 v_5_5_3_0_0_2 v_5_5_3_0_0_3) (checkClusterPath_split4 (p := [3, 0, 1]) (by decide +kernel) v_5_5_3_0_1_0 v_5_5_3_0_1_1 v_5_5_3_0_1_2 v_5_5_3_0_1_3) (checkClusterPath_split4 (p := [3, 0, 2]) (by decide +kernel) v_5_5_3_0_2_0 v_5_5_3_0_2_1 v_5_5_3_0_2_2 v_5_5_3_0_2_3) (checkClusterPath_split4 (p := [3, 0, 3]) (by decide +kernel) v_5_5_3_0_3_0 v_5_5_3_0_3_1 v_5_5_3_0_3_2 v_5_5_3_0_3_3)) (checkClusterPath_split4 (p := [3, 1]) (by decide +kernel) (checkClusterPath_split4 (p := [3, 1, 0]) (by decide +kernel) v_5_5_3_1_0_0 v_5_5_3_1_0_1 v_5_5_3_1_0_2 v_5_5_3_1_0_3) (checkClusterPath_split4 (p := [3, 1, 1]) (by decide +kernel) v_5_5_3_1_1_0 v_5_5_3_1_1_1 v_5_5_3_1_1_2 v_5_5_3_1_1_3) (checkClusterPath_split4 (p := [3, 1, 2]) (by decide +kernel) v_5_5_3_1_2_0 v_5_5_3_1_2_1 v_5_5_3_1_2_2 v_5_5_3_1_2_3) (checkClusterPath_split4 (p := [3, 1, 3]) (by decide +kernel) v_5_5_3_1_3_0 v_5_5_3_1_3_1 v_5_5_3_1_3_2 v_5_5_3_1_3_3)) (checkClusterPath_split4 (p := [3, 2]) (by decide +kernel) (checkClusterPath_split4 (p := [3, 2, 0]) (by decide +kernel) v_5_5_3_2_0_0 v_5_5_3_2_0_1 v_5_5_3_2_0_2 v_5_5_3_2_0_3) (checkClusterPath_split4 (p := [3, 2, 1]) (by decide +kernel) v_5_5_3_2_1_0 v_5_5_3_2_1_1 v_5_5_3_2_1_2 v_5_5_3_2_1_3) (checkClusterPath_split4 (p := [3, 2, 2]) (by decide +kernel) v_5_5_3_2_2_0 v_5_5_3_2_2_1 v_5_5_3_2_2_2 v_5_5_3_2_2_3) (checkClusterPath_split4 (p := [3, 2, 3]) (by decide +kernel) v_5_5_3_2_3_0 v_5_5_3_2_3_1 v_5_5_3_2_3_2 v_5_5_3_2_3_3)) (checkClusterPath_split4 (p := [3, 3]) (by decide +kernel) (checkClusterPath_split4 (p := [3, 3, 0]) (by decide +kernel) v_5_5_3_3_0_0 v_5_5_3_3_0_1 v_5_5_3_3_0_2 v_5_5_3_3_0_3) (checkClusterPath_split4 (p := [3, 3, 1]) (by decide +kernel) v_5_5_3_3_1_0 v_5_5_3_3_1_1 v_5_5_3_3_1_2 v_5_5_3_3_1_3) (checkClusterPath_split4 (p := [3, 3, 2]) (by decide +kernel) v_5_5_3_3_2_0 v_5_5_3_3_2_1 v_5_5_3_3_2_2 v_5_5_3_3_2_3) (checkClusterPath_split4 (p := [3, 3, 3]) (by decide +kernel) v_5_5_3_3_3_0 v_5_5_3_3_3_1 v_5_5_3_3_3_2 v_5_5_3_3_3_3))))

private theorem v_5_6_0_0_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 0, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_0_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 0, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_0_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 0, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_0_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 0, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_0_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 1, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_0_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 1, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_0_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 1, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_0_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 1, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_0_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 2, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_0_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 2, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_0_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 2, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_0_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 2, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_0_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 3, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_0_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 3, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_0_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 3, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_0_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 0, 3, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_1_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 0, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_1_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 0, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_1_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 0, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_1_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 0, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_1_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 1, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_1_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 1, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_1_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 1, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_1_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 1, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_1_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 2, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_1_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 2, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_1_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 2, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_1_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 2, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_1_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 3, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_1_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 3, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_1_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 3, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_1_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 1, 3, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_2_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 0, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_2_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 0, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_2_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 0, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_2_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 0, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_2_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 1, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_2_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 1, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_2_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 1, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_2_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 1, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_2_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 2, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_2_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 2, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_2_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 2, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_2_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 2, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_2_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 3, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_2_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 3, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_2_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 3, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_2_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 2, 3, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_3_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 0, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_3_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 0, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_3_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 0, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_3_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 0, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_3_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 1, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_3_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 1, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_3_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 1, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_3_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 1, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_3_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 2, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_3_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 2, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_3_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 2, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_3_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 2, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_3_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 3, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_3_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 3, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_3_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 3, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_0_3_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [0, 3, 3, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_0_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 0, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_0_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 0, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_0_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 0, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_0_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 0, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_0_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 1, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_0_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 1, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_0_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 1, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_0_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 1, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_0_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 2, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_0_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 2, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_0_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 2, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_0_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 2, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_0_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 3, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_0_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 3, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_0_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 3, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_0_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 0, 3, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_1_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 0, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_1_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 0, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_1_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 0, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_1_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 0, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_1_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 1, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_1_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 1, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_1_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 1, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_1_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 1, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_1_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 2, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_1_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 2, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_1_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 2, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_1_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 2, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_1_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 3, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_1_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 3, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_1_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 3, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_1_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 1, 3, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_2_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 0, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_2_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 0, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_2_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 0, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_2_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 0, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_2_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 1, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_2_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 1, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_2_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 1, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_2_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 1, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_2_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 2, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_2_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 2, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_2_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 2, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_2_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 2, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_2_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 3, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_2_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 3, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_2_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 3, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_2_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 2, 3, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_3_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 0, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_3_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 0, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_3_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 0, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_3_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 0, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_3_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 1, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_3_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 1, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_3_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 1, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_3_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 1, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_3_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 2, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_3_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 2, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_3_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 2, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_3_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 2, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_3_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 3, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_3_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 3, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_3_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 3, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_1_3_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [1, 3, 3, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_0_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 0, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_0_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 0, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_0_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 0, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_0_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 0, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_0_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 1, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_0_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 1, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_0_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 1, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_0_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 1, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_0_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 2, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_0_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 2, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_0_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 2, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_0_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 2, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_0_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 3, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_0_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 3, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_0_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 3, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_0_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 0, 3, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_1_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 0, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_1_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 0, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_1_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 0, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_1_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 0, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_1_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 1, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_1_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 1, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_1_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 1, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_1_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 1, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_1_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 2, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_1_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 2, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_1_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 2, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_1_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 2, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_1_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 3, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_1_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 3, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_1_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 3, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_1_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 1, 3, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_2_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 0, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_2_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 0, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_2_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 0, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_2_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 0, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_2_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 1, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_2_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 1, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_2_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 1, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_2_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 1, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_2_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 2, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_2_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 2, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_2_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 2, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_2_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 2, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_2_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 3, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_2_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 3, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_2_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 3, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_2_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 2, 3, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_3_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 0, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_3_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 0, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_3_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 0, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_3_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 0, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_3_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 1, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_3_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 1, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_3_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 1, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_3_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 1, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_3_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 2, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_3_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 2, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_3_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 2, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_3_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 2, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_3_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 3, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_3_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 3, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_3_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 3, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_2_3_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [2, 3, 3, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_0_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 0, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_0_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 0, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_0_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 0, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_0_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 0, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_0_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 1, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_0_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 1, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_0_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 1, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_0_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 1, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_0_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 2, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_0_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 2, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_0_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 2, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_0_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 2, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_0_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 3, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_0_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 3, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_0_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 3, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_0_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 0, 3, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_1_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 0, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_1_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 0, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_1_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 0, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_1_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 0, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_1_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 1, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_1_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 1, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_1_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 1, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_1_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 1, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_1_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 2, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_1_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 2, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_1_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 2, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_1_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 2, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_1_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 3, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_1_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 3, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_1_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 3, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_1_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 1, 3, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_2_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 0, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_2_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 0, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_2_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 0, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_2_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 0, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_2_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 1, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_2_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 1, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_2_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 1, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_2_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 1, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_2_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 2, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_2_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 2, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_2_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 2, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_2_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 2, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_2_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 3, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_2_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 3, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_2_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 3, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_2_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 2, 3, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_3_0_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 0, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_3_0_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 0, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_3_0_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 0, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_3_0_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 0, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_3_1_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 1, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_3_1_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 1, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_3_1_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 1, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_3_1_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 1, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_3_2_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 2, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_3_2_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 2, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_3_2_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 2, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_3_2_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 2, 3] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_3_3_0 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 3, 0] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_3_3_1 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 3, 1] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_3_3_2 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 3, 2] tree_5_6 = true := by decide +kernel
private theorem v_5_6_3_3_3_3 :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [3, 3, 3, 3] tree_5_6 = true := by decide +kernel
theorem valid_5_6 :
    checkClusterNode (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] tree_5_6 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) (checkClusterPath_split4 (p := [0]) (by decide +kernel) (checkClusterPath_split4 (p := [0, 0]) (by decide +kernel) (checkClusterPath_split4 (p := [0, 0, 0]) (by decide +kernel) v_5_6_0_0_0_0 v_5_6_0_0_0_1 v_5_6_0_0_0_2 v_5_6_0_0_0_3) (checkClusterPath_split4 (p := [0, 0, 1]) (by decide +kernel) v_5_6_0_0_1_0 v_5_6_0_0_1_1 v_5_6_0_0_1_2 v_5_6_0_0_1_3) (checkClusterPath_split4 (p := [0, 0, 2]) (by decide +kernel) v_5_6_0_0_2_0 v_5_6_0_0_2_1 v_5_6_0_0_2_2 v_5_6_0_0_2_3) (checkClusterPath_split4 (p := [0, 0, 3]) (by decide +kernel) v_5_6_0_0_3_0 v_5_6_0_0_3_1 v_5_6_0_0_3_2 v_5_6_0_0_3_3)) (checkClusterPath_split4 (p := [0, 1]) (by decide +kernel) (checkClusterPath_split4 (p := [0, 1, 0]) (by decide +kernel) v_5_6_0_1_0_0 v_5_6_0_1_0_1 v_5_6_0_1_0_2 v_5_6_0_1_0_3) (checkClusterPath_split4 (p := [0, 1, 1]) (by decide +kernel) v_5_6_0_1_1_0 v_5_6_0_1_1_1 v_5_6_0_1_1_2 v_5_6_0_1_1_3) (checkClusterPath_split4 (p := [0, 1, 2]) (by decide +kernel) v_5_6_0_1_2_0 v_5_6_0_1_2_1 v_5_6_0_1_2_2 v_5_6_0_1_2_3) (checkClusterPath_split4 (p := [0, 1, 3]) (by decide +kernel) v_5_6_0_1_3_0 v_5_6_0_1_3_1 v_5_6_0_1_3_2 v_5_6_0_1_3_3)) (checkClusterPath_split4 (p := [0, 2]) (by decide +kernel) (checkClusterPath_split4 (p := [0, 2, 0]) (by decide +kernel) v_5_6_0_2_0_0 v_5_6_0_2_0_1 v_5_6_0_2_0_2 v_5_6_0_2_0_3) (checkClusterPath_split4 (p := [0, 2, 1]) (by decide +kernel) v_5_6_0_2_1_0 v_5_6_0_2_1_1 v_5_6_0_2_1_2 v_5_6_0_2_1_3) (checkClusterPath_split4 (p := [0, 2, 2]) (by decide +kernel) v_5_6_0_2_2_0 v_5_6_0_2_2_1 v_5_6_0_2_2_2 v_5_6_0_2_2_3) (checkClusterPath_split4 (p := [0, 2, 3]) (by decide +kernel) v_5_6_0_2_3_0 v_5_6_0_2_3_1 v_5_6_0_2_3_2 v_5_6_0_2_3_3)) (checkClusterPath_split4 (p := [0, 3]) (by decide +kernel) (checkClusterPath_split4 (p := [0, 3, 0]) (by decide +kernel) v_5_6_0_3_0_0 v_5_6_0_3_0_1 v_5_6_0_3_0_2 v_5_6_0_3_0_3) (checkClusterPath_split4 (p := [0, 3, 1]) (by decide +kernel) v_5_6_0_3_1_0 v_5_6_0_3_1_1 v_5_6_0_3_1_2 v_5_6_0_3_1_3) (checkClusterPath_split4 (p := [0, 3, 2]) (by decide +kernel) v_5_6_0_3_2_0 v_5_6_0_3_2_1 v_5_6_0_3_2_2 v_5_6_0_3_2_3) (checkClusterPath_split4 (p := [0, 3, 3]) (by decide +kernel) v_5_6_0_3_3_0 v_5_6_0_3_3_1 v_5_6_0_3_3_2 v_5_6_0_3_3_3))) (checkClusterPath_split4 (p := [1]) (by decide +kernel) (checkClusterPath_split4 (p := [1, 0]) (by decide +kernel) (checkClusterPath_split4 (p := [1, 0, 0]) (by decide +kernel) v_5_6_1_0_0_0 v_5_6_1_0_0_1 v_5_6_1_0_0_2 v_5_6_1_0_0_3) (checkClusterPath_split4 (p := [1, 0, 1]) (by decide +kernel) v_5_6_1_0_1_0 v_5_6_1_0_1_1 v_5_6_1_0_1_2 v_5_6_1_0_1_3) (checkClusterPath_split4 (p := [1, 0, 2]) (by decide +kernel) v_5_6_1_0_2_0 v_5_6_1_0_2_1 v_5_6_1_0_2_2 v_5_6_1_0_2_3) (checkClusterPath_split4 (p := [1, 0, 3]) (by decide +kernel) v_5_6_1_0_3_0 v_5_6_1_0_3_1 v_5_6_1_0_3_2 v_5_6_1_0_3_3)) (checkClusterPath_split4 (p := [1, 1]) (by decide +kernel) (checkClusterPath_split4 (p := [1, 1, 0]) (by decide +kernel) v_5_6_1_1_0_0 v_5_6_1_1_0_1 v_5_6_1_1_0_2 v_5_6_1_1_0_3) (checkClusterPath_split4 (p := [1, 1, 1]) (by decide +kernel) v_5_6_1_1_1_0 v_5_6_1_1_1_1 v_5_6_1_1_1_2 v_5_6_1_1_1_3) (checkClusterPath_split4 (p := [1, 1, 2]) (by decide +kernel) v_5_6_1_1_2_0 v_5_6_1_1_2_1 v_5_6_1_1_2_2 v_5_6_1_1_2_3) (checkClusterPath_split4 (p := [1, 1, 3]) (by decide +kernel) v_5_6_1_1_3_0 v_5_6_1_1_3_1 v_5_6_1_1_3_2 v_5_6_1_1_3_3)) (checkClusterPath_split4 (p := [1, 2]) (by decide +kernel) (checkClusterPath_split4 (p := [1, 2, 0]) (by decide +kernel) v_5_6_1_2_0_0 v_5_6_1_2_0_1 v_5_6_1_2_0_2 v_5_6_1_2_0_3) (checkClusterPath_split4 (p := [1, 2, 1]) (by decide +kernel) v_5_6_1_2_1_0 v_5_6_1_2_1_1 v_5_6_1_2_1_2 v_5_6_1_2_1_3) (checkClusterPath_split4 (p := [1, 2, 2]) (by decide +kernel) v_5_6_1_2_2_0 v_5_6_1_2_2_1 v_5_6_1_2_2_2 v_5_6_1_2_2_3) (checkClusterPath_split4 (p := [1, 2, 3]) (by decide +kernel) v_5_6_1_2_3_0 v_5_6_1_2_3_1 v_5_6_1_2_3_2 v_5_6_1_2_3_3)) (checkClusterPath_split4 (p := [1, 3]) (by decide +kernel) (checkClusterPath_split4 (p := [1, 3, 0]) (by decide +kernel) v_5_6_1_3_0_0 v_5_6_1_3_0_1 v_5_6_1_3_0_2 v_5_6_1_3_0_3) (checkClusterPath_split4 (p := [1, 3, 1]) (by decide +kernel) v_5_6_1_3_1_0 v_5_6_1_3_1_1 v_5_6_1_3_1_2 v_5_6_1_3_1_3) (checkClusterPath_split4 (p := [1, 3, 2]) (by decide +kernel) v_5_6_1_3_2_0 v_5_6_1_3_2_1 v_5_6_1_3_2_2 v_5_6_1_3_2_3) (checkClusterPath_split4 (p := [1, 3, 3]) (by decide +kernel) v_5_6_1_3_3_0 v_5_6_1_3_3_1 v_5_6_1_3_3_2 v_5_6_1_3_3_3))) (checkClusterPath_split4 (p := [2]) (by decide +kernel) (checkClusterPath_split4 (p := [2, 0]) (by decide +kernel) (checkClusterPath_split4 (p := [2, 0, 0]) (by decide +kernel) v_5_6_2_0_0_0 v_5_6_2_0_0_1 v_5_6_2_0_0_2 v_5_6_2_0_0_3) (checkClusterPath_split4 (p := [2, 0, 1]) (by decide +kernel) v_5_6_2_0_1_0 v_5_6_2_0_1_1 v_5_6_2_0_1_2 v_5_6_2_0_1_3) (checkClusterPath_split4 (p := [2, 0, 2]) (by decide +kernel) v_5_6_2_0_2_0 v_5_6_2_0_2_1 v_5_6_2_0_2_2 v_5_6_2_0_2_3) (checkClusterPath_split4 (p := [2, 0, 3]) (by decide +kernel) v_5_6_2_0_3_0 v_5_6_2_0_3_1 v_5_6_2_0_3_2 v_5_6_2_0_3_3)) (checkClusterPath_split4 (p := [2, 1]) (by decide +kernel) (checkClusterPath_split4 (p := [2, 1, 0]) (by decide +kernel) v_5_6_2_1_0_0 v_5_6_2_1_0_1 v_5_6_2_1_0_2 v_5_6_2_1_0_3) (checkClusterPath_split4 (p := [2, 1, 1]) (by decide +kernel) v_5_6_2_1_1_0 v_5_6_2_1_1_1 v_5_6_2_1_1_2 v_5_6_2_1_1_3) (checkClusterPath_split4 (p := [2, 1, 2]) (by decide +kernel) v_5_6_2_1_2_0 v_5_6_2_1_2_1 v_5_6_2_1_2_2 v_5_6_2_1_2_3) (checkClusterPath_split4 (p := [2, 1, 3]) (by decide +kernel) v_5_6_2_1_3_0 v_5_6_2_1_3_1 v_5_6_2_1_3_2 v_5_6_2_1_3_3)) (checkClusterPath_split4 (p := [2, 2]) (by decide +kernel) (checkClusterPath_split4 (p := [2, 2, 0]) (by decide +kernel) v_5_6_2_2_0_0 v_5_6_2_2_0_1 v_5_6_2_2_0_2 v_5_6_2_2_0_3) (checkClusterPath_split4 (p := [2, 2, 1]) (by decide +kernel) v_5_6_2_2_1_0 v_5_6_2_2_1_1 v_5_6_2_2_1_2 v_5_6_2_2_1_3) (checkClusterPath_split4 (p := [2, 2, 2]) (by decide +kernel) v_5_6_2_2_2_0 v_5_6_2_2_2_1 v_5_6_2_2_2_2 v_5_6_2_2_2_3) (checkClusterPath_split4 (p := [2, 2, 3]) (by decide +kernel) v_5_6_2_2_3_0 v_5_6_2_2_3_1 v_5_6_2_2_3_2 v_5_6_2_2_3_3)) (checkClusterPath_split4 (p := [2, 3]) (by decide +kernel) (checkClusterPath_split4 (p := [2, 3, 0]) (by decide +kernel) v_5_6_2_3_0_0 v_5_6_2_3_0_1 v_5_6_2_3_0_2 v_5_6_2_3_0_3) (checkClusterPath_split4 (p := [2, 3, 1]) (by decide +kernel) v_5_6_2_3_1_0 v_5_6_2_3_1_1 v_5_6_2_3_1_2 v_5_6_2_3_1_3) (checkClusterPath_split4 (p := [2, 3, 2]) (by decide +kernel) v_5_6_2_3_2_0 v_5_6_2_3_2_1 v_5_6_2_3_2_2 v_5_6_2_3_2_3) (checkClusterPath_split4 (p := [2, 3, 3]) (by decide +kernel) v_5_6_2_3_3_0 v_5_6_2_3_3_1 v_5_6_2_3_3_2 v_5_6_2_3_3_3))) (checkClusterPath_split4 (p := [3]) (by decide +kernel) (checkClusterPath_split4 (p := [3, 0]) (by decide +kernel) (checkClusterPath_split4 (p := [3, 0, 0]) (by decide +kernel) v_5_6_3_0_0_0 v_5_6_3_0_0_1 v_5_6_3_0_0_2 v_5_6_3_0_0_3) (checkClusterPath_split4 (p := [3, 0, 1]) (by decide +kernel) v_5_6_3_0_1_0 v_5_6_3_0_1_1 v_5_6_3_0_1_2 v_5_6_3_0_1_3) (checkClusterPath_split4 (p := [3, 0, 2]) (by decide +kernel) v_5_6_3_0_2_0 v_5_6_3_0_2_1 v_5_6_3_0_2_2 v_5_6_3_0_2_3) (checkClusterPath_split4 (p := [3, 0, 3]) (by decide +kernel) v_5_6_3_0_3_0 v_5_6_3_0_3_1 v_5_6_3_0_3_2 v_5_6_3_0_3_3)) (checkClusterPath_split4 (p := [3, 1]) (by decide +kernel) (checkClusterPath_split4 (p := [3, 1, 0]) (by decide +kernel) v_5_6_3_1_0_0 v_5_6_3_1_0_1 v_5_6_3_1_0_2 v_5_6_3_1_0_3) (checkClusterPath_split4 (p := [3, 1, 1]) (by decide +kernel) v_5_6_3_1_1_0 v_5_6_3_1_1_1 v_5_6_3_1_1_2 v_5_6_3_1_1_3) (checkClusterPath_split4 (p := [3, 1, 2]) (by decide +kernel) v_5_6_3_1_2_0 v_5_6_3_1_2_1 v_5_6_3_1_2_2 v_5_6_3_1_2_3) (checkClusterPath_split4 (p := [3, 1, 3]) (by decide +kernel) v_5_6_3_1_3_0 v_5_6_3_1_3_1 v_5_6_3_1_3_2 v_5_6_3_1_3_3)) (checkClusterPath_split4 (p := [3, 2]) (by decide +kernel) (checkClusterPath_split4 (p := [3, 2, 0]) (by decide +kernel) v_5_6_3_2_0_0 v_5_6_3_2_0_1 v_5_6_3_2_0_2 v_5_6_3_2_0_3) (checkClusterPath_split4 (p := [3, 2, 1]) (by decide +kernel) v_5_6_3_2_1_0 v_5_6_3_2_1_1 v_5_6_3_2_1_2 v_5_6_3_2_1_3) (checkClusterPath_split4 (p := [3, 2, 2]) (by decide +kernel) v_5_6_3_2_2_0 v_5_6_3_2_2_1 v_5_6_3_2_2_2 v_5_6_3_2_2_3) (checkClusterPath_split4 (p := [3, 2, 3]) (by decide +kernel) v_5_6_3_2_3_0 v_5_6_3_2_3_1 v_5_6_3_2_3_2 v_5_6_3_2_3_3)) (checkClusterPath_split4 (p := [3, 3]) (by decide +kernel) (checkClusterPath_split4 (p := [3, 3, 0]) (by decide +kernel) v_5_6_3_3_0_0 v_5_6_3_3_0_1 v_5_6_3_3_0_2 v_5_6_3_3_0_3) (checkClusterPath_split4 (p := [3, 3, 1]) (by decide +kernel) v_5_6_3_3_1_0 v_5_6_3_3_1_1 v_5_6_3_3_1_2 v_5_6_3_3_1_3) (checkClusterPath_split4 (p := [3, 3, 2]) (by decide +kernel) v_5_6_3_3_2_0 v_5_6_3_3_2_1 v_5_6_3_3_2_2 v_5_6_3_3_2_3) (checkClusterPath_split4 (p := [3, 3, 3]) (by decide +kernel) v_5_6_3_3_3_0 v_5_6_3_3_3_1 v_5_6_3_3_3_2 v_5_6_3_3_3_3))))

private theorem v_5_7_root :
    checkClusterPath (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] [] tree_5_7 = true := by decide +kernel
theorem valid_5_7 :
    checkClusterNode (alphaNum ⟨0, by decide⟩) (alphaDen ⟨0, by decide⟩) (ringTrSq ⟨5, by decide⟩) [] tree_5_7 = true :=
  v_5_7_root

end M036.MovePoolValid0B
end
