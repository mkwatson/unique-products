module
public import Order.Hyperbolic3.M036.MovePoolValidUtil
public import Order.Hyperbolic3.M036.MovePoolData1A

/-!
# Generated data: `ClusterTree` soundness shard `MovePoolValid1A` (scaling `α_1`, part `A`)

Generated data module certifying Bloch-anchor and leaf-matrix bounds for
`MovePoolData1A` via `decide +kernel`.
-/

@[expose] public section
namespace M036.MovePoolValid1A
set_option maxRecDepth 65536
open M036.MovePoolEngine M036.MovePoolValidUtil M036.MovePoolData1A

private theorem v_0_0_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [0] tree_0_0 = true := by decide +kernel
private theorem v_0_0_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [1] tree_0_0 = true := by decide +kernel
private theorem v_0_0_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [2] tree_0_0 = true := by decide +kernel
private theorem v_0_0_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [3] tree_0_0 = true := by decide +kernel
theorem valid_0_0 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] tree_0_0 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) v_0_0_0 v_0_0_1 v_0_0_2 v_0_0_3)

private theorem v_0_1_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [0] tree_0_1 = true := by decide +kernel
private theorem v_0_1_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [1] tree_0_1 = true := by decide +kernel
private theorem v_0_1_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [2] tree_0_1 = true := by decide +kernel
private theorem v_0_1_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [3] tree_0_1 = true := by decide +kernel
theorem valid_0_1 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] tree_0_1 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) v_0_1_0 v_0_1_1 v_0_1_2 v_0_1_3)

private theorem v_0_2_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [0] tree_0_2 = true := by decide +kernel
private theorem v_0_2_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [1] tree_0_2 = true := by decide +kernel
private theorem v_0_2_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [2] tree_0_2 = true := by decide +kernel
private theorem v_0_2_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [3] tree_0_2 = true := by decide +kernel
theorem valid_0_2 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] tree_0_2 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) v_0_2_0 v_0_2_1 v_0_2_2 v_0_2_3)

private theorem v_0_3_0_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [0, 0] tree_0_3 = true := by decide +kernel
private theorem v_0_3_0_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [0, 1] tree_0_3 = true := by decide +kernel
private theorem v_0_3_0_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [0, 2] tree_0_3 = true := by decide +kernel
private theorem v_0_3_0_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [0, 3] tree_0_3 = true := by decide +kernel
private theorem v_0_3_1_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [1, 0] tree_0_3 = true := by decide +kernel
private theorem v_0_3_1_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [1, 1] tree_0_3 = true := by decide +kernel
private theorem v_0_3_1_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [1, 2] tree_0_3 = true := by decide +kernel
private theorem v_0_3_1_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [1, 3] tree_0_3 = true := by decide +kernel
private theorem v_0_3_2_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [2, 0] tree_0_3 = true := by decide +kernel
private theorem v_0_3_2_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [2, 1] tree_0_3 = true := by decide +kernel
private theorem v_0_3_2_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [2, 2] tree_0_3 = true := by decide +kernel
private theorem v_0_3_2_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [2, 3] tree_0_3 = true := by decide +kernel
private theorem v_0_3_3_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [3, 0] tree_0_3 = true := by decide +kernel
private theorem v_0_3_3_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [3, 1] tree_0_3 = true := by decide +kernel
private theorem v_0_3_3_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [3, 2] tree_0_3 = true := by decide +kernel
private theorem v_0_3_3_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [3, 3] tree_0_3 = true := by decide +kernel
theorem valid_0_3 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] tree_0_3 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) (checkClusterPath_split4 (p := [0]) (by decide +kernel) v_0_3_0_0 v_0_3_0_1 v_0_3_0_2 v_0_3_0_3) (checkClusterPath_split4 (p := [1]) (by decide +kernel) v_0_3_1_0 v_0_3_1_1 v_0_3_1_2 v_0_3_1_3) (checkClusterPath_split4 (p := [2]) (by decide +kernel) v_0_3_2_0 v_0_3_2_1 v_0_3_2_2 v_0_3_2_3) (checkClusterPath_split4 (p := [3]) (by decide +kernel) v_0_3_3_0 v_0_3_3_1 v_0_3_3_2 v_0_3_3_3))

private theorem v_0_4_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [0] tree_0_4 = true := by decide +kernel
private theorem v_0_4_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [1] tree_0_4 = true := by decide +kernel
private theorem v_0_4_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [2] tree_0_4 = true := by decide +kernel
private theorem v_0_4_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [3] tree_0_4 = true := by decide +kernel
theorem valid_0_4 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] tree_0_4 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) v_0_4_0 v_0_4_1 v_0_4_2 v_0_4_3)

private theorem v_0_5_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [0] tree_0_5 = true := by decide +kernel
private theorem v_0_5_1_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [1, 0] tree_0_5 = true := by decide +kernel
private theorem v_0_5_1_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [1, 1] tree_0_5 = true := by decide +kernel
private theorem v_0_5_1_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [1, 2] tree_0_5 = true := by decide +kernel
private theorem v_0_5_1_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [1, 3] tree_0_5 = true := by decide +kernel
private theorem v_0_5_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [2] tree_0_5 = true := by decide +kernel
private theorem v_0_5_3_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [3, 0] tree_0_5 = true := by decide +kernel
private theorem v_0_5_3_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [3, 1] tree_0_5 = true := by decide +kernel
private theorem v_0_5_3_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [3, 2] tree_0_5 = true := by decide +kernel
private theorem v_0_5_3_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [3, 3] tree_0_5 = true := by decide +kernel
theorem valid_0_5 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] tree_0_5 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) v_0_5_0 (checkClusterPath_split4 (p := [1]) (by decide +kernel) v_0_5_1_0 v_0_5_1_1 v_0_5_1_2 v_0_5_1_3) v_0_5_2 (checkClusterPath_split4 (p := [3]) (by decide +kernel) v_0_5_3_0 v_0_5_3_1 v_0_5_3_2 v_0_5_3_3))

private theorem v_0_6_0_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [0, 0] tree_0_6 = true := by decide +kernel
private theorem v_0_6_0_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [0, 1] tree_0_6 = true := by decide +kernel
private theorem v_0_6_0_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [0, 2] tree_0_6 = true := by decide +kernel
private theorem v_0_6_0_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [0, 3] tree_0_6 = true := by decide +kernel
private theorem v_0_6_1_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [1, 0] tree_0_6 = true := by decide +kernel
private theorem v_0_6_1_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [1, 1] tree_0_6 = true := by decide +kernel
private theorem v_0_6_1_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [1, 2] tree_0_6 = true := by decide +kernel
private theorem v_0_6_1_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [1, 3] tree_0_6 = true := by decide +kernel
private theorem v_0_6_2_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [2, 0] tree_0_6 = true := by decide +kernel
private theorem v_0_6_2_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [2, 1] tree_0_6 = true := by decide +kernel
private theorem v_0_6_2_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [2, 2] tree_0_6 = true := by decide +kernel
private theorem v_0_6_2_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [2, 3] tree_0_6 = true := by decide +kernel
private theorem v_0_6_3_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [3, 0] tree_0_6 = true := by decide +kernel
private theorem v_0_6_3_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [3, 1] tree_0_6 = true := by decide +kernel
private theorem v_0_6_3_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [3, 2] tree_0_6 = true := by decide +kernel
private theorem v_0_6_3_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [3, 3] tree_0_6 = true := by decide +kernel
theorem valid_0_6 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] tree_0_6 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) (checkClusterPath_split4 (p := [0]) (by decide +kernel) v_0_6_0_0 v_0_6_0_1 v_0_6_0_2 v_0_6_0_3) (checkClusterPath_split4 (p := [1]) (by decide +kernel) v_0_6_1_0 v_0_6_1_1 v_0_6_1_2 v_0_6_1_3) (checkClusterPath_split4 (p := [2]) (by decide +kernel) v_0_6_2_0 v_0_6_2_1 v_0_6_2_2 v_0_6_2_3) (checkClusterPath_split4 (p := [3]) (by decide +kernel) v_0_6_3_0 v_0_6_3_1 v_0_6_3_2 v_0_6_3_3))

private theorem v_0_7_root :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] [] tree_0_7 = true := by decide +kernel
theorem valid_0_7 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨0, by decide⟩) [] tree_0_7 = true :=
  v_0_7_root

private theorem v_1_0_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] [0] tree_1_0 = true := by decide +kernel
private theorem v_1_0_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] [1] tree_1_0 = true := by decide +kernel
private theorem v_1_0_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] [2] tree_1_0 = true := by decide +kernel
private theorem v_1_0_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] [3] tree_1_0 = true := by decide +kernel
theorem valid_1_0 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] tree_1_0 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) v_1_0_0 v_1_0_1 v_1_0_2 v_1_0_3)

private theorem v_1_1_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] [0] tree_1_1 = true := by decide +kernel
private theorem v_1_1_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] [1] tree_1_1 = true := by decide +kernel
private theorem v_1_1_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] [2] tree_1_1 = true := by decide +kernel
private theorem v_1_1_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] [3] tree_1_1 = true := by decide +kernel
theorem valid_1_1 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] tree_1_1 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) v_1_1_0 v_1_1_1 v_1_1_2 v_1_1_3)

private theorem v_1_2_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] [0] tree_1_2 = true := by decide +kernel
private theorem v_1_2_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] [1] tree_1_2 = true := by decide +kernel
private theorem v_1_2_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] [2] tree_1_2 = true := by decide +kernel
private theorem v_1_2_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] [3] tree_1_2 = true := by decide +kernel
theorem valid_1_2 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] tree_1_2 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) v_1_2_0 v_1_2_1 v_1_2_2 v_1_2_3)

private theorem v_1_3_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] [0] tree_1_3 = true := by decide +kernel
private theorem v_1_3_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] [1] tree_1_3 = true := by decide +kernel
private theorem v_1_3_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] [2] tree_1_3 = true := by decide +kernel
private theorem v_1_3_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] [3] tree_1_3 = true := by decide +kernel
theorem valid_1_3 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] tree_1_3 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) v_1_3_0 v_1_3_1 v_1_3_2 v_1_3_3)

private theorem v_1_4_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] [0] tree_1_4 = true := by decide +kernel
private theorem v_1_4_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] [1] tree_1_4 = true := by decide +kernel
private theorem v_1_4_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] [2] tree_1_4 = true := by decide +kernel
private theorem v_1_4_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] [3] tree_1_4 = true := by decide +kernel
theorem valid_1_4 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] tree_1_4 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) v_1_4_0 v_1_4_1 v_1_4_2 v_1_4_3)

private theorem v_1_5_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] [0] tree_1_5 = true := by decide +kernel
private theorem v_1_5_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] [1] tree_1_5 = true := by decide +kernel
private theorem v_1_5_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] [2] tree_1_5 = true := by decide +kernel
private theorem v_1_5_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] [3] tree_1_5 = true := by decide +kernel
theorem valid_1_5 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] tree_1_5 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) v_1_5_0 v_1_5_1 v_1_5_2 v_1_5_3)

private theorem v_1_6_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] [0] tree_1_6 = true := by decide +kernel
private theorem v_1_6_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] [1] tree_1_6 = true := by decide +kernel
private theorem v_1_6_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] [2] tree_1_6 = true := by decide +kernel
private theorem v_1_6_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] [3] tree_1_6 = true := by decide +kernel
theorem valid_1_6 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] tree_1_6 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) v_1_6_0 v_1_6_1 v_1_6_2 v_1_6_3)

private theorem v_1_7_root :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] [] tree_1_7 = true := by decide +kernel
theorem valid_1_7 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨1, by decide⟩) [] tree_1_7 = true :=
  v_1_7_root

private theorem v_2_0_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [0] tree_2_0 = true := by decide +kernel
private theorem v_2_0_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [1] tree_2_0 = true := by decide +kernel
private theorem v_2_0_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [2] tree_2_0 = true := by decide +kernel
private theorem v_2_0_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [3] tree_2_0 = true := by decide +kernel
theorem valid_2_0 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] tree_2_0 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) v_2_0_0 v_2_0_1 v_2_0_2 v_2_0_3)

private theorem v_2_1_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [0] tree_2_1 = true := by decide +kernel
private theorem v_2_1_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [1] tree_2_1 = true := by decide +kernel
private theorem v_2_1_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [2] tree_2_1 = true := by decide +kernel
private theorem v_2_1_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [3] tree_2_1 = true := by decide +kernel
theorem valid_2_1 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] tree_2_1 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) v_2_1_0 v_2_1_1 v_2_1_2 v_2_1_3)

private theorem v_2_2_0_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [0, 0] tree_2_2 = true := by decide +kernel
private theorem v_2_2_0_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [0, 1] tree_2_2 = true := by decide +kernel
private theorem v_2_2_0_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [0, 2] tree_2_2 = true := by decide +kernel
private theorem v_2_2_0_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [0, 3] tree_2_2 = true := by decide +kernel
private theorem v_2_2_1_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [1, 0] tree_2_2 = true := by decide +kernel
private theorem v_2_2_1_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [1, 1] tree_2_2 = true := by decide +kernel
private theorem v_2_2_1_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [1, 2] tree_2_2 = true := by decide +kernel
private theorem v_2_2_1_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [1, 3] tree_2_2 = true := by decide +kernel
private theorem v_2_2_2_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [2, 0] tree_2_2 = true := by decide +kernel
private theorem v_2_2_2_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [2, 1] tree_2_2 = true := by decide +kernel
private theorem v_2_2_2_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [2, 2] tree_2_2 = true := by decide +kernel
private theorem v_2_2_2_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [2, 3] tree_2_2 = true := by decide +kernel
private theorem v_2_2_3_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [3, 0] tree_2_2 = true := by decide +kernel
private theorem v_2_2_3_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [3, 1] tree_2_2 = true := by decide +kernel
private theorem v_2_2_3_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [3, 2] tree_2_2 = true := by decide +kernel
private theorem v_2_2_3_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [3, 3] tree_2_2 = true := by decide +kernel
theorem valid_2_2 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] tree_2_2 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) (checkClusterPath_split4 (p := [0]) (by decide +kernel) v_2_2_0_0 v_2_2_0_1 v_2_2_0_2 v_2_2_0_3) (checkClusterPath_split4 (p := [1]) (by decide +kernel) v_2_2_1_0 v_2_2_1_1 v_2_2_1_2 v_2_2_1_3) (checkClusterPath_split4 (p := [2]) (by decide +kernel) v_2_2_2_0 v_2_2_2_1 v_2_2_2_2 v_2_2_2_3) (checkClusterPath_split4 (p := [3]) (by decide +kernel) v_2_2_3_0 v_2_2_3_1 v_2_2_3_2 v_2_2_3_3))

private theorem v_2_3_0_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [0, 0] tree_2_3 = true := by decide +kernel
private theorem v_2_3_0_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [0, 1] tree_2_3 = true := by decide +kernel
private theorem v_2_3_0_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [0, 2] tree_2_3 = true := by decide +kernel
private theorem v_2_3_0_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [0, 3] tree_2_3 = true := by decide +kernel
private theorem v_2_3_1_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [1, 0] tree_2_3 = true := by decide +kernel
private theorem v_2_3_1_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [1, 1] tree_2_3 = true := by decide +kernel
private theorem v_2_3_1_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [1, 2] tree_2_3 = true := by decide +kernel
private theorem v_2_3_1_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [1, 3] tree_2_3 = true := by decide +kernel
private theorem v_2_3_2_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [2, 0] tree_2_3 = true := by decide +kernel
private theorem v_2_3_2_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [2, 1] tree_2_3 = true := by decide +kernel
private theorem v_2_3_2_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [2, 2] tree_2_3 = true := by decide +kernel
private theorem v_2_3_2_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [2, 3] tree_2_3 = true := by decide +kernel
private theorem v_2_3_3_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [3, 0] tree_2_3 = true := by decide +kernel
private theorem v_2_3_3_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [3, 1] tree_2_3 = true := by decide +kernel
private theorem v_2_3_3_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [3, 2] tree_2_3 = true := by decide +kernel
private theorem v_2_3_3_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [3, 3] tree_2_3 = true := by decide +kernel
theorem valid_2_3 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] tree_2_3 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) (checkClusterPath_split4 (p := [0]) (by decide +kernel) v_2_3_0_0 v_2_3_0_1 v_2_3_0_2 v_2_3_0_3) (checkClusterPath_split4 (p := [1]) (by decide +kernel) v_2_3_1_0 v_2_3_1_1 v_2_3_1_2 v_2_3_1_3) (checkClusterPath_split4 (p := [2]) (by decide +kernel) v_2_3_2_0 v_2_3_2_1 v_2_3_2_2 v_2_3_2_3) (checkClusterPath_split4 (p := [3]) (by decide +kernel) v_2_3_3_0 v_2_3_3_1 v_2_3_3_2 v_2_3_3_3))

private theorem v_2_4_0_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [0, 0] tree_2_4 = true := by decide +kernel
private theorem v_2_4_0_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [0, 1] tree_2_4 = true := by decide +kernel
private theorem v_2_4_0_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [0, 2] tree_2_4 = true := by decide +kernel
private theorem v_2_4_0_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [0, 3] tree_2_4 = true := by decide +kernel
private theorem v_2_4_1_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [1, 0] tree_2_4 = true := by decide +kernel
private theorem v_2_4_1_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [1, 1] tree_2_4 = true := by decide +kernel
private theorem v_2_4_1_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [1, 2] tree_2_4 = true := by decide +kernel
private theorem v_2_4_1_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [1, 3] tree_2_4 = true := by decide +kernel
private theorem v_2_4_2_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [2, 0] tree_2_4 = true := by decide +kernel
private theorem v_2_4_2_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [2, 1] tree_2_4 = true := by decide +kernel
private theorem v_2_4_2_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [2, 2] tree_2_4 = true := by decide +kernel
private theorem v_2_4_2_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [2, 3] tree_2_4 = true := by decide +kernel
private theorem v_2_4_3_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [3, 0] tree_2_4 = true := by decide +kernel
private theorem v_2_4_3_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [3, 1] tree_2_4 = true := by decide +kernel
private theorem v_2_4_3_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [3, 2] tree_2_4 = true := by decide +kernel
private theorem v_2_4_3_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [3, 3] tree_2_4 = true := by decide +kernel
theorem valid_2_4 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] tree_2_4 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) (checkClusterPath_split4 (p := [0]) (by decide +kernel) v_2_4_0_0 v_2_4_0_1 v_2_4_0_2 v_2_4_0_3) (checkClusterPath_split4 (p := [1]) (by decide +kernel) v_2_4_1_0 v_2_4_1_1 v_2_4_1_2 v_2_4_1_3) (checkClusterPath_split4 (p := [2]) (by decide +kernel) v_2_4_2_0 v_2_4_2_1 v_2_4_2_2 v_2_4_2_3) (checkClusterPath_split4 (p := [3]) (by decide +kernel) v_2_4_3_0 v_2_4_3_1 v_2_4_3_2 v_2_4_3_3))

private theorem v_2_5_0_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [0, 0] tree_2_5 = true := by decide +kernel
private theorem v_2_5_0_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [0, 1] tree_2_5 = true := by decide +kernel
private theorem v_2_5_0_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [0, 2] tree_2_5 = true := by decide +kernel
private theorem v_2_5_0_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [0, 3] tree_2_5 = true := by decide +kernel
private theorem v_2_5_1_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [1, 0] tree_2_5 = true := by decide +kernel
private theorem v_2_5_1_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [1, 1] tree_2_5 = true := by decide +kernel
private theorem v_2_5_1_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [1, 2] tree_2_5 = true := by decide +kernel
private theorem v_2_5_1_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [1, 3] tree_2_5 = true := by decide +kernel
private theorem v_2_5_2_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [2, 0] tree_2_5 = true := by decide +kernel
private theorem v_2_5_2_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [2, 1] tree_2_5 = true := by decide +kernel
private theorem v_2_5_2_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [2, 2] tree_2_5 = true := by decide +kernel
private theorem v_2_5_2_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [2, 3] tree_2_5 = true := by decide +kernel
private theorem v_2_5_3_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [3, 0] tree_2_5 = true := by decide +kernel
private theorem v_2_5_3_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [3, 1] tree_2_5 = true := by decide +kernel
private theorem v_2_5_3_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [3, 2] tree_2_5 = true := by decide +kernel
private theorem v_2_5_3_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [3, 3] tree_2_5 = true := by decide +kernel
theorem valid_2_5 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] tree_2_5 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) (checkClusterPath_split4 (p := [0]) (by decide +kernel) v_2_5_0_0 v_2_5_0_1 v_2_5_0_2 v_2_5_0_3) (checkClusterPath_split4 (p := [1]) (by decide +kernel) v_2_5_1_0 v_2_5_1_1 v_2_5_1_2 v_2_5_1_3) (checkClusterPath_split4 (p := [2]) (by decide +kernel) v_2_5_2_0 v_2_5_2_1 v_2_5_2_2 v_2_5_2_3) (checkClusterPath_split4 (p := [3]) (by decide +kernel) v_2_5_3_0 v_2_5_3_1 v_2_5_3_2 v_2_5_3_3))

private theorem v_2_6_0_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [0, 0] tree_2_6 = true := by decide +kernel
private theorem v_2_6_0_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [0, 1] tree_2_6 = true := by decide +kernel
private theorem v_2_6_0_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [0, 2] tree_2_6 = true := by decide +kernel
private theorem v_2_6_0_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [0, 3] tree_2_6 = true := by decide +kernel
private theorem v_2_6_1_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [1, 0] tree_2_6 = true := by decide +kernel
private theorem v_2_6_1_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [1, 1] tree_2_6 = true := by decide +kernel
private theorem v_2_6_1_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [1, 2] tree_2_6 = true := by decide +kernel
private theorem v_2_6_1_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [1, 3] tree_2_6 = true := by decide +kernel
private theorem v_2_6_2_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [2, 0] tree_2_6 = true := by decide +kernel
private theorem v_2_6_2_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [2, 1] tree_2_6 = true := by decide +kernel
private theorem v_2_6_2_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [2, 2] tree_2_6 = true := by decide +kernel
private theorem v_2_6_2_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [2, 3] tree_2_6 = true := by decide +kernel
private theorem v_2_6_3_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [3, 0] tree_2_6 = true := by decide +kernel
private theorem v_2_6_3_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [3, 1] tree_2_6 = true := by decide +kernel
private theorem v_2_6_3_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [3, 2] tree_2_6 = true := by decide +kernel
private theorem v_2_6_3_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [3, 3] tree_2_6 = true := by decide +kernel
theorem valid_2_6 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] tree_2_6 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) (checkClusterPath_split4 (p := [0]) (by decide +kernel) v_2_6_0_0 v_2_6_0_1 v_2_6_0_2 v_2_6_0_3) (checkClusterPath_split4 (p := [1]) (by decide +kernel) v_2_6_1_0 v_2_6_1_1 v_2_6_1_2 v_2_6_1_3) (checkClusterPath_split4 (p := [2]) (by decide +kernel) v_2_6_2_0 v_2_6_2_1 v_2_6_2_2 v_2_6_2_3) (checkClusterPath_split4 (p := [3]) (by decide +kernel) v_2_6_3_0 v_2_6_3_1 v_2_6_3_2 v_2_6_3_3))

private theorem v_2_7_root :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] [] tree_2_7 = true := by decide +kernel
theorem valid_2_7 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨2, by decide⟩) [] tree_2_7 = true :=
  v_2_7_root

private theorem v_3_0_root :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [] tree_3_0 = true := by decide +kernel
theorem valid_3_0 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] tree_3_0 = true :=
  v_3_0_root

private theorem v_3_1_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [0] tree_3_1 = true := by decide +kernel
private theorem v_3_1_1_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [1, 0] tree_3_1 = true := by decide +kernel
private theorem v_3_1_1_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [1, 1] tree_3_1 = true := by decide +kernel
private theorem v_3_1_1_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [1, 2] tree_3_1 = true := by decide +kernel
private theorem v_3_1_1_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [1, 3] tree_3_1 = true := by decide +kernel
private theorem v_3_1_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [2] tree_3_1 = true := by decide +kernel
private theorem v_3_1_3_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [3, 0] tree_3_1 = true := by decide +kernel
private theorem v_3_1_3_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [3, 1] tree_3_1 = true := by decide +kernel
private theorem v_3_1_3_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [3, 2] tree_3_1 = true := by decide +kernel
private theorem v_3_1_3_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [3, 3] tree_3_1 = true := by decide +kernel
theorem valid_3_1 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] tree_3_1 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) v_3_1_0 (checkClusterPath_split4 (p := [1]) (by decide +kernel) v_3_1_1_0 v_3_1_1_1 v_3_1_1_2 v_3_1_1_3) v_3_1_2 (checkClusterPath_split4 (p := [3]) (by decide +kernel) v_3_1_3_0 v_3_1_3_1 v_3_1_3_2 v_3_1_3_3))

private theorem v_3_2_0_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [0, 0] tree_3_2 = true := by decide +kernel
private theorem v_3_2_0_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [0, 1] tree_3_2 = true := by decide +kernel
private theorem v_3_2_0_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [0, 2] tree_3_2 = true := by decide +kernel
private theorem v_3_2_0_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [0, 3] tree_3_2 = true := by decide +kernel
private theorem v_3_2_1_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [1, 0] tree_3_2 = true := by decide +kernel
private theorem v_3_2_1_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [1, 1] tree_3_2 = true := by decide +kernel
private theorem v_3_2_1_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [1, 2] tree_3_2 = true := by decide +kernel
private theorem v_3_2_1_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [1, 3] tree_3_2 = true := by decide +kernel
private theorem v_3_2_2_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [2, 0] tree_3_2 = true := by decide +kernel
private theorem v_3_2_2_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [2, 1] tree_3_2 = true := by decide +kernel
private theorem v_3_2_2_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [2, 2] tree_3_2 = true := by decide +kernel
private theorem v_3_2_2_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [2, 3] tree_3_2 = true := by decide +kernel
private theorem v_3_2_3_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [3, 0] tree_3_2 = true := by decide +kernel
private theorem v_3_2_3_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [3, 1] tree_3_2 = true := by decide +kernel
private theorem v_3_2_3_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [3, 2] tree_3_2 = true := by decide +kernel
private theorem v_3_2_3_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [3, 3] tree_3_2 = true := by decide +kernel
theorem valid_3_2 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] tree_3_2 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) (checkClusterPath_split4 (p := [0]) (by decide +kernel) v_3_2_0_0 v_3_2_0_1 v_3_2_0_2 v_3_2_0_3) (checkClusterPath_split4 (p := [1]) (by decide +kernel) v_3_2_1_0 v_3_2_1_1 v_3_2_1_2 v_3_2_1_3) (checkClusterPath_split4 (p := [2]) (by decide +kernel) v_3_2_2_0 v_3_2_2_1 v_3_2_2_2 v_3_2_2_3) (checkClusterPath_split4 (p := [3]) (by decide +kernel) v_3_2_3_0 v_3_2_3_1 v_3_2_3_2 v_3_2_3_3))

private theorem v_3_3_0_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [0, 0] tree_3_3 = true := by decide +kernel
private theorem v_3_3_0_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [0, 1] tree_3_3 = true := by decide +kernel
private theorem v_3_3_0_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [0, 2] tree_3_3 = true := by decide +kernel
private theorem v_3_3_0_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [0, 3] tree_3_3 = true := by decide +kernel
private theorem v_3_3_1_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [1, 0] tree_3_3 = true := by decide +kernel
private theorem v_3_3_1_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [1, 1] tree_3_3 = true := by decide +kernel
private theorem v_3_3_1_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [1, 2] tree_3_3 = true := by decide +kernel
private theorem v_3_3_1_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [1, 3] tree_3_3 = true := by decide +kernel
private theorem v_3_3_2_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [2, 0] tree_3_3 = true := by decide +kernel
private theorem v_3_3_2_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [2, 1] tree_3_3 = true := by decide +kernel
private theorem v_3_3_2_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [2, 2] tree_3_3 = true := by decide +kernel
private theorem v_3_3_2_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [2, 3] tree_3_3 = true := by decide +kernel
private theorem v_3_3_3_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [3, 0] tree_3_3 = true := by decide +kernel
private theorem v_3_3_3_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [3, 1] tree_3_3 = true := by decide +kernel
private theorem v_3_3_3_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [3, 2] tree_3_3 = true := by decide +kernel
private theorem v_3_3_3_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [3, 3] tree_3_3 = true := by decide +kernel
theorem valid_3_3 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] tree_3_3 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) (checkClusterPath_split4 (p := [0]) (by decide +kernel) v_3_3_0_0 v_3_3_0_1 v_3_3_0_2 v_3_3_0_3) (checkClusterPath_split4 (p := [1]) (by decide +kernel) v_3_3_1_0 v_3_3_1_1 v_3_3_1_2 v_3_3_1_3) (checkClusterPath_split4 (p := [2]) (by decide +kernel) v_3_3_2_0 v_3_3_2_1 v_3_3_2_2 v_3_3_2_3) (checkClusterPath_split4 (p := [3]) (by decide +kernel) v_3_3_3_0 v_3_3_3_1 v_3_3_3_2 v_3_3_3_3))

private theorem v_3_4_0_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [0, 0] tree_3_4 = true := by decide +kernel
private theorem v_3_4_0_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [0, 1] tree_3_4 = true := by decide +kernel
private theorem v_3_4_0_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [0, 2] tree_3_4 = true := by decide +kernel
private theorem v_3_4_0_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [0, 3] tree_3_4 = true := by decide +kernel
private theorem v_3_4_1_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [1, 0] tree_3_4 = true := by decide +kernel
private theorem v_3_4_1_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [1, 1] tree_3_4 = true := by decide +kernel
private theorem v_3_4_1_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [1, 2] tree_3_4 = true := by decide +kernel
private theorem v_3_4_1_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [1, 3] tree_3_4 = true := by decide +kernel
private theorem v_3_4_2_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [2, 0] tree_3_4 = true := by decide +kernel
private theorem v_3_4_2_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [2, 1] tree_3_4 = true := by decide +kernel
private theorem v_3_4_2_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [2, 2] tree_3_4 = true := by decide +kernel
private theorem v_3_4_2_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [2, 3] tree_3_4 = true := by decide +kernel
private theorem v_3_4_3_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [3, 0] tree_3_4 = true := by decide +kernel
private theorem v_3_4_3_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [3, 1] tree_3_4 = true := by decide +kernel
private theorem v_3_4_3_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [3, 2] tree_3_4 = true := by decide +kernel
private theorem v_3_4_3_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [3, 3] tree_3_4 = true := by decide +kernel
theorem valid_3_4 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] tree_3_4 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) (checkClusterPath_split4 (p := [0]) (by decide +kernel) v_3_4_0_0 v_3_4_0_1 v_3_4_0_2 v_3_4_0_3) (checkClusterPath_split4 (p := [1]) (by decide +kernel) v_3_4_1_0 v_3_4_1_1 v_3_4_1_2 v_3_4_1_3) (checkClusterPath_split4 (p := [2]) (by decide +kernel) v_3_4_2_0 v_3_4_2_1 v_3_4_2_2 v_3_4_2_3) (checkClusterPath_split4 (p := [3]) (by decide +kernel) v_3_4_3_0 v_3_4_3_1 v_3_4_3_2 v_3_4_3_3))

private theorem v_3_5_0_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [0, 0] tree_3_5 = true := by decide +kernel
private theorem v_3_5_0_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [0, 1] tree_3_5 = true := by decide +kernel
private theorem v_3_5_0_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [0, 2] tree_3_5 = true := by decide +kernel
private theorem v_3_5_0_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [0, 3] tree_3_5 = true := by decide +kernel
private theorem v_3_5_1_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [1, 0] tree_3_5 = true := by decide +kernel
private theorem v_3_5_1_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [1, 1] tree_3_5 = true := by decide +kernel
private theorem v_3_5_1_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [1, 2] tree_3_5 = true := by decide +kernel
private theorem v_3_5_1_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [1, 3] tree_3_5 = true := by decide +kernel
private theorem v_3_5_2_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [2, 0] tree_3_5 = true := by decide +kernel
private theorem v_3_5_2_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [2, 1] tree_3_5 = true := by decide +kernel
private theorem v_3_5_2_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [2, 2] tree_3_5 = true := by decide +kernel
private theorem v_3_5_2_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [2, 3] tree_3_5 = true := by decide +kernel
private theorem v_3_5_3_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [3, 0] tree_3_5 = true := by decide +kernel
private theorem v_3_5_3_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [3, 1] tree_3_5 = true := by decide +kernel
private theorem v_3_5_3_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [3, 2] tree_3_5 = true := by decide +kernel
private theorem v_3_5_3_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [3, 3] tree_3_5 = true := by decide +kernel
theorem valid_3_5 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] tree_3_5 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) (checkClusterPath_split4 (p := [0]) (by decide +kernel) v_3_5_0_0 v_3_5_0_1 v_3_5_0_2 v_3_5_0_3) (checkClusterPath_split4 (p := [1]) (by decide +kernel) v_3_5_1_0 v_3_5_1_1 v_3_5_1_2 v_3_5_1_3) (checkClusterPath_split4 (p := [2]) (by decide +kernel) v_3_5_2_0 v_3_5_2_1 v_3_5_2_2 v_3_5_2_3) (checkClusterPath_split4 (p := [3]) (by decide +kernel) v_3_5_3_0 v_3_5_3_1 v_3_5_3_2 v_3_5_3_3))

private theorem v_3_6_0_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [0, 0] tree_3_6 = true := by decide +kernel
private theorem v_3_6_0_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [0, 1] tree_3_6 = true := by decide +kernel
private theorem v_3_6_0_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [0, 2] tree_3_6 = true := by decide +kernel
private theorem v_3_6_0_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [0, 3] tree_3_6 = true := by decide +kernel
private theorem v_3_6_1_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [1, 0] tree_3_6 = true := by decide +kernel
private theorem v_3_6_1_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [1, 1] tree_3_6 = true := by decide +kernel
private theorem v_3_6_1_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [1, 2] tree_3_6 = true := by decide +kernel
private theorem v_3_6_1_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [1, 3] tree_3_6 = true := by decide +kernel
private theorem v_3_6_2_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [2, 0] tree_3_6 = true := by decide +kernel
private theorem v_3_6_2_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [2, 1] tree_3_6 = true := by decide +kernel
private theorem v_3_6_2_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [2, 2] tree_3_6 = true := by decide +kernel
private theorem v_3_6_2_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [2, 3] tree_3_6 = true := by decide +kernel
private theorem v_3_6_3_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [3, 0] tree_3_6 = true := by decide +kernel
private theorem v_3_6_3_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [3, 1] tree_3_6 = true := by decide +kernel
private theorem v_3_6_3_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [3, 2] tree_3_6 = true := by decide +kernel
private theorem v_3_6_3_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [3, 3] tree_3_6 = true := by decide +kernel
theorem valid_3_6 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] tree_3_6 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) (checkClusterPath_split4 (p := [0]) (by decide +kernel) v_3_6_0_0 v_3_6_0_1 v_3_6_0_2 v_3_6_0_3) (checkClusterPath_split4 (p := [1]) (by decide +kernel) v_3_6_1_0 v_3_6_1_1 v_3_6_1_2 v_3_6_1_3) (checkClusterPath_split4 (p := [2]) (by decide +kernel) v_3_6_2_0 v_3_6_2_1 v_3_6_2_2 v_3_6_2_3) (checkClusterPath_split4 (p := [3]) (by decide +kernel) v_3_6_3_0 v_3_6_3_1 v_3_6_3_2 v_3_6_3_3))

private theorem v_3_7_root :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] [] tree_3_7 = true := by decide +kernel
theorem valid_3_7 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨3, by decide⟩) [] tree_3_7 = true :=
  v_3_7_root

private theorem v_4_0_root :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [] tree_4_0 = true := by decide +kernel
theorem valid_4_0 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] tree_4_0 = true :=
  v_4_0_root

private theorem v_4_1_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [0] tree_4_1 = true := by decide +kernel
private theorem v_4_1_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [1] tree_4_1 = true := by decide +kernel
private theorem v_4_1_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [2] tree_4_1 = true := by decide +kernel
private theorem v_4_1_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [3] tree_4_1 = true := by decide +kernel
theorem valid_4_1 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] tree_4_1 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) v_4_1_0 v_4_1_1 v_4_1_2 v_4_1_3)

private theorem v_4_2_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [0] tree_4_2 = true := by decide +kernel
private theorem v_4_2_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [1] tree_4_2 = true := by decide +kernel
private theorem v_4_2_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [2] tree_4_2 = true := by decide +kernel
private theorem v_4_2_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [3] tree_4_2 = true := by decide +kernel
theorem valid_4_2 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] tree_4_2 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) v_4_2_0 v_4_2_1 v_4_2_2 v_4_2_3)

private theorem v_4_3_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [0] tree_4_3 = true := by decide +kernel
private theorem v_4_3_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [1] tree_4_3 = true := by decide +kernel
private theorem v_4_3_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [2] tree_4_3 = true := by decide +kernel
private theorem v_4_3_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [3] tree_4_3 = true := by decide +kernel
theorem valid_4_3 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] tree_4_3 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) v_4_3_0 v_4_3_1 v_4_3_2 v_4_3_3)

private theorem v_4_4_0_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [0, 0] tree_4_4 = true := by decide +kernel
private theorem v_4_4_0_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [0, 1] tree_4_4 = true := by decide +kernel
private theorem v_4_4_0_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [0, 2] tree_4_4 = true := by decide +kernel
private theorem v_4_4_0_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [0, 3] tree_4_4 = true := by decide +kernel
private theorem v_4_4_1_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [1, 0] tree_4_4 = true := by decide +kernel
private theorem v_4_4_1_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [1, 1] tree_4_4 = true := by decide +kernel
private theorem v_4_4_1_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [1, 2] tree_4_4 = true := by decide +kernel
private theorem v_4_4_1_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [1, 3] tree_4_4 = true := by decide +kernel
private theorem v_4_4_2_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [2, 0] tree_4_4 = true := by decide +kernel
private theorem v_4_4_2_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [2, 1] tree_4_4 = true := by decide +kernel
private theorem v_4_4_2_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [2, 2] tree_4_4 = true := by decide +kernel
private theorem v_4_4_2_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [2, 3] tree_4_4 = true := by decide +kernel
private theorem v_4_4_3_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [3, 0] tree_4_4 = true := by decide +kernel
private theorem v_4_4_3_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [3, 1] tree_4_4 = true := by decide +kernel
private theorem v_4_4_3_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [3, 2] tree_4_4 = true := by decide +kernel
private theorem v_4_4_3_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [3, 3] tree_4_4 = true := by decide +kernel
theorem valid_4_4 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] tree_4_4 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) (checkClusterPath_split4 (p := [0]) (by decide +kernel) v_4_4_0_0 v_4_4_0_1 v_4_4_0_2 v_4_4_0_3) (checkClusterPath_split4 (p := [1]) (by decide +kernel) v_4_4_1_0 v_4_4_1_1 v_4_4_1_2 v_4_4_1_3) (checkClusterPath_split4 (p := [2]) (by decide +kernel) v_4_4_2_0 v_4_4_2_1 v_4_4_2_2 v_4_4_2_3) (checkClusterPath_split4 (p := [3]) (by decide +kernel) v_4_4_3_0 v_4_4_3_1 v_4_4_3_2 v_4_4_3_3))

private theorem v_4_5_0_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [0, 0] tree_4_5 = true := by decide +kernel
private theorem v_4_5_0_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [0, 1] tree_4_5 = true := by decide +kernel
private theorem v_4_5_0_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [0, 2] tree_4_5 = true := by decide +kernel
private theorem v_4_5_0_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [0, 3] tree_4_5 = true := by decide +kernel
private theorem v_4_5_1_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [1, 0] tree_4_5 = true := by decide +kernel
private theorem v_4_5_1_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [1, 1] tree_4_5 = true := by decide +kernel
private theorem v_4_5_1_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [1, 2] tree_4_5 = true := by decide +kernel
private theorem v_4_5_1_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [1, 3] tree_4_5 = true := by decide +kernel
private theorem v_4_5_2_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [2, 0] tree_4_5 = true := by decide +kernel
private theorem v_4_5_2_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [2, 1] tree_4_5 = true := by decide +kernel
private theorem v_4_5_2_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [2, 2] tree_4_5 = true := by decide +kernel
private theorem v_4_5_2_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [2, 3] tree_4_5 = true := by decide +kernel
private theorem v_4_5_3_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [3, 0] tree_4_5 = true := by decide +kernel
private theorem v_4_5_3_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [3, 1] tree_4_5 = true := by decide +kernel
private theorem v_4_5_3_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [3, 2] tree_4_5 = true := by decide +kernel
private theorem v_4_5_3_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [3, 3] tree_4_5 = true := by decide +kernel
theorem valid_4_5 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] tree_4_5 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) (checkClusterPath_split4 (p := [0]) (by decide +kernel) v_4_5_0_0 v_4_5_0_1 v_4_5_0_2 v_4_5_0_3) (checkClusterPath_split4 (p := [1]) (by decide +kernel) v_4_5_1_0 v_4_5_1_1 v_4_5_1_2 v_4_5_1_3) (checkClusterPath_split4 (p := [2]) (by decide +kernel) v_4_5_2_0 v_4_5_2_1 v_4_5_2_2 v_4_5_2_3) (checkClusterPath_split4 (p := [3]) (by decide +kernel) v_4_5_3_0 v_4_5_3_1 v_4_5_3_2 v_4_5_3_3))

private theorem v_4_6_0_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [0, 0] tree_4_6 = true := by decide +kernel
private theorem v_4_6_0_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [0, 1] tree_4_6 = true := by decide +kernel
private theorem v_4_6_0_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [0, 2] tree_4_6 = true := by decide +kernel
private theorem v_4_6_0_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [0, 3] tree_4_6 = true := by decide +kernel
private theorem v_4_6_1_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [1, 0] tree_4_6 = true := by decide +kernel
private theorem v_4_6_1_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [1, 1] tree_4_6 = true := by decide +kernel
private theorem v_4_6_1_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [1, 2] tree_4_6 = true := by decide +kernel
private theorem v_4_6_1_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [1, 3] tree_4_6 = true := by decide +kernel
private theorem v_4_6_2_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [2, 0] tree_4_6 = true := by decide +kernel
private theorem v_4_6_2_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [2, 1] tree_4_6 = true := by decide +kernel
private theorem v_4_6_2_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [2, 2] tree_4_6 = true := by decide +kernel
private theorem v_4_6_2_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [2, 3] tree_4_6 = true := by decide +kernel
private theorem v_4_6_3_0 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [3, 0] tree_4_6 = true := by decide +kernel
private theorem v_4_6_3_1 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [3, 1] tree_4_6 = true := by decide +kernel
private theorem v_4_6_3_2 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [3, 2] tree_4_6 = true := by decide +kernel
private theorem v_4_6_3_3 :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [3, 3] tree_4_6 = true := by decide +kernel
theorem valid_4_6 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] tree_4_6 = true :=
  (checkClusterPath_split4 (p := []) (by decide +kernel) (checkClusterPath_split4 (p := [0]) (by decide +kernel) v_4_6_0_0 v_4_6_0_1 v_4_6_0_2 v_4_6_0_3) (checkClusterPath_split4 (p := [1]) (by decide +kernel) v_4_6_1_0 v_4_6_1_1 v_4_6_1_2 v_4_6_1_3) (checkClusterPath_split4 (p := [2]) (by decide +kernel) v_4_6_2_0 v_4_6_2_1 v_4_6_2_2 v_4_6_2_3) (checkClusterPath_split4 (p := [3]) (by decide +kernel) v_4_6_3_0 v_4_6_3_1 v_4_6_3_2 v_4_6_3_3))

private theorem v_4_7_root :
    checkClusterPath (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] [] tree_4_7 = true := by decide +kernel
theorem valid_4_7 :
    checkClusterNode (alphaNum ⟨1, by decide⟩) (alphaDen ⟨1, by decide⟩) (ringTrSq ⟨4, by decide⟩) [] tree_4_7 = true :=
  v_4_7_root

end M036.MovePoolValid1A
end
