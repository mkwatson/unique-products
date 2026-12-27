module
public import Order.Hyperbolic3.M036.MovePoolEngine

/-!
# Path-splitting utilities for `ClusterTree` validity certification

Provides `checkClusterPath` and its binary/quaternary splitting lemmas so every
leaf and internal node of the `4 × 48` `ClusterTree` move pools is verified in
small `decide +kernel` chunks within the default heartbeat limit.
-/

@[expose] public section
namespace M036.MovePoolValidUtil

open M036.MovePoolEngine

abbrev AncList := List (Int × Nat × Nat × Nat × Nat × Nat × Nat × Nat)

def checkClusterPath (num den : Int) (minTrSq : Nat) (ancs : AncList) :
    List Nat → ClusterTree → Bool
  | [], t => checkClusterNode num den minTrSq ancs t
  | i :: is, .node2 minF maxU10 v1r v1i v2r v2i a10 b10 c0 c1 =>
      let ancs' := (minF, maxU10, v1r, v1i, v2r, v2i, a10, b10) :: ancs
      match i with
      | 0 => checkClusterPath num den minTrSq ancs' is c0
      | _ => checkClusterPath num den minTrSq ancs' is c1
  | i :: is, .node4 minF maxU10 v1r v1i v2r v2i a10 b10 c0 c1 c2 c3 =>
      let ancs' := (minF, maxU10, v1r, v1i, v2r, v2i, a10, b10) :: ancs
      match i with
      | 0 => checkClusterPath num den minTrSq ancs' is c0
      | 1 => checkClusterPath num den minTrSq ancs' is c1
      | 2 => checkClusterPath num den minTrSq ancs' is c2
      | _ => checkClusterPath num den minTrSq ancs' is c3
  | _ :: _, t => checkClusterNode num den minTrSq ancs t

def checkPathTop4 : List Nat → ClusterTree → Bool
  | [], .node2 _ _ v1r v1i v2r v2i _ _ _ _ => checkUnitU0 v1r v1i v2r v2i
  | [], .node4 _ _ v1r v1i v2r v2i _ _ _ _ _ _ => checkUnitU0 v1r v1i v2r v2i
  | [], _ => true
  | i :: is, .node2 _ _ _ _ _ _ _ _ c0 c1 =>
      match i with | 0 => checkPathTop4 is c0 | _ => checkPathTop4 is c1
  | i :: is, .node4 _ _ _ _ _ _ _ _ c0 c1 c2 c3 =>
      match i with
      | 0 => checkPathTop4 is c0 | 1 => checkPathTop4 is c1
      | 2 => checkPathTop4 is c2 | _ => checkPathTop4 is c3
  | _ :: _, _ => true

def checkPathTop2 : List Nat → ClusterTree → Bool
  | [], .node2 _ _ v1r v1i v2r v2i _ _ _ _ => checkUnitU0 v1r v1i v2r v2i
  | [], .node4 _ _ _ _ _ _ _ _ _ _ _ _ => false
  | [], _ => true
  | i :: is, .node2 _ _ _ _ _ _ _ _ c0 c1 =>
      match i with | 0 => checkPathTop2 is c0 | _ => checkPathTop2 is c1
  | i :: is, .node4 _ _ _ _ _ _ _ _ c0 c1 c2 c3 =>
      match i with
      | 0 => checkPathTop2 is c0 | 1 => checkPathTop2 is c1
      | 2 => checkPathTop2 is c2 | _ => checkPathTop2 is c3
  | _ :: _, _ => true

lemma checkClusterPath_split4 {num den : Int} {minTrSq : Nat}
    {ancs : AncList} {p : List Nat} {t : ClusterTree}
    (htop : checkPathTop4 p t = true)
    (h0 : checkClusterPath num den minTrSq ancs (p ++ [0]) t = true)
    (h1 : checkClusterPath num den minTrSq ancs (p ++ [1]) t = true)
    (h2 : checkClusterPath num den minTrSq ancs (p ++ [2]) t = true)
    (h3 : checkClusterPath num den minTrSq ancs (p ++ [3]) t = true) :
    checkClusterPath num den minTrSq ancs p t = true := by
  induction p generalizing ancs t with
  | nil =>
    cases t with
    | empty => rfl
    | leaf e => simpa [checkClusterPath] using h0
    | node2 minF maxU10 v1r v1i v2r v2i a10 b10 c0 c1 =>
      simp only [checkClusterPath, checkPathTop4, checkClusterNode, List.nil_append] at htop h0 h1 ⊢
      simp [htop, h0, h1]
    | node4 minF maxU10 v1r v1i v2r v2i a10 b10 c0 c1 c2 c3 =>
      simp only [checkClusterPath, checkPathTop4, checkClusterNode, List.nil_append] at htop h0 h1 h2 h3 ⊢
      simp [htop, h0, h1, h2, h3]
  | cons i is ih =>
    cases t with
    | empty => rfl
    | leaf e => simpa [checkClusterPath] using h0
    | node2 minF maxU10 v1r v1i v2r v2i a10 b10 c0 c1 =>
      cases i with
      | zero => exact ih htop h0 h1 h2 h3
      | succ _ => exact ih htop h0 h1 h2 h3
    | node4 minF maxU10 v1r v1i v2r v2i a10 b10 c0 c1 c2 c3 =>
      match i with
      | 0 => exact ih htop h0 h1 h2 h3
      | 1 => exact ih htop h0 h1 h2 h3
      | 2 => exact ih htop h0 h1 h2 h3
      | _ + 3 => exact ih htop h0 h1 h2 h3

lemma checkClusterPath_split2 {num den : Int} {minTrSq : Nat}
    {ancs : AncList} {p : List Nat} {t : ClusterTree}
    (htop : checkPathTop2 p t = true)
    (h0 : checkClusterPath num den minTrSq ancs (p ++ [0]) t = true)
    (h1 : checkClusterPath num den minTrSq ancs (p ++ [1]) t = true) :
    checkClusterPath num den minTrSq ancs p t = true := by
  induction p generalizing ancs t with
  | nil =>
    cases t with
    | empty => rfl
    | leaf e => simpa [checkClusterPath] using h0
    | node2 minF maxU10 v1r v1i v2r v2i a10 b10 c0 c1 =>
      simp only [checkClusterPath, checkPathTop2, checkClusterNode, List.nil_append] at htop h0 h1 ⊢
      simp [htop, h0, h1]
    | node4 minF maxU10 v1r v1i v2r v2i a10 b10 c0 c1 c2 c3 =>
      simp [checkPathTop2] at htop
  | cons i is ih =>
    cases t with
    | empty => rfl
    | leaf e => simpa [checkClusterPath] using h0
    | node2 minF maxU10 v1r v1i v2r v2i a10 b10 c0 c1 =>
      cases i with
      | zero => exact ih htop h0 h1
      | succ _ => exact ih htop h0 h1
    | node4 minF maxU10 v1r v1i v2r v2i a10 b10 c0 c1 c2 c3 =>
      match i with
      | 0 => exact ih htop h0 h1
      | 1 => exact ih htop h0 h1
      | 2 => exact ih htop h0 h1
      | _ + 3 => exact ih htop h0 h1

lemma valid_all_of_entries {num den : Int} {pool : Fin 6 → Fin 8 → ClusterTree}
    (h : ∀ (rg : Fin 6) (fb : Fin 8),
      checkClusterNode num den (ringTrSq rg) [] (pool rg fb) = true) :
    (List.finRange 6).all (fun rg => (List.finRange 8).all fun fb =>
      checkClusterNode num den (ringTrSq rg) [] (pool rg fb)) = true := by
  simp only [List.all_eq_true]
  intro rg _ fb _
  exact h rg fb

end M036.MovePoolValidUtil
end
