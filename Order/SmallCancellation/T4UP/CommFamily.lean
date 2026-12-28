/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.SmallCancellation.T4UP.PosNonUP
public import Order.SmallCancellation.T4UP.PosPieces
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic

/-!
# Commutator `C'(λ)-T(4)` Family `CommT4Group m` (`H₁ ≃ ℤ²`)

This module proves all non-torsion parts of `commT4Group_h1Z2_cPrime_t4_not_uniqueProds`
uniformly in `m` (and the torsion-free conclusion parameterized by the `C'(1/8)` torsion theorem):
- `SatisfiesT (commT4Rels m) 4` for all `m ≥ 1` via bipartite generator-parity coloring of the
  star graph.
- `Abelianization (CommT4Group m) ≃* Multiplicative (ℤ × ℤ)` for all `m ≥ 1`.
- Failure of `UniqueProds`, `Collision.Diffuse`, and `Collision.IsLeftOrderable` for all `m ≥ 1`
  via `twoMonoid_not_uniqueProds` and a homomorphism into `DihedralGroup (2 * m * (m + 2))`.
- Exact length `4 * m * (m + 2)`, `NoProperPower`, uniform piece bound `≤ 16 * m - 15`, and
  `SatisfiesCPrime` for all `m ≥ 3` (by reduction to `posT4Rels m`).
-/

public section

namespace T4UP.Proof

open Classify Ivanov SignLaw

/-! ### Part 1: Block substitution `substComm` and letter-level structure -/

/-- Substitute generator `0` by `commA = [g0, g1, G0, G1]` and generator `1` by
`commB = [g0, G1, G0, g1]` on a positive word. -/
def substComm (w : Word 2) : Word 2 :=
  w.flatMap fun l ↦ if l.1 = 0 then commA else commB

lemma substComm_append (u v : Word 2) :
    substComm (u ++ v) = substComm u ++ substComm v := by
  simp [substComm]

lemma substComm_repeatWord (w : Word 2) (k : ℕ) :
    substComm (repeatWord w k) = repeatWord (substComm w) k := by
  induction k with
  | zero => simp [substComm, repeatWord]
  | succ k ih => rw [repeatWord, substComm_append, ih, repeatWord]

lemma substComm_posT4Rel1 (m : ℕ) :
    commT4Rel1 m = substComm (posT4Rel1 m) := by
  induction m with
  | zero => simp [commT4Rel1, posT4Rel1, substComm]
  | succ m ih =>
    have h1 : commT4Rel1 (m + 1) =
        commT4Rel1 m ++ (repeatWord (commA ++ commB) (m + 1) ++ commA) := by
      simp [commT4Rel1, List.range_succ]
    have h2 : posT4Rel1 (m + 1) =
        posT4Rel1 m ++ (repeatWord [g0, g1] (m + 1) ++ [g0]) := by
      simp [posT4Rel1, List.range_succ]
    rw [h1, h2, substComm_append, substComm_append, substComm_repeatWord, ih]
    rfl

lemma substComm_posT4Rel2 (m : ℕ) :
    commT4Rel2 m = substComm (posT4Rel2 m) := by
  induction m with
  | zero => simp [commT4Rel2, posT4Rel2, substComm]
  | succ m ih =>
    have h1 : commT4Rel2 (m + 1) =
        commT4Rel2 m ++ (commB ++ repeatWord (commA ++ commB) (m + 1)) := by
      simp [commT4Rel2, List.range_succ]
    have h2 : posT4Rel2 (m + 1) =
        posT4Rel2 m ++ ([g1] ++ repeatWord [g0, g1] (m + 1)) := by
      simp [posT4Rel2, List.range_succ]
    rw [h1, h2, substComm_append, substComm_append, substComm_repeatWord, ih]
    rfl

lemma substComm_length (w : Word 2) : (substComm w).length = 4 * w.length := by
  induction w with
  | nil => simp [substComm]
  | cons a rest ih =>
    have h4 : (if a.1 = 0 then commA else commB).length = 4 := by split_ifs <;> rfl
    simp only [substComm, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega

lemma commT4Rel1_length (m : ℕ) : (commT4Rel1 m).length = 4 * m * (m + 2) := by
  rw [substComm_posT4Rel1, substComm_length, posT4Rel1_length]; ring

lemma commT4Rel2_length (m : ℕ) : (commT4Rel2 m).length = 4 * m * (m + 2) := by
  rw [substComm_posT4Rel2, substComm_length, posT4Rel2_length]; ring

lemma substComm_getElem (w : Word 2) (i : ℕ) (hi : i < (substComm w).length) :
    (substComm w)[i]'hi =
      (if (w[i / 4]'(by rw [substComm_length] at hi; omega)).1 = 0 then commA else commB)[i % 4]'(by
        split_ifs <;> simp [commA, commB] <;> omega) := by
  induction w generalizing i with
  | nil => simp [substComm] at hi
  | cons a rest ih =>
    have hblk_len : (if a.1 = 0 then commA else commB).length = 4 := by
      split_ifs <;> rfl
    have heq : substComm (a :: rest) = (if a.1 = 0 then commA else commB) ++ substComm rest := by
      simp [substComm]
    by_cases hlt : i < 4
    · have hdiv : i / 4 = 0 := Nat.div_eq_of_lt hlt
      have hmod : i % 4 = i := Nat.mod_eq_of_lt hlt
      simp only [heq]
      rw [List.getElem_append_left (by omega)]
      simp [hdiv, hmod]
    · have hge : 4 ≤ i := by omega
      have hi' : i - 4 < (substComm rest).length := by
        rw [substComm_length] at hi ⊢; simp at hi; omega
      have hdiv : i / 4 = (i - 4) / 4 + 1 := by omega
      have hmod : i % 4 = (i - 4) % 4 := by omega
      simp only [heq]
      rw [List.getElem_append_right (by omega)]
      have h1 := ih (i - 4) hi'
      simpa [hblk_len, hdiv, hmod] using h1

lemma substComm_getElem_gen (w : Word 2) (i : ℕ) (hi : i < (substComm w).length) :
    ((substComm w)[i]'hi).1 = if i % 2 = 0 then 0 else 1 := by
  rw [substComm_getElem w i hi]
  have h4 : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases h4 with h | h | h | h <;>
    split_ifs <;> simp [h, commA, commB, g0, g1, G0, G1] <;> omega

lemma substComm_isCyclicallyReduced (w : Word 2) : IsCyclicallyReduced (substComm w) := by
  intro i hi
  have hlen : (substComm w).length = 4 * w.length := substComm_length w
  have h1 := substComm_getElem_gen w i hi
  have h2 := substComm_getElem_gen w ((i + 1) % (substComm w).length)
    (Nat.mod_lt _ (Nat.zero_lt_of_lt hi))
  have hpar : ((i + 1) % (substComm w).length) % 2 = (i + 1) % 2 := by
    have hdvd : 2 ∣ (substComm w).length := ⟨2 * w.length, by omega⟩
    exact Nat.mod_mod_of_dvd (i + 1) hdvd
  rw [isInvLetter_eq_false_iff]
  rintro ⟨hgen, _⟩
  rw [h1, h2, hpar] at hgen
  by_cases hp : i % 2 = 0
  · have hp1 : (i + 1) % 2 ≠ 0 := by omega
    simp [hp, hp1] at hgen
  · have hp1 : (i + 1) % 2 = 0 := by omega
    simp [hp, hp1] at hgen

lemma substComm_rotateWord_mul4 (w : Word 2) (q : ℕ) :
    rotateWord (substComm w) (4 * q) = substComm (rotateWord w q) := by
  by_cases hw : w = []
  · subst hw; simp [substComm, rotateWord]
  · apply List.ext_getElem
    · simp [rotateWord_length, substComm_length]
    · intro i hi₁ hi₂
      simp only [rotateWord_getElem, substComm_getElem]
      have hwpos : 0 < w.length := List.length_pos_of_ne_nil hw
      have hlen : (substComm w).length = 4 * w.length := substComm_length w
      have hmod4 : (4 * q + i) % (4 * w.length) % 4 = i % 4 := by
        have hdvd : 4 ∣ 4 * w.length := ⟨w.length, rfl⟩
        rw [Nat.mod_mod_of_dvd _ hdvd]
        omega
      have hdiv4 : (4 * q + i) % (4 * w.length) / 4 = (q + i / 4) % w.length := by
        have h1 : (4 * q + i) % (4 * w.length) = 4 * ((q + i / 4) % w.length) + i % 4 := by
          have hdecomp : 4 * q + i = 4 * (q + i / 4) + i % 4 := by omega
          rw [hdecomp]
          have hdiv_eq : 4 * (q + i / 4) =
              (4 * w.length) * ((q + i / 4) / w.length) + 4 * ((q + i / 4) % w.length) := by
            have := Nat.div_add_mod (q + i / 4) w.length
            linarith
          rw [hdiv_eq, Nat.add_assoc, Nat.mul_add_mod]
          exact Nat.mod_eq_of_lt (by have := Nat.mod_lt (q + i / 4) hwpos; omega)
        rw [h1]
        omega
      simp only [hlen, hmod4, hdiv4]

/-! ### Part 2: Bipartite star graph and `T(4)` for `commT4Rels m` (`m ≥ 1`) -/

lemma commT4Rels_satisfiesT4 (m : ℕ) : SatisfiesT (commT4Rels m) 4 := by
  apply satisfiesT4_of_bipartite (commT4Rels m)
  refine ⟨fun l ↦ (l.1 == (0 : Fin 2)), fun x y hxy ↦ ?_⟩
  rcases hxy with ⟨r, ⟨r₀, hr₀, k, rfl | rfl⟩, hr, hx, hy⟩
  · have hsub : ∃ w : Word 2, r₀ = substComm w := by
      simp only [commT4Rels, List.mem_cons, List.not_mem_nil, or_false] at hr₀
      rcases hr₀ with rfl | rfl
      · exact ⟨posT4Rel1 m, substComm_posT4Rel1 m⟩
      · exact ⟨posT4Rel2 m, substComm_posT4Rel2 m⟩
    rcases hsub with ⟨w, rfl⟩
    have hlen_pos : 0 < (substComm w).length := by
      rw [← rotateWord_length (substComm w) k]; exact List.length_pos_of_ne_nil hr
    have hx_eq : x = (substComm w)[k % (substComm w).length]'(Nat.mod_lt _ hlen_pos) := by
      rw [← hx, List.head_eq_getElem, rotateWord_getElem]; simp
    have hy_eq : invLetter y =
        (substComm w)[(k + ((substComm w).length - 1)) % (substComm w).length]'(
          Nat.mod_lt _ hlen_pos) := by
      rw [← hy, List.getLast_eq_getElem, rotateWord_getElem]
      simp [rotateWord_length]
    have hx1 : x.1 = if (k % (substComm w).length) % 2 = 0 then 0 else 1 := by
      rw [hx_eq]; exact substComm_getElem_gen w _ _
    have hy1 : y.1 = if ((k + ((substComm w).length - 1)) % (substComm w).length) % 2 = 0
        then 0 else 1 := by
      have h := congrArg Prod.fst hy_eq
      simp only [invLetter] at h
      rw [h]; exact substComm_getElem_gen w _ _
    have hdvd : 2 ∣ (substComm w).length := ⟨2 * w.length, by rw [substComm_length]; ring⟩
    rw [Nat.mod_mod_of_dvd _ hdvd] at hx1 hy1
    have hpar : (k + ((substComm w).length - 1)) % 2 ≠ k % 2 := by
      rw [substComm_length] at hlen_pos ⊢; omega
    dsimp only
    rw [hx1, hy1]
    by_cases hk : k % 2 = 0
    · have hk' : (k + ((substComm w).length - 1)) % 2 ≠ 0 := by omega
      simp [hk, hk']
    · have hk' : (k + ((substComm w).length - 1)) % 2 = 0 := by omega
      simp [hk, hk']
  · have hsub : ∃ w : Word 2, r₀ = substComm w := by
      simp only [commT4Rels, List.mem_cons, List.not_mem_nil, or_false] at hr₀
      rcases hr₀ with rfl | rfl
      · exact ⟨posT4Rel1 m, substComm_posT4Rel1 m⟩
      · exact ⟨posT4Rel2 m, substComm_posT4Rel2 m⟩
    rcases hsub with ⟨w, rfl⟩
    have hlen_inv : (wordInv (substComm w)).length = (substComm w).length := wordInv_length _
    have hlen_pos : 0 < (substComm w).length := by
      rw [← hlen_inv, ← rotateWord_length (wordInv (substComm w)) k]
      exact List.length_pos_of_ne_nil hr
    have hinv_gen : ∀ (j : ℕ) (hj : j < (wordInv (substComm w)).length),
        ((wordInv (substComm w))[j]'hj).1 = if j % 2 = 0 then 1 else 0 := by
      intro j hj
      have hj' : (substComm w).length - 1 - j < (substComm w).length := by omega
      have h1 : ((wordInv (substComm w))[j]'hj).1 =
          ((substComm w)[(substComm w).length - 1 - j]'hj').1 := by
        simp [wordInv, List.getElem_reverse, List.getElem_map]
      rw [h1, substComm_getElem_gen]
      have hpar : ((substComm w).length - 1 - j) % 2 = 1 - j % 2 := by
        rw [hlen_inv] at hj
        rw [substComm_length] at hlen_pos hj ⊢; omega
      by_cases hje : j % 2 = 0
      · have : ((substComm w).length - 1 - j) % 2 ≠ 0 := by omega
        simp [hje, this]
      · have : ((substComm w).length - 1 - j) % 2 = 0 := by omega
        simp [hje, this]
    have hx_eq : x = (wordInv (substComm w))[k % (wordInv (substComm w)).length]'(
        Nat.mod_lt _ (by omega)) := by
      rw [← hx, List.head_eq_getElem, rotateWord_getElem]; simp
    have hy_eq : invLetter y =
        (wordInv (substComm w))[(k + ((wordInv (substComm w)).length - 1)) %
          (wordInv (substComm w)).length]'(Nat.mod_lt _ (by omega)) := by
      rw [← hy, List.getLast_eq_getElem, rotateWord_getElem]
      simp [rotateWord_length]
    have hx1 : x.1 = if (k % (wordInv (substComm w)).length) % 2 = 0 then 1 else 0 := by
      rw [hx_eq]; exact hinv_gen _ _
    have hy1 : y.1 = if ((k + ((wordInv (substComm w)).length - 1)) %
        (wordInv (substComm w)).length) % 2 = 0 then 1 else 0 := by
      have h := congrArg Prod.fst hy_eq
      simp only [invLetter] at h
      rw [h]; exact hinv_gen _ _
    have hdvd : 2 ∣ (wordInv (substComm w)).length :=
      ⟨2 * w.length, by rw [hlen_inv, substComm_length]; ring⟩
    rw [Nat.mod_mod_of_dvd _ hdvd] at hx1 hy1
    have hpar : (k + ((wordInv (substComm w)).length - 1)) % 2 ≠ k % 2 := by
      rw [hlen_inv]
      rw [substComm_length] at hlen_pos ⊢; omega
    dsimp only
    rw [hx1, hy1]
    by_cases hk : k % 2 = 0
    · have hk' : (k + ((wordInv (substComm w)).length - 1)) % 2 ≠ 0 := by omega
      simp [hk, hk']
    · have hk' : (k + ((wordInv (substComm w)).length - 1)) % 2 = 0 := by omega
      simp [hk, hk']

/-! ### Part 3: Abelianization `Abelianization (CommT4Group m) ≃* Multiplicative (ℤ × ℤ)` -/

private lemma freeGroup_lift_commA_eq_one {A : Type*} [CommGroup A] (f : Fin 2 → A) :
    FreeGroup.lift f (FreeGroup.mk commA) = 1 := by
  have h : commA = [g0] ++ [g1] ++ [G0] ++ [G1] := rfl
  rw [h, freeGroup_lift_append, freeGroup_lift_append, freeGroup_lift_append,
    freeGroup_lift_g0, freeGroup_lift_g1, freeGroup_lift_G0, freeGroup_lift_G1]
  calc
    f 0 * f 1 * (f 0)⁻¹ * (f 1)⁻¹ = (f 0 * (f 0)⁻¹) * (f 1 * (f 1)⁻¹) := by ac_rfl
    _ = 1 := by rw [mul_inv_cancel, mul_inv_cancel, mul_one]

private lemma freeGroup_lift_commB_eq_one {A : Type*} [CommGroup A] (f : Fin 2 → A) :
    FreeGroup.lift f (FreeGroup.mk commB) = 1 := by
  have h : commB = [g0] ++ [G1] ++ [G0] ++ [g1] := rfl
  rw [h, freeGroup_lift_append, freeGroup_lift_append, freeGroup_lift_append,
    freeGroup_lift_g0, freeGroup_lift_G1, freeGroup_lift_G0, freeGroup_lift_g1]
  calc
    f 0 * (f 1)⁻¹ * (f 0)⁻¹ * f 1 = (f 0 * (f 0)⁻¹) * ((f 1)⁻¹ * f 1) := by ac_rfl
    _ = 1 := by rw [mul_inv_cancel, inv_mul_cancel, mul_one]

private lemma freeGroup_lift_substComm_eq_one {A : Type*} [CommGroup A] (f : Fin 2 → A)
    (w : Word 2) :
    FreeGroup.lift f (FreeGroup.mk (substComm w)) = 1 := by
  induction w with
  | nil => simp [substComm, freeGroup_mk_nil]
  | cons a rest ih =>
    have heq : substComm (a :: rest) = (if a.1 = 0 then commA else commB) ++ substComm rest := by
      simp [substComm]
    rw [heq, freeGroup_lift_append, ih, mul_one]
    split_ifs
    · exact freeGroup_lift_commA_eq_one f
    · exact freeGroup_lift_commB_eq_one f

/-- Exact abelianization `Abelianization (CommT4Group m) ≃* Multiplicative (ℤ × ℤ)`
for all `m`. -/
def commT4AbEquiv (m : ℕ) :
    Abelianization (CommT4Group m) ≃* Multiplicative (ℤ × ℤ) := by
  let a : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))
  let b : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))
  let φ : CommT4Group m →* Multiplicative (ℤ × ℤ) :=
    PresentedGroup.toGroup (f := fun i : Fin 2 ↦ if i = 0 then a else b) fun r hr ↦ by
      rcases hr with ⟨w, hw, rfl⟩
      simp only [commT4Rels, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · rw [substComm_posT4Rel1]; exact freeGroup_lift_substComm_eq_one _ _
      · rw [substComm_posT4Rel2]; exact freeGroup_lift_substComm_eq_one _ _
  let toF : Abelianization (CommT4Group m) →* Multiplicative (ℤ × ℤ) :=
    Abelianization.lift φ
  let x0 := Abelianization.of (PresentedGroup.of (rels := relSet (commT4Rels m)) (0 : Fin 2))
  let x1 := Abelianization.of (PresentedGroup.of (rels := relSet (commT4Rels m)) (1 : Fin 2))
  let invF : Multiplicative (ℤ × ℤ) →* Abelianization (CommT4Group m) :=
    { toFun := fun p ↦ x0 ^ (Multiplicative.toAdd p).1 * x1 ^ (Multiplicative.toAdd p).2
      map_one' := by simp
      map_mul' := fun p q ↦ by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
        ac_rfl }
  refine
    { toFun := toF
      invFun := invF
      left_inv := ?_
      right_inv := ?_
      map_mul' := toF.map_mul }
  · intro x
    change (invF.comp toF) x = (MonoidHom.id _) x
    have hcomp : invF.comp toF = MonoidHom.id _ := by
      apply Abelianization.hom_ext
      apply QuotientGroup.monoidHom_ext
      apply FreeGroup.ext_hom
      intro i
      fin_cases i
      · change invF (toF x0) = x0
        have : toF x0 = a := by simp [toF, x0, φ]
        rw [this]; simp [invF, a]
      · change invF (toF x1) = x1
        have : toF x1 = b := by simp [toF, x1, φ]
        rw [this]; simp [invF, b]
    exact DFunLike.congr_fun hcomp x
  · intro p
    rcases p with ⟨p1, p2⟩
    change toF (x0 ^ p1 * x1 ^ p2) = Multiplicative.ofAdd (p1, p2)
    have h0 : toF x0 = a := by simp [toF, x0, φ]
    have h1 : toF x1 = b := by simp [toF, x1, φ]
    rw [map_mul, map_zpow, map_zpow, h0, h1]
    apply Multiplicative.toAdd.injective
    apply Prod.ext <;> simp [a, b]

/-! ### Part 4: Non-`UniqueProds` for `CommT4Group m` (`m ≥ 1`) via `DihedralGroup` -/

private lemma evalWord_commT4Rel1_eq_cycleWord (m : ℕ) :
    let A := evalWord (commT4Rels m) commA
    let B := evalWord (commT4Rels m) commB
    evalWord (commT4Rels m) (commT4Rel1 m) =
      (cycleWord (A * B) B⁻¹ ((List.range m).map (· + 2))).prod := by
  intro A B
  have hgen : ∀ k : ℕ,
      evalWord (commT4Rels m)
          ((List.range k).flatMap fun i ↦ repeatWord (commA ++ commB) (i + 1) ++ commA) =
        (cycleWord (A * B) B⁻¹ ((List.range k).map (· + 2))).prod := by
    intro k
    induction k with
    | zero => simp [cycleWord, monoidPattern, evalWord_nil]
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalWord_append, ih,
        List.map_append, List.map_singleton]
      simp only [cycleWord, monoidPattern, List.flatMap_append, List.flatMap_singleton,
        List.map_append, List.prod_append]
      congr 1
      have hpair : evalWord (commT4Rels m) (commA ++ commB) = A * B := evalWord_append _ _ _
      rw [evalWord_append, evalWord_repeatWord, hpair]
      simp only [List.map_replicate, List.map_singleton, List.prod_replicate, List.prod_singleton,
        ↓reduceIte, Bool.false_eq_true]
      rw [pow_succ (A * B) (k + 1), mul_assoc ((A * B) ^ (k + 1)), mul_assoc A B B⁻¹,
        mul_inv_cancel, mul_one]
  exact hgen m

private lemma evalWord_commT4Rel2_inv_eq_cycleWord (m : ℕ) :
    let A := evalWord (commT4Rels m) commA
    let B := evalWord (commT4Rels m) commB
    (evalWord (commT4Rels m) (commT4Rel2 m))⁻¹ =
      (cycleWord (A * B)⁻¹ B⁻¹ (((List.range m).map (· + 1)).reverse)).prod := by
  intro A B
  have hgen : ∀ k : ℕ,
      (evalWord (commT4Rels m)
          ((List.range k).flatMap fun i ↦ commB ++ repeatWord (commA ++ commB) (i + 1)))⁻¹ =
        (cycleWord (A * B)⁻¹ B⁻¹ (((List.range k).map (· + 1)).reverse)).prod := by
    intro k
    induction k with
    | zero => simp [cycleWord, monoidPattern, evalWord_nil]
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalWord_append,
        mul_inv_rev, ih, List.map_append, List.map_singleton, List.reverse_append,
        List.reverse_singleton]
      simp only [cycleWord, monoidPattern, List.flatMap_append, List.flatMap_singleton,
        List.map_append, List.prod_append]
      congr 1
      have hpair : evalWord (commT4Rels m) (commA ++ commB) = A * B := evalWord_append _ _ _
      rw [evalWord_append, evalWord_repeatWord, hpair, mul_inv_rev, ← inv_pow]
      simp [List.map_replicate, List.prod_replicate, B]
  exact hgen m

private lemma commT4_u_s_ne_one (m : ℕ) (hm : 1 ≤ m) :
    let A := evalWord (commT4Rels m) commA
    let B := evalWord (commT4Rels m) commB
    A * B ≠ 1 ∧ B⁻¹ ≠ 1 := by
  intro A B
  let N := 2 * m * (m + 2)
  have hN6 : 6 ≤ N := by dsimp [N]; nlinarith
  have : NeZero N := ⟨by omega⟩
  let f0 : Fin 2 → DihedralGroup N :=
    fun i ↦ if i = 0 then DihedralGroup.sr 0 else DihedralGroup.sr 1
  have hsr0_inv : (DihedralGroup.sr (0 : ZMod N))⁻¹ = DihedralGroup.sr 0 := rfl
  have hsr1_inv : (DihedralGroup.sr (1 : ZMod N))⁻¹ = DihedralGroup.sr 1 := rfl
  have hA_img : FreeGroup.lift f0 (FreeGroup.mk commA) = DihedralGroup.r (2 : ZMod N) := by
    have h : commA = [g0] ++ [g1] ++ [G0] ++ [G1] := rfl
    rw [h, freeGroup_lift_append, freeGroup_lift_append, freeGroup_lift_append,
      freeGroup_lift_g0, freeGroup_lift_g1, freeGroup_lift_G0, freeGroup_lift_G1]
    change DihedralGroup.sr (0 : ZMod N) * DihedralGroup.sr 1 *
        (DihedralGroup.sr 0)⁻¹ * (DihedralGroup.sr 1)⁻¹ = DihedralGroup.r 2
    rw [hsr0_inv, hsr1_inv, DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_sr,
      DihedralGroup.sr_mul_sr]
    congr 1; ring
  have hB_img : FreeGroup.lift f0 (FreeGroup.mk commB) = DihedralGroup.r (2 : ZMod N) := by
    have h : commB = [g0] ++ [G1] ++ [G0] ++ [g1] := rfl
    rw [h, freeGroup_lift_append, freeGroup_lift_append, freeGroup_lift_append,
      freeGroup_lift_g0, freeGroup_lift_G1, freeGroup_lift_G0, freeGroup_lift_g1]
    change DihedralGroup.sr (0 : ZMod N) * (DihedralGroup.sr 1)⁻¹ *
        (DihedralGroup.sr 0)⁻¹ * DihedralGroup.sr 1 = DihedralGroup.r 2
    rw [hsr0_inv, hsr1_inv, DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_sr,
      DihedralGroup.sr_mul_sr]
    congr 1; ring
  have hsub_img : ∀ w : Word 2,
      FreeGroup.lift f0 (FreeGroup.mk (substComm w)) =
        (DihedralGroup.r (2 : ZMod N)) ^ w.length := by
    intro w
    induction w with
    | nil => simp [substComm, freeGroup_mk_nil]
    | cons a rest ih =>
      have heq : substComm (a :: rest) =
          (if a.1 = 0 then commA else commB) ++ substComm rest := by simp [substComm]
      rw [heq, freeGroup_lift_append, ih, List.length_cons, pow_succ']
      split_ifs
      · rw [hA_img]
      · rw [hB_img]
  have hr_pow : ∀ k : ℕ, (DihedralGroup.r (2 : ZMod N)) ^ k =
      DihedralGroup.r ((2 * k : ℕ) : ZMod N) := by
    intro k
    induction k with
    | zero => simp [pow_zero]
    | succ k ih =>
      rw [pow_succ, ih, DihedralGroup.r_mul_r]
      congr 1; push_cast; ring
  let ψ : CommT4Group m →* DihedralGroup N :=
    PresentedGroup.toGroup (f := f0) fun r hr ↦ by
      rcases hr with ⟨w, hw, rfl⟩
      simp only [commT4Rels, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · rw [substComm_posT4Rel1, hsub_img, posT4Rel1_length, hr_pow]
        have hN_eq : 2 * (m * (m + 2)) = N := by dsimp [N]; ring
        rw [hN_eq, ZMod.natCast_self]; rfl
      · rw [substComm_posT4Rel2, hsub_img, posT4Rel2_length, hr_pow]
        have hN_eq : 2 * (m * (m + 2)) = N := by dsimp [N]; ring
        rw [hN_eq, ZMod.natCast_self]; rfl
  have hψ_eval : ∀ w : Word 2,
      ψ (evalWord (commT4Rels m) w) = FreeGroup.lift f0 (FreeGroup.mk w) :=
    fun _ ↦ rfl
  have hψA : ψ A = DihedralGroup.r (2 : ZMod N) := by rw [hψ_eval]; exact hA_img
  have hψB : ψ B = DihedralGroup.r (2 : ZMod N) := by rw [hψ_eval]; exact hB_img
  constructor
  · intro h1
    have h2 := congrArg ψ h1
    rw [map_mul, hψA, hψB, map_one, DihedralGroup.r_mul_r] at h2
    have h4 : ((4 : ℕ) : ZMod N) = 0 := by
      have h3 := DihedralGroup.r.inj h2
      simpa [show (2 : ZMod N) + 2 = ((4 : ℕ) : ZMod N) by norm_num] using h3
    have hval : ((4 : ℕ) : ZMod N).val = 0 := by rw [h4, ZMod.val_zero]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  · intro h1
    have hB1 : B = 1 := inv_eq_one.mp h1
    have h2 := congrArg ψ hB1
    rw [hψB, map_one] at h2
    have h2z : ((2 : ℕ) : ZMod N) = 0 := by
      have h3 := DihedralGroup.r.inj h2
      simpa using h3
    have hval : ((2 : ℕ) : ZMod N).val = 0 := by rw [h2z, ZMod.val_zero]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hval
    omega

lemma commT4Group_not_up (m : ℕ) (hm : 1 ≤ m) :
    ¬ UniqueProds (CommT4Group m) ∧
    ¬ Collision.Diffuse (CommT4Group m) ∧
    ¬ Collision.IsLeftOrderable (CommT4Group m) := by
  let A := evalWord (commT4Rels m) commA
  let B := evalWord (commT4Rels m) commB
  have ⟨hu, hs⟩ := commT4_u_s_ne_one m hm
  have hpos : (cycleWord (A * B) B⁻¹ ((List.range m).map (· + 2))).prod = 1 := by
    rw [← evalWord_commT4Rel1_eq_cycleWord m]
    exact evalWord_rel_mem (by simp [commT4Rels])
  have hneg : (cycleWord (A * B)⁻¹ B⁻¹ (((List.range m).map (· + 1)).reverse)).prod = 1 := by
    rw [← evalWord_commT4Rel2_inv_eq_cycleWord m,
      evalWord_rel_mem (by simp [commT4Rels]), inv_one]
  refine twoMonoid_not_uniqueProds (A * B) B⁻¹ hu hs
    ((List.range m).map (· + 2)) (((List.range m).map (· + 1)).reverse) ?_ ?_ ?_ ?_ hpos hneg
  · simp [Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)]
  · simp [Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)]
  · intro p hp
    simp only [List.mem_map, List.mem_range] at hp
    rcases hp with ⟨i, _, rfl⟩
    omega
  · intro q hq
    simp only [List.mem_reverse, List.mem_map, List.mem_range] at hq
    rcases hq with ⟨i, _, rfl⟩
    omega

/-! ### Part 5: Piece bound (`≤ 16m - 15`) and `NoProperPower` for `commT4Rels m` (`m ≥ 3`) -/

/-- Neither `posT4Rel1 m` nor `posT4Rel2 m` (`m ≥ 1`) has three cyclically consecutive equal
letters. -/
private lemma posT4Rels_no_three_equal (m : ℕ) (hm : 1 ≤ m) {w : Word 2}
    (hw : w ∈ posT4Rels m) (q : ℕ) (hq : q < w.length) :
    ¬ (w[q]'hq = w[(q + 1) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hq)) ∧
       w[(q + 1) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hq)) =
         w[(q + 2) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hq))) := by
  have h1 : ∀ (q : ℕ) (hq : q < (posT4Rel1 m).length),
      ¬ ((posT4Rel1 m)[q]'hq =
          (posT4Rel1 m)[(q + 1) % (posT4Rel1 m).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hq)) ∧
        (posT4Rel1 m)[(q + 1) % (posT4Rel1 m).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hq)) =
          (posT4Rel1 m)[(q + 2) % (posT4Rel1 m).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hq))) := by
    intro q hq ⟨heq1, heq2⟩
    have hL : (posT4Rel1 m).length = m * (m + 2) := posT4Rel1_length m
    obtain ⟨a, j, ha, hj, rfl⟩ := decompose_block_index m q (by rwa [hL] at hq)
    have hcur := posT4Rel1_getElem_block m a j ha hj
    by_cases hcur0 : (posT4Rel1 m)[a * (a + 2) + j]'hq = g0
    · have hnext0 : (posT4Rel1 m)[(a * (a + 2) + j + 1) % (posT4Rel1 m).length]'(
          Nat.mod_lt _ (Nat.zero_lt_of_lt hq)) = g0 := heq1.symm.trans hcur0
      have hj_last : j = 2 * a + 2 :=
        (posT4Rel1_adj_eq_g0_iff m hm a j ha hj).mp ⟨hcur0, hnext0⟩
      subst hj_last
      have hseam := posT4Rel1_seam_at_offset m hm a (2 * a + 2) ha (by omega)
      have hno := hseam.2.2.1 1 (by omega) (by omega)
      apply hno
      have hd0 : 2 * a + 2 - (2 * a + 2) = 0 := by omega
      have hnext2 : (posT4Rel1 m)[(a * (a + 2) + (2 * a + 2) + 2) % (posT4Rel1 m).length]'(
          Nat.mod_lt _ (Nat.zero_lt_of_lt hq)) = g0 := heq2.symm.trans hnext0
      simpa [hd0] using And.intro hnext0 hnext2
    · have hcur1 : (posT4Rel1 m)[a * (a + 2) + j]'hq = g1 := by
        rw [hcur] at hcur0 ⊢; split_ifs at hcur0 ⊢ <;> simp_all
      exact posT4Rel1_no_adj_g1 m hm (a * (a + 2) + j) hq ⟨hcur1, heq1.symm.trans hcur1⟩
  simp only [posT4Rels, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact h1 q hq
  · intro ⟨heq1, heq2⟩
    have hq1 : q < (posT4Rel1 m).length := by
      rw [posT4Rel2_eq_map_swapAB, List.length_map] at hq; exact hq
    have hlen : (posT4Rel2 m).length = (posT4Rel1 m).length := by
      rw [posT4Rel2_eq_map_swapAB, List.length_map]
    simp only [posT4Rel2_eq_map_swapAB, List.getElem_map] at heq1 heq2
    exact h1 q hq1 ⟨swapAB_injective (by simpa [hlen] using heq1),
      swapAB_injective (by simpa [hlen] using heq2)⟩

/-- In `wordInv (substComm w)`, every occurrence of `g0` is flanked by unequal letters. -/
private lemma wordInv_substComm_g0_flank_ne (w : Word 2) (hw : 0 < w.length) (j : ℕ)
    (hj : j < (wordInv (substComm w)).length)
    (hg0 : (wordInv (substComm w))[j]'hj = g0) :
    (wordInv (substComm w))[(j + (wordInv (substComm w)).length - 1) %
        (wordInv (substComm w)).length]'(Nat.mod_lt _ (by omega)) ≠
    (wordInv (substComm w))[(j + 1) % (wordInv (substComm w)).length]'(
        Nat.mod_lt _ (by omega)) := by
  let L := (substComm w).length
  have hL : L = 4 * w.length := substComm_length w
  have hLinv : (wordInv (substComm w)).length = L := wordInv_length _
  have hLpos : 0 < L := by omega
  have hget : ∀ (t : ℕ) (ht : t < (wordInv (substComm w)).length),
      (wordInv (substComm w))[t]'ht = invLetter ((substComm w)[L - 1 - t]'(by omega)) := by
    intro t ht
    simp [wordInv, invLetter, List.getElem_reverse, List.getElem_map, L]
  rw [hget] at hg0
  have hG0 : (substComm w)[L - 1 - j]'(by omega) = G0 := by
    have := congrArg invLetter hg0
    simpa [invLetter, g0, G0] using this
  have hmod2 : (L - 1 - j) % 4 = 2 := by
    rw [substComm_getElem] at hG0
    have h4 : (L - 1 - j) % 4 = 0 ∨ (L - 1 - j) % 4 = 1 ∨
        (L - 1 - j) % 4 = 2 ∨ (L - 1 - j) % 4 = 3 := by omega
    rcases h4 with h | h | h | h
    · simp only [h] at hG0; split_ifs at hG0 <;> simp [commA, commB, g0, g1, G0, G1] at hG0
    · simp only [h] at hG0; split_ifs at hG0 <;> simp [commA, commB, g0, g1, G0, G1] at hG0
    · exact h
    · simp only [h] at hG0; split_ifs at hG0 <;> simp [commA, commB, g0, g1, G0, G1] at hG0
  have hj_pos : 1 ≤ j := by omega
  have hj_lt : j + 1 < L := by omega
  have hprev_mod : (j + (wordInv (substComm w)).length - 1) % (wordInv (substComm w)).length =
      j - 1 := by
    rw [hLinv]
    have h1 : j + L - 1 = (j - 1) + L := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hnext_mod : (j + 1) % (wordInv (substComm w)).length = j + 1 := by
    rw [hLinv, Nat.mod_eq_of_lt hj_lt]
  rw [hget, hget]
  simp only [hprev_mod, hnext_mod]
  intro heq
  have heq' : (substComm w)[L - 1 - (j - 1)]'(by omega) =
      (substComm w)[L - 1 - (j + 1)]'(by omega) := by
    have := congrArg invLetter heq
    simpa [invLetter] using this
  rw [substComm_getElem, substComm_getElem] at heq'
  have hdiv_eq : (L - 1 - (j - 1)) / 4 = (L - 1 - (j + 1)) / 4 := by omega
  have hm1 : (L - 1 - (j - 1)) % 4 = 3 := by omega
  have hm2 : (L - 1 - (j + 1)) % 4 = 1 := by omega
  simp only [hdiv_eq, hm1, hm2] at heq'
  split_ifs at heq' <;> simp [commA, commB, g1, G1] at heq'

/-- Positive-vs-negative pieces of `commT4Rels m` (`m ≥ 3`) have length at most
`10 ≤ 16 * m - 15`. -/
private lemma commT4_piece_pos_neg (m : ℕ) (hm : 3 ≤ m) {w₁ w₂ p : Word 2}
    (hw₁ : w₁ ∈ posT4Rels m) (hw₂ : w₂ ∈ posT4Rels m) {k₁ k₂ : ℕ}
    (hp₁ : p <+: rotateWord (substComm w₁) k₁)
    (hp₂ : p <+: rotateWord (wordInv (substComm w₂)) k₂) :
    p.length ≤ 16 * m - 15 := by
  by_contra hgt
  have hplen : 11 ≤ p.length := by omega
  have hw₁_len : w₁.length = m * (m + 2) := by
    simp only [posT4Rels, List.mem_cons, List.not_mem_nil, or_false] at hw₁
    rcases hw₁ with rfl | rfl
    · exact posT4Rel1_length m
    · exact posT4Rel2_length m
  have hw₂_len : w₂.length = m * (m + 2) := by
    simp only [posT4Rels, List.mem_cons, List.not_mem_nil, or_false] at hw₂
    rcases hw₂ with rfl | rfl
    · exact posT4Rel1_length m
    · exact posT4Rel2_length m
  let M := w₁.length
  let L := (substComm w₁).length
  have hL : L = 4 * M := substComm_length w₁
  have hMpos : 0 < M := by dsimp [M]; rw [hw₁_len]; nlinarith
  have hLpos : 0 < L := by omega
  have hL2 : (wordInv (substComm w₂)).length = L := by
    rw [wordInv_length, substComm_length, hw₂_len, hL]; dsimp [M]; rw [hw₁_len]
  -- Pick two consecutive `0 mod 4` offsets `i₁, i₂ = i₁ + 4` strictly inside `p`.
  let r₁ := (4 - k₁ % 4) % 4
  let i₁ := if r₁ = 0 then 4 else r₁
  let i₂ := i₁ + 4
  have hi₁_lo : 1 ≤ i₁ := by dsimp [i₁, r₁]; split_ifs <;> omega
  have hi₁_hi : i₁ ≤ 4 := by dsimp [i₁, r₁]; split_ifs <;> omega
  have hi₂_hi : i₂ + 1 < p.length := by dsimp [i₂]; omega
  have hi₁_mod : (k₁ + i₁) % 4 = 0 := by dsimp [i₁, r₁]; split_ifs <;> omega
  have hi₂_mod : (k₁ + i₂) % 4 = 0 := by dsimp [i₂]; omega
  -- Helper: any `1 ≤ i` with `i + 1 < p.length` and `(k₁ + i) % 4 = 0` forces `p[i] = g0`,
  -- hence `p[i-1] ≠ p[i+1]` from `hp₂`, hence equal adjacent letters in `w₁`.
  have hflank_eq : ∀ i : ℕ, 1 ≤ i → i + 1 < p.length → (k₁ + i) % 4 = 0 →
      let q := ((k₁ + i) % L) / 4
      w₁[(q + M - 1) % M]'(Nat.mod_lt _ hMpos) = w₁[q]'(by
        have := Nat.mod_lt (k₁ + i) hLpos; omega) := by
    intro i hi1 hi2 himod q
    have hpi : p[i]'(by omega) = g0 := by
      rw [List.IsPrefix.getElem hp₁ (by omega), rotateWord_getElem, substComm_getElem]
      have hm4 : (k₁ + i) % (substComm w₁).length % 4 = 0 := by
        rw [Nat.mod_mod_of_dvd _ ⟨M, hL⟩]; exact himod
      simp only [hm4]
      split_ifs <;> rfl
    have hp_ne : p[i - 1]'(by omega) ≠ p[i + 1]'hi2 := by
      have h2i : p[i]'(by omega) = (wordInv (substComm w₂))[(k₂ + i) % L]'(by
          rw [hL2]; exact Nat.mod_lt _ hLpos) := by
        rw [List.IsPrefix.getElem hp₂ (by omega), rotateWord_getElem]
        simp [hL2]
      have h2prev : p[i - 1]'(by omega) =
          (wordInv (substComm w₂))[((k₂ + i) % L + (wordInv (substComm w₂)).length - 1) %
            (wordInv (substComm w₂)).length]'(Nat.mod_lt _ (by omega)) := by
        rw [List.IsPrefix.getElem hp₂ (by omega), rotateWord_getElem]
        congr 1
        rw [hL2]
        have h3 : ((k₂ + i) % L + L - 1) % L = (k₂ + (i - 1)) % L := by
          have hsub : (k₂ + i) % L + L - 1 = (k₂ + i) % L + (L - 1) := by omega
          rw [hsub, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show k₂ + i + (L - 1) = k₂ + (i - 1) + L by omega, Nat.add_mod_right]
        exact h3.symm
      have h2next : p[i + 1]'hi2 =
          (wordInv (substComm w₂))[((k₂ + i) % L + 1) %
            (wordInv (substComm w₂)).length]'(Nat.mod_lt _ (by omega)) := by
        rw [List.IsPrefix.getElem hp₂ hi2, rotateWord_getElem]
        congr 1
        rw [hL2, Nat.add_mod ((k₂ + i) % L), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rw [h2prev, h2next]
      exact wordInv_substComm_g0_flank_ne w₂ (by rw [hw₂_len]; nlinarith) ((k₂ + i) % L)
        (by rw [hL2]; exact Nat.mod_lt _ hLpos) (h2i.symm.trans hpi)
    have h1prev : p[i - 1]'(by omega) =
        if (w₁[(q + M - 1) % M]'(Nat.mod_lt _ hMpos)).1 = 0 then G1 else g1 := by
      rw [List.IsPrefix.getElem hp₁ (by omega), rotateWord_getElem, substComm_getElem]
      have hm4 : (k₁ + (i - 1)) % (substComm w₁).length % 4 = 3 := by
        rw [Nat.mod_mod_of_dvd _ ⟨M, hL⟩]; omega
      have hdiv : (k₁ + (i - 1)) % (substComm w₁).length / 4 = (q + M - 1) % M := by
        have h1 : (k₁ + i) % L = 4 * q := by
          have : (k₁ + i) % L % 4 = 0 := by rw [Nat.mod_mod_of_dvd _ ⟨M, hL⟩]; exact himod
          dsimp [q]; omega
        have hstep_mod : ((k₁ + (i - 1)) % L + 1) % L = (k₁ + i) % L := by
          have hadd : k₁ + (i - 1) + 1 = k₁ + i := by omega
          calc ((k₁ + (i - 1)) % L + 1) % L
            _ = ((k₁ + (i - 1)) % L % L + 1 % L) % L := by rw [Nat.add_mod, Nat.mod_mod]
            _ = (k₁ + (i - 1) + 1) % L := by rw [Nat.mod_mod, ← Nat.add_mod]
            _ = (k₁ + i) % L := by rw [hadd]
        have hlt_prev : (k₁ + (i - 1)) % L < L := Nat.mod_lt _ hLpos
        have hq_lt : q < M := by have := Nat.mod_lt (k₁ + i) hLpos; dsimp [q]; omega
        by_cases hq0 : q = 0
        · have hmod_eq : (k₁ + (i - 1)) % L = L - 1 := by
            have h0 : ((k₁ + (i - 1)) % L + 1) % L = 0 := by rw [hstep_mod, h1, hq0]
            by_cases hlt1 : (k₁ + (i - 1)) % L + 1 < L
            · rw [Nat.mod_eq_of_lt hlt1] at h0; omega
            · omega
          change (k₁ + (i - 1)) % L / 4 = (q + M - 1) % M
          rw [hmod_eq, hq0, zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M)]
          omega
        · have hmod_eq : (k₁ + (i - 1)) % L = 4 * q - 1 := by
            have hnz : ((k₁ + (i - 1)) % L + 1) % L = 4 * q := by rw [hstep_mod, h1]
            by_cases hlt1 : (k₁ + (i - 1)) % L + 1 < L
            · rw [Nat.mod_eq_of_lt hlt1] at hnz; omega
            · have : (k₁ + (i - 1)) % L + 1 = L := by omega
              rw [this, Nat.mod_self] at hnz; omega
          change (k₁ + (i - 1)) % L / 4 = (q + M - 1) % M
          rw [hmod_eq, show (q + M - 1) % M = q - 1 by
            rw [show q + M - 1 = (q - 1) + M by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]]
          omega
      simp only [hm4, hdiv]
      split_ifs <;> rfl
    have h1next : p[i + 1]'hi2 =
        if (w₁[q]'(by have := Nat.mod_lt (k₁ + i) hLpos; omega)).1 = 0 then g1 else G1 := by
      rw [List.IsPrefix.getElem hp₁ hi2, rotateWord_getElem, substComm_getElem]
      have hm4 : (k₁ + (i + 1)) % (substComm w₁).length % 4 = 1 := by
        rw [Nat.mod_mod_of_dvd _ ⟨M, hL⟩]; omega
      have hdiv : (k₁ + (i + 1)) % (substComm w₁).length / 4 = q := by
        have h1 : (k₁ + i) % L = 4 * q := by
          have : (k₁ + i) % L % 4 = 0 := by rw [Nat.mod_mod_of_dvd _ ⟨M, hL⟩]; exact himod
          dsimp [q]; omega
        have hlt : 4 * q + 1 < L := by have := Nat.mod_lt (k₁ + i) hLpos; omega
        have hmod_eq : (k₁ + (i + 1)) % L = 4 * q + 1 := by
          rw [show k₁ + (i + 1) = (k₁ + i) + 1 by omega, Nat.add_mod, h1,
            Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt hlt]
        change (k₁ + (i + 1)) % L / 4 = q
        rw [hmod_eq]; omega
      simp only [hm4, hdiv]
      split_ifs <;> rfl
    rw [h1prev, h1next] at hp_ne
    have hpos1 : (w₁[(q + M - 1) % M]'(Nat.mod_lt _ hMpos)).2 = true :=
      posT4Rels_positive m w₁ hw₁ _ (List.getElem_mem _)
    have hpos2 : (w₁[q]'(by have := Nat.mod_lt (k₁ + i) hLpos; omega)).2 = true :=
      posT4Rels_positive m w₁ hw₁ _ (List.getElem_mem _)
    have hgen_eq : (w₁[(q + M - 1) % M]'(Nat.mod_lt _ hMpos)).1 =
        (w₁[q]'(by have := Nat.mod_lt (k₁ + i) hLpos; omega)).1 := by
      rcases h_a : (w₁[(q + M - 1) % M]'(Nat.mod_lt _ hMpos)).1 with ⟨a, ha⟩
      rcases h_b : (w₁[q]'(by have := Nat.mod_lt (k₁ + i) hLpos; omega)).1 with ⟨b, hb⟩
      have hfa : a = 0 ∨ a = 1 := by omega
      have hfb : b = 0 ∨ b = 1 := by omega
      rcases hfa with rfl | rfl <;> rcases hfb with rfl | rfl <;>
        simp [h_a, h_b] at hp_ne ⊢
    exact Prod.ext hgen_eq (hpos1.trans hpos2.symm)
  let q₁ := ((k₁ + i₁) % L) / 4
  let q₂ := ((k₁ + i₂) % L) / 4
  have hq₁_lt : q₁ < M := by have := Nat.mod_lt (k₁ + i₁) hLpos; dsimp [q₁]; omega
  have hq₂_eq : q₂ = (q₁ + 1) % M := by
    have h1 : (k₁ + i₁) % L = 4 * q₁ := by
      have : (k₁ + i₁) % L % 4 = 0 := by rw [Nat.mod_mod_of_dvd _ ⟨M, hL⟩]; exact hi₁_mod
      dsimp [q₁]; omega
    have hM2 : 1 < M := by dsimp [M]; rw [hw₁_len]; nlinarith
    have h2 : (k₁ + i₂) % L = (4 * q₁ + 4) % L := by
      rw [show k₁ + i₂ = (k₁ + i₁) + 4 by dsimp [i₂]; omega, Nat.add_mod, h1,
        Nat.mod_eq_of_lt (by omega : 4 < L)]
    dsimp [q₂]
    rw [h2, hL, show 4 * q₁ + 4 = 4 * (q₁ + 1) by ring]
    by_cases hlt : q₁ + 1 < M
    · rw [Nat.mod_eq_of_lt (by omega : 4 * (q₁ + 1) < 4 * M), Nat.mod_eq_of_lt hlt]
      omega
    · have heq : q₁ + 1 = M := by omega
      rw [heq, Nat.mod_self, Nat.mod_self]
  have heq_a : w₁[(q₁ + M - 1) % M]'(Nat.mod_lt _ hMpos) = w₁[q₁]'hq₁_lt :=
    hflank_eq i₁ hi₁_lo (by omega) hi₁_mod
  have hq₂_lt : q₂ < M := by rw [hq₂_eq]; exact Nat.mod_lt _ hMpos
  have heq_b : w₁[(q₂ + M - 1) % M]'(Nat.mod_lt _ hMpos) = w₁[q₂]'hq₂_lt :=
    hflank_eq i₂ (by dsimp [i₂]; omega) hi₂_hi hi₂_mod
  let q₀ := (q₁ + M - 1) % M
  have hq₀_1 : (q₀ + 1) % M = q₁ := by
    by_cases hq10 : q₁ = 0
    · dsimp [q₀]
      rw [hq10, zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M),
        Nat.sub_add_cancel hMpos, Nat.mod_self]
    · dsimp [q₀]
      have h1 : (q₁ + M - 1) % M = q₁ - 1 := by
        rw [show q₁ + M - 1 = (q₁ - 1) + M by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hq₁_lt]
  have hq₀_2 : (q₀ + 2) % M = q₂ := by
    have h1 : (q₀ + 2) % M = (q₁ + 1) % M := by
      calc (q₀ + 2) % M
        _ = ((q₀ + 1) + 1) % M := by congr 1
        _ = ((q₀ + 1) % M + 1 % M) % M := Nat.add_mod _ _ _
        _ = (q₁ % M + 1 % M) % M := by rw [hq₀_1, Nat.mod_eq_of_lt hq₁_lt]
        _ = (q₁ + 1) % M := (Nat.add_mod _ _ _).symm
    exact h1.trans hq₂_eq.symm
  have hq₂_prev : (q₂ + M - 1) % M = q₁ := by
    rw [hq₂_eq]
    by_cases hlt : q₁ + 1 < M
    · rw [Nat.mod_eq_of_lt hlt, show q₁ + 1 + M - 1 = q₁ + M by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hq₁_lt]
    · have heq : q₁ + 1 = M := by omega
      rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  apply posT4Rels_no_three_equal m (by omega) hw₁ q₀ (Nat.mod_lt _ hMpos)
  refine ⟨?_, ?_⟩
  · simpa only [q₀, hq₀_1, M] using heq_a
  · simpa only [hq₀_1, hq₀_2, hq₂_prev, M] using heq_b

/-- The first two letters of `rotateWord (substComm w) k` uniquely determine `k % 4`. -/
private lemma comm_rot_mod4_eq {w₁ w₂ p : Word 2} {k₁ k₂ : ℕ}
    (hp2 : 2 ≤ p.length)
    (hp₁ : p <+: rotateWord (substComm w₁) k₁)
    (hp₂ : p <+: rotateWord (substComm w₂) k₂) :
    k₁ % 4 = k₂ % 4 := by
  have hw₁_pos : 0 < (substComm w₁).length := by
    have := hp₁.length_le; rw [rotateWord_length] at this; omega
  have hw₂_pos : 0 < (substComm w₂).length := by
    have := hp₂.length_le; rw [rotateWord_length] at this; omega
  have hp0 : (substComm w₁)[k₁ % (substComm w₁).length]'(Nat.mod_lt _ hw₁_pos) =
      (substComm w₂)[k₂ % (substComm w₂).length]'(Nat.mod_lt _ hw₂_pos) := by
    have h1 := List.IsPrefix.getElem hp₁ (by omega : 0 < p.length)
    have h2 := List.IsPrefix.getElem hp₂ (by omega : 0 < p.length)
    rw [rotateWord_getElem] at h1 h2
    simpa using h1.symm.trans h2
  have hp1 : (substComm w₁)[(k₁ + 1) % (substComm w₁).length]'(Nat.mod_lt _ hw₁_pos) =
      (substComm w₂)[(k₂ + 1) % (substComm w₂).length]'(Nat.mod_lt _ hw₂_pos) := by
    have h1 := List.IsPrefix.getElem hp₁ (by omega : 1 < p.length)
    have h2 := List.IsPrefix.getElem hp₂ (by omega : 1 < p.length)
    rw [rotateWord_getElem] at h1 h2
    simpa using h1.symm.trans h2
  have hpar_eq : k₁ % 2 = k₂ % 2 := by
    have h1 := congrArg Prod.fst hp0
    rw [substComm_getElem_gen, substComm_getElem_gen] at h1
    have hd1 : 2 ∣ (substComm w₁).length :=
      ⟨2 * w₁.length, by rw [substComm_length]; ring⟩
    have hd2 : 2 ∣ (substComm w₂).length :=
      ⟨2 * w₂.length, by rw [substComm_length]; ring⟩
    rw [Nat.mod_mod_of_dvd _ hd1, Nat.mod_mod_of_dvd _ hd2] at h1
    by_cases h1e : k₁ % 2 = 0 <;> by_cases h2e : k₂ % 2 = 0
    · omega
    · simp [h1e, h2e] at h1
    · simp [h1e, h2e] at h1
    · omega
  have hmod0_g0 : ∀ (w : Word 2) (j : ℕ) (hj : j < (substComm w).length),
      j % 4 = 0 → (substComm w)[j]'hj = g0 := by
    intro w j hj h0; rw [substComm_getElem]; simp only [h0]; split_ifs <;> rfl
  have hmod2_G0 : ∀ (w : Word 2) (j : ℕ) (hj : j < (substComm w).length),
      j % 4 = 2 → (substComm w)[j]'hj = G0 := by
    intro w j hj h2; rw [substComm_getElem]; simp only [h2]; split_ifs <;> rfl
  have hm10 : k₁ % (substComm w₁).length % 4 = k₁ % 4 :=
    Nat.mod_mod_of_dvd k₁ ⟨w₁.length, substComm_length w₁⟩
  have hm20 : k₂ % (substComm w₂).length % 4 = k₂ % 4 :=
    Nat.mod_mod_of_dvd k₂ ⟨w₂.length, substComm_length w₂⟩
  have hm11 : (k₁ + 1) % (substComm w₁).length % 4 = (k₁ + 1) % 4 :=
    Nat.mod_mod_of_dvd (k₁ + 1) ⟨w₁.length, substComm_length w₁⟩
  have hm21 : (k₂ + 1) % (substComm w₂).length % 4 = (k₂ + 1) % 4 :=
    Nat.mod_mod_of_dvd (k₂ + 1) ⟨w₂.length, substComm_length w₂⟩
  have hne_gG : g0 ≠ G0 := by decide
  by_cases heven : k₁ % 2 = 0
  · have h1 : k₁ % 4 = 0 ∨ k₁ % 4 = 2 := by omega
    have h2 : k₂ % 4 = 0 ∨ k₂ % 4 = 2 := by omega
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · omega
    · rw [hmod0_g0 _ _ _ (by omega), hmod2_G0 _ _ _ (by omega)] at hp0
      exact (hne_gG hp0).elim
    · rw [hmod2_G0 _ _ _ (by omega), hmod0_g0 _ _ _ (by omega)] at hp0
      exact (hne_gG hp0.symm).elim
    · omega
  · have h1 : k₁ % 4 = 1 ∨ k₁ % 4 = 3 := by omega
    have h2 : k₂ % 4 = 1 ∨ k₂ % 4 = 3 := by omega
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · omega
    · rw [hmod2_G0 _ _ _ (by omega), hmod0_g0 _ _ _ (by omega)] at hp1
      exact (hne_gG hp1.symm).elim
    · rw [hmod0_g0 _ _ _ (by omega), hmod2_G0 _ _ _ (by omega)] at hp1
      exact (hne_gG hp1).elim
    · omega

/-- Positive-vs-positive pieces of `commT4Rels m` (`m ≥ 3`) have length at most `16 * m - 15`,
directly reduced to `posT4Rels_piece_bound`. -/
private lemma commT4_piece_pos_pos (m : ℕ) (hm : 3 ≤ m) {w₁ w₂ p : Word 2}
    (hw₁ : w₁ ∈ posT4Rels m) (hw₂ : w₂ ∈ posT4Rels m) {k₁ k₂ : ℕ}
    (hne : rotateWord (substComm w₁) k₁ ≠ rotateWord (substComm w₂) k₂)
    (hp₁ : p <+: rotateWord (substComm w₁) k₁)
    (hp₂ : p <+: rotateWord (substComm w₂) k₂) :
    p.length ≤ 16 * m - 15 := by
  by_contra hgt
  have hplen : 16 * m - 14 ≤ p.length := by omega
  have hrem_eq : k₁ % 4 = k₂ % 4 := comm_rot_mod4_eq (by omega) hp₁ hp₂
  let rem := k₁ % 4
  let q₁ := k₁ / 4
  let q₂ := k₂ / 4
  have hk₁ : k₁ = 4 * q₁ + rem := by dsimp [q₁, rem]; omega
  have hk₂ : k₂ = 4 * q₂ + rem := by dsimp [q₂, rem]; omega
  have hrot_ne : rotateWord w₁ q₁ ≠ rotateWord w₂ q₂ := by
    intro heq
    apply hne
    rw [hk₁, hk₂, ← rotateWord_rotateWord, ← rotateWord_rotateWord,
      substComm_rotateWord_mul4, substComm_rotateWord_mul4, heq]
  have hw₁_len : w₁.length = m * (m + 2) := by
    simp only [posT4Rels, List.mem_cons, List.not_mem_nil, or_false] at hw₁
    rcases hw₁ with rfl | rfl
    · exact posT4Rel1_length m
    · exact posT4Rel2_length m
  have hw₂_len : w₂.length = m * (m + 2) := by
    simp only [posT4Rels, List.mem_cons, List.not_mem_nil, or_false] at hw₂
    rcases hw₂ with rfl | rfl
    · exact posT4Rel1_length m
    · exact posT4Rel2_length m
  have hK_le : 4 * m - 3 ≤ m * (m + 2) := by
    have : 4 * m ≤ m * (m + 2) + 3 := by nlinarith
    omega
  -- Show `(rotateWord w₁ q₁)[t] = (rotateWord w₂ q₂)[t]` for every `t < 4 * m - 3`.
  have hblock_eq : ∀ (t : ℕ) (ht : t < 4 * m - 3),
      (rotateWord w₁ q₁)[t]'(by rw [rotateWord_length, hw₁_len]; omega) =
      (rotateWord w₂ q₂)[t]'(by rw [rotateWord_length, hw₂_len]; omega) := by
    intro t ht
    let i := if t = 0 then (if rem ≤ 1 then 1 - rem else 3 - rem) else 4 * t + 1 - rem
    have hi_lt : i < p.length := by
      dsimp [i, rem]
      split_ifs <;> omega
    have hdiv : (rem + i) / 4 = t := by
      dsimp [i, rem]; split_ifs <;> omega
    have hmod_odd : (rem + i) % 4 = 1 ∨ (rem + i) % 4 = 3 := by
      dsimp [i, rem]; split_ifs <;> omega
    have hp_eq : (rotateWord (substComm w₁) k₁)[i]'(lt_of_lt_of_le hi_lt hp₁.length_le) =
        (rotateWord (substComm w₂) k₂)[i]'(lt_of_lt_of_le hi_lt hp₂.length_le) := by
      rw [← List.IsPrefix.getElem hp₁ hi_lt, ← List.IsPrefix.getElem hp₂ hi_lt]
    have hstep1 : (rotateWord (substComm w₁) k₁)[i]'(lt_of_lt_of_le hi_lt hp₁.length_le) =
        (substComm (rotateWord w₁ q₁))[rem + i]'(by
          rw [substComm_length, rotateWord_length, hw₁_len]; omega) := by
      have hrew : rotateWord (substComm w₁) k₁ =
          rotateWord (substComm (rotateWord w₁ q₁)) rem := by
        rw [hk₁, ← rotateWord_rotateWord, substComm_rotateWord_mul4]
      simp only [hrew]
      rw [rotateWord_getElem]
      congr 1
      rw [Nat.mod_eq_of_lt (by rw [substComm_length, rotateWord_length, hw₁_len]; omega)]
    have hstep2 : (rotateWord (substComm w₂) k₂)[i]'(lt_of_lt_of_le hi_lt hp₂.length_le) =
        (substComm (rotateWord w₂ q₂))[rem + i]'(by
          rw [substComm_length, rotateWord_length, hw₂_len]; omega) := by
      have hrew : rotateWord (substComm w₂) k₂ =
          rotateWord (substComm (rotateWord w₂ q₂)) rem := by
        rw [hk₂, ← rotateWord_rotateWord, substComm_rotateWord_mul4]
      simp only [hrew]
      rw [rotateWord_getElem]
      congr 1
      rw [Nat.mod_eq_of_lt (by rw [substComm_length, rotateWord_length, hw₂_len]; omega)]
    rw [hstep1, hstep2, substComm_getElem, substComm_getElem] at hp_eq
    simp only [hdiv] at hp_eq
    have hgen_eq : ((rotateWord w₁ q₁)[t]'(by rw [rotateWord_length, hw₁_len]; omega)).1 =
        ((rotateWord w₂ q₂)[t]'(by rw [rotateWord_length, hw₂_len]; omega)).1 := by
      rcases hmod_odd with hm1 | hm3
      · simp only [hm1] at hp_eq
        rcases ha : ((rotateWord w₁ q₁)[t]'(by rw [rotateWord_length, hw₁_len]; omega)).1
          with ⟨a, ha'⟩
        rcases hb : ((rotateWord w₂ q₂)[t]'(by rw [rotateWord_length, hw₂_len]; omega)).1
          with ⟨b, hb'⟩
        have hfa : a = 0 ∨ a = 1 := by omega
        have hfb : b = 0 ∨ b = 1 := by omega
        rcases hfa with rfl | rfl <;> rcases hfb with rfl | rfl <;>
          simp [ha, hb, commA, commB, g1, G1] at hp_eq ⊢
      · simp only [hm3] at hp_eq
        rcases ha : ((rotateWord w₁ q₁)[t]'(by rw [rotateWord_length, hw₁_len]; omega)).1
          with ⟨a, ha'⟩
        rcases hb : ((rotateWord w₂ q₂)[t]'(by rw [rotateWord_length, hw₂_len]; omega)).1
          with ⟨b, hb'⟩
        have hfa : a = 0 ∨ a = 1 := by omega
        have hfb : b = 0 ∨ b = 1 := by omega
        rcases hfa with rfl | rfl <;> rcases hfb with rfl | rfl <;>
          simp [ha, hb, commA, commB, g1, G1] at hp_eq ⊢
    have hpos1 : ((rotateWord w₁ q₁)[t]'(
        by rw [rotateWord_length, hw₁_len]; omega)).2 = true :=
      posT4Rels_positive m w₁ hw₁ _ (mem_of_mem_rotateWord (List.getElem_mem _))
    have hpos2 : ((rotateWord w₂ q₂)[t]'(
        by rw [rotateWord_length, hw₂_len]; omega)).2 = true :=
      posT4Rels_positive m w₂ hw₂ _ (mem_of_mem_rotateWord (List.getElem_mem _))
    exact Prod.ext hgen_eq (hpos1.trans hpos2.symm)
  let p0 := (rotateWord w₁ q₁).take (4 * m - 3)
  have hp0_len : p0.length = 4 * m - 3 := by
    simp [p0, rotateWord_length, hw₁_len]; omega
  have hp0_pref1 : p0 <+: rotateWord w₁ q₁ := List.take_prefix _ _
  have hp0_pref2 : p0 <+: rotateWord w₂ q₂ := by
    have htake : p0 = (rotateWord w₂ q₂).take (4 * m - 3) := by
      apply List.ext_getElem
      · simp [p0, rotateWord_length, hw₁_len, hw₂_len]
      · intro t ht1 ht2
        simp only [p0, List.getElem_take]
        exact hblock_eq t (by rw [hp0_len] at ht1; exact ht1)
    rw [htake]
    exact List.take_prefix _ _
  have hp0_piece : IsPiece (posT4Rels m) p0 :=
    ⟨rotateWord w₁ q₁, ⟨w₁, hw₁, q₁, Or.inl rfl⟩,
     rotateWord w₂ q₂, ⟨w₂, hw₂, q₂, Or.inl rfl⟩,
     hrot_ne, hp0_pref1, hp0_pref2⟩
  have hle := posT4Rels_piece_bound m hm p0 hp0_piece
  omega

/-- Uniform piece-length bound for `commT4Rels m` (`m ≥ 3`): every piece has length at most
`16 * m - 15`. -/
theorem commT4Rels_piece_bound (m : ℕ) (hm : 3 ≤ m) (p : Word 2)
    (hp : IsPiece (commT4Rels m) p) :
    p.length ≤ 16 * m - 15 := by
  have hmem : ∀ r₀ ∈ commT4Rels m, ∃ w ∈ posT4Rels m, r₀ = substComm w := by
    intro r₀ hr₀
    simp only [commT4Rels, List.mem_cons, List.not_mem_nil, or_false] at hr₀
    rcases hr₀ with rfl | rfl
    · exact ⟨posT4Rel1 m, by simp [posT4Rels], substComm_posT4Rel1 m⟩
    · exact ⟨posT4Rel2 m, by simp [posT4Rels], substComm_posT4Rel2 m⟩
  rcases hp with ⟨r₁, ⟨r₁₀, hr₁₀, k₁, rfl | rfl⟩,
    r₂, ⟨r₂₀, hr₂₀, k₂, rfl | rfl⟩, hne, hp₁, hp₂⟩
  · obtain ⟨w₁, hw₁, rfl⟩ := hmem r₁₀ hr₁₀
    obtain ⟨w₂, hw₂, rfl⟩ := hmem r₂₀ hr₂₀
    exact commT4_piece_pos_pos m hm hw₁ hw₂ hne hp₁ hp₂
  · obtain ⟨w₁, hw₁, rfl⟩ := hmem r₁₀ hr₁₀
    obtain ⟨w₂, hw₂, rfl⟩ := hmem r₂₀ hr₂₀
    exact commT4_piece_pos_neg m hm hw₁ hw₂ hp₁ hp₂
  · obtain ⟨w₁, hw₁, rfl⟩ := hmem r₁₀ hr₁₀
    obtain ⟨w₂, hw₂, rfl⟩ := hmem r₂₀ hr₂₀
    exact commT4_piece_pos_neg m hm hw₂ hw₁ hp₂ hp₁
  · obtain ⟨w₁, hw₁, rfl⟩ := hmem r₁₀ hr₁₀
    obtain ⟨w₂, hw₂, rfl⟩ := hmem r₂₀ hr₂₀
    obtain ⟨k₁', k₂', hne', hp₁', hp₂'⟩ := piece_wordInv_of_prefix_inv hne hp₁ hp₂
    simpa [wordInv_length] using commT4_piece_pos_pos m hm hw₁ hw₂ hne' hp₁' hp₂'

/-- `NoProperPower (commT4Rels m)` for all `m ≥ 3`. -/
theorem commT4Rels_noProperPower (m : ℕ) (hm : 3 ≤ m) :
    NoProperPower (commT4Rels m) := by
  apply noProperPower_of_no_nontrivial_rotate (commT4Rels m)
  · intro r hr
    simp only [commT4Rels, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine ⟨by
          intro h; have := commT4Rel1_length m; rw [h] at this; simp at this; nlinarith, ?_⟩
      rw [substComm_posT4Rel1]; exact substComm_isCyclicallyReduced _
    · refine ⟨by
          intro h; have := commT4Rel2_length m; rw [h] at this; simp at this; nlinarith, ?_⟩
      rw [substComm_posT4Rel2]; exact substComm_isCyclicallyReduced _
  · intro r hr d hd0 hdlt hfix
    have hsub : ∃ w ∈ posT4Rels m, r = substComm w := by
      simp only [commT4Rels, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨posT4Rel1 m, by simp [posT4Rels], substComm_posT4Rel1 m⟩
      · exact ⟨posT4Rel2 m, by simp [posT4Rels], substComm_posT4Rel2 m⟩
    rcases hsub with ⟨w, hw, rfl⟩
    have hw_len : w.length = m * (m + 2) := by
      simp only [posT4Rels, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact posT4Rel1_length m
      · exact posT4Rel2_length m
    have hd_mod4 : d % 4 = 0 := by
      have h2 : 2 ≤ (substComm w).length := by rw [substComm_length, hw_len]; nlinarith
      have hp₁ : substComm w <+: rotateWord (substComm w) d := by rw [hfix]
      have hp₂ : substComm w <+: rotateWord (substComm w) 0 := by rw [rotateWord_zero]
      have := comm_rot_mod4_eq h2 hp₁ hp₂
      simpa using this
    let d₀ := d / 4
    have hd_eq : d = 4 * d₀ := by dsimp [d₀]; omega
    have hd₀_pos : 0 < d₀ := by dsimp [d₀]; omega
    have hd₀_lt : d₀ < w.length := by rw [substComm_length] at hdlt; dsimp [d₀]; omega
    rw [hd_eq, substComm_rotateWord_mul4] at hfix
    have hw_fix : rotateWord w d₀ = w := by
      apply List.ext_getElem (rotateWord_length w d₀)
      intro t ht1 ht2
      have hidx : 4 * t + 1 < (substComm w).length := by rw [substComm_length]; omega
      have h1 := congrArg (fun u ↦ u[4 * t + 1]?) hfix
      rw [List.getElem?_eq_getElem (by rw [substComm_length, rotateWord_length]; omega),
        List.getElem?_eq_getElem hidx] at h1
      have h2 := Option.some.inj h1
      rw [substComm_getElem, substComm_getElem] at h2
      have hdiv : (4 * t + 1) / 4 = t := by omega
      have hmod : (4 * t + 1) % 4 = 1 := by omega
      simp only [hdiv, hmod] at h2
      have hgen : ((rotateWord w d₀)[t]'ht1).1 = (w[t]'ht2).1 := by
        rcases ha : ((rotateWord w d₀)[t]'ht1).1 with ⟨a, ha'⟩
        rcases hb : (w[t]'ht2).1 with ⟨b, hb'⟩
        have hfa : a = 0 ∨ a = 1 := by omega
        have hfb : b = 0 ∨ b = 1 := by omega
        rcases hfa with rfl | rfl <;> rcases hfb with rfl | rfl <;>
          simp [ha, hb, commA, commB, g1, G1] at h2 ⊢
      have hpos1 : ((rotateWord w d₀)[t]'ht1).2 = true :=
        posT4Rels_positive m w hw _ (mem_of_mem_rotateWord (List.getElem_mem _))
      have hpos2 : (w[t]'ht2).2 = true := posT4Rels_positive m w hw _ (List.getElem_mem _)
      exact Prod.ext hgen (hpos1.trans hpos2.symm)
    simp only [posT4Rels, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact no_nontrivial_rotate_posT4Rel1 m (by omega) d₀ hd₀_pos hd₀_lt hw_fix
    · exact no_nontrivial_rotate_posT4Rel2 m (by omega) d₀ hd₀_pos hd₀_lt hw_fix

/-! ### Part 6: `C'(λ)` for `commT4Rels m` (`m ≥ 3`) and parameterized headline -/

private lemma symmetrized_commT4Rels_length (m : ℕ) {r : Word 2}
    (hr : r ∈ Symmetrized (commT4Rels m)) :
    r.length = 4 * m * (m + 2) := by
  rcases hr with ⟨r₀, hr₀, k, rfl | rfl⟩
  · rw [rotateWord_length]
    simp only [commT4Rels, List.mem_cons, List.not_mem_nil, or_false] at hr₀
    rcases hr₀ with rfl | rfl
    · exact commT4Rel1_length m
    · exact commT4Rel2_length m
  · rw [rotateWord_length, wordInv_length]
    simp only [commT4Rels, List.mem_cons, List.not_mem_nil, or_false] at hr₀
    rcases hr₀ with rfl | rfl
    · exact commT4Rel1_length m
    · exact commT4Rel2_length m

theorem commT4Rels_smallCancellation (m : ℕ) (hm : 3 ≤ m) :
    (commT4Rel1 m).length = 4 * m * (m + 2) ∧
    (commT4Rel2 m).length = 4 * m * (m + 2) ∧
    NoProperPower (commT4Rels m) ∧
    (∀ p : Word 2, IsPiece (commT4Rels m) p → p.length ≤ 16 * m - 15) ∧
    (∀ lam : ℚ, ((16 * m - 15 : ℕ) : ℚ) < lam * ((4 * m * (m + 2) : ℕ) : ℚ) →
      SatisfiesCPrime (commT4Rels m) lam) ∧
    (13 ≤ m → SatisfiesCPrime (commT4Rels m) (1 / 4)) ∧
    (21 ≤ m → SatisfiesCPrime (commT4Rels m) (1 / 6)) ∧
    (29 ≤ m → SatisfiesCPrime (commT4Rels m) (1 / 8)) := by
  have hcr : ∀ r ∈ commT4Rels m, r ≠ [] ∧ IsCyclicallyReduced r := by
    intro r hr
    simp only [commT4Rels, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine ⟨by
          intro h; have := commT4Rel1_length m; rw [h] at this; simp at this; nlinarith, ?_⟩
      rw [substComm_posT4Rel1]; exact substComm_isCyclicallyReduced _
    · refine ⟨by
          intro h; have := commT4Rel2_length m; rw [h] at this; simp at this; nlinarith, ?_⟩
      rw [substComm_posT4Rel2]; exact substComm_isCyclicallyReduced _
  have hcprime : ∀ lam : ℚ,
      ((16 * m - 15 : ℕ) : ℚ) < lam * ((4 * m * (m + 2) : ℕ) : ℚ) →
      SatisfiesCPrime (commT4Rels m) lam := by
    intro lam hlam
    have hpos_num : (0 : ℚ) < ((16 * m - 15 : ℕ) : ℚ) := by
      have : 0 < 16 * m - 15 := by omega
      exact_mod_cast this
    have hpos_den : (0 : ℚ) < ((4 * m * (m + 2) : ℕ) : ℚ) := by
      have : 0 < 4 * m * (m + 2) := by nlinarith
      exact_mod_cast this
    have hpos_lam : 0 < lam := by nlinarith
    refine ⟨hpos_lam, hcr, fun r hr p hp _ ↦ ?_⟩
    have hplen : p.length ≤ 16 * m - 15 := commT4Rels_piece_bound m hm p hp
    have hrlen : r.length = 4 * m * (m + 2) := symmetrized_commT4Rels_length m hr
    have hpq : (p.length : ℚ) ≤ ((16 * m - 15 : ℕ) : ℚ) := by exact_mod_cast hplen
    rw [hrlen]
    exact lt_of_le_of_lt hpq hlam
  refine ⟨commT4Rel1_length m, commT4Rel2_length m, commT4Rels_noProperPower m hm,
    commT4Rels_piece_bound m hm, hcprime, ?_, ?_, ?_⟩
  · intro hm13
    apply hcprime
    have hsub : ((16 * m - 15 : ℕ) : ℚ) = 16 * (m : ℚ) - 15 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hden : ((4 * m * (m + 2) : ℕ) : ℚ) = 4 * (m : ℚ) * ((m : ℚ) + 2) := by
      push_cast; ring
    rw [hsub, hden]
    have : (13 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm13
    nlinarith
  · intro hm21
    apply hcprime
    have hsub : ((16 * m - 15 : ℕ) : ℚ) = 16 * (m : ℚ) - 15 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hden : ((4 * m * (m + 2) : ℕ) : ℚ) = 4 * (m : ℚ) * ((m : ℚ) + 2) := by
      push_cast; ring
    rw [hsub, hden]
    have : (21 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm21
    nlinarith
  · intro hm29
    apply hcprime
    have hsub : ((16 * m - 15 : ℕ) : ℚ) = 16 * (m : ℚ) - 15 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hden : ((4 * m * (m + 2) : ℕ) : ℚ) = 4 * (m : ℚ) * ((m : ℚ) + 2) := by
      push_cast; ring
    rw [hsub, hden]
    have : (29 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm29
    nlinarith

/-- Full commutator family headline, parameterized by the `C'(1/8)` torsion theorem. -/
theorem commT4Group_h1Z2_cPrime_t4_not_uniqueProds_of_torsion
    (htors : ∀ (R : List (Word 2)) (lam : ℚ),
      lam ≤ 1 / 8 → SatisfiesCPrime R lam → NoProperPower R →
      IsMulTorsionFree (PresGroup R)) :
    (∀ m : ℕ, 1 ≤ m →
      SatisfiesT (commT4Rels m) 4 ∧
      Nonempty (Abelianization (CommT4Group m) ≃* Multiplicative (ℤ × ℤ)) ∧
      ¬ UniqueProds (CommT4Group m) ∧
      ¬ Collision.Diffuse (CommT4Group m) ∧
      ¬ Collision.IsLeftOrderable (CommT4Group m)) ∧
    (∀ m : ℕ, 3 ≤ m →
      (commT4Rel1 m).length = 4 * m * (m + 2) ∧
      (commT4Rel2 m).length = 4 * m * (m + 2) ∧
      NoProperPower (commT4Rels m) ∧
      (∀ p : Word 2, IsPiece (commT4Rels m) p → p.length ≤ 16 * m - 15) ∧
      (∀ lam : ℚ, ((16 * m - 15 : ℕ) : ℚ) < lam * ((4 * m * (m + 2) : ℕ) : ℚ) →
        SatisfiesCPrime (commT4Rels m) lam) ∧
      (13 ≤ m → SatisfiesCPrime (commT4Rels m) (1 / 4)) ∧
      (21 ≤ m → SatisfiesCPrime (commT4Rels m) (1 / 6)) ∧
      (29 ≤ m → SatisfiesCPrime (commT4Rels m) (1 / 8))) ∧
    (∀ m : ℕ, 29 ≤ m → IsMulTorsionFree (CommT4Group m)) ∧
    (∀ lam : ℚ, 0 < lam →
      ∃ m : ℕ, 29 ≤ m ∧
        SatisfiesCPrime (commT4Rels m) lam ∧
        SatisfiesT (commT4Rels m) 4 ∧
        NoProperPower (commT4Rels m) ∧
        IsMulTorsionFree (CommT4Group m) ∧
        Nonempty (Abelianization (CommT4Group m) ≃* Multiplicative (ℤ × ℤ)) ∧
        ¬ UniqueProds (CommT4Group m)) ∧
    Nonempty (Abelianization CommT4Group21 ≃* Multiplicative (ℤ × ℤ)) ∧
    Nonempty (Abelianization CommT4Group29 ≃* Multiplicative (ℤ × ℤ)) := by
  have htf : ∀ m : ℕ, 29 ≤ m → IsMulTorsionFree (CommT4Group m) := by
    intro m hm29
    have hsc := commT4Rels_smallCancellation m (by omega)
    exact htors (commT4Rels m) (1 / 8) le_rfl (hsc.2.2.2.2.2.2.2 hm29) hsc.2.2.1
  refine ⟨fun m hm ↦ ?_, commT4Rels_smallCancellation, htf, ?_,
    ⟨commT4AbEquiv 21⟩, ⟨commT4AbEquiv 29⟩⟩
  · obtain ⟨hUP, hD, hLO⟩ := commT4Group_not_up m hm
    exact ⟨commT4Rels_satisfiesT4 m, ⟨commT4AbEquiv m⟩, hUP, hD, hLO⟩
  · intro lam hlam
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / lam)
    let m := max 29 N
    have hm29 : 29 ≤ m := le_max_left 29 N
    have hsc := commT4Rels_smallCancellation m (by omega)
    have hcp : SatisfiesCPrime (commT4Rels m) lam := by
      apply hsc.2.2.2.2.1
      have hsub : ((16 * m - 15 : ℕ) : ℚ) = 16 * (m : ℚ) - 15 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hden : ((4 * m * (m + 2) : ℕ) : ℚ) = 4 * (m : ℚ) * ((m : ℚ) + 2) := by
        push_cast; ring
      rw [hsub, hden]
      have hmN : (4 : ℚ) / lam < (m : ℚ) :=
        lt_of_lt_of_le hN (by exact_mod_cast le_max_right 29 N)
      have hmlam : 4 < lam * (m : ℚ) := by
        have := (div_lt_iff₀ hlam).mp hmN
        linarith
      have hmpos : (0 : ℚ) < (m : ℚ) := by
        have : 0 < m := by omega
        exact_mod_cast this
      nlinarith
    exact ⟨m, hm29, hcp, commT4Rels_satisfiesT4 m, hsc.2.2.1, htf m hm29,
      ⟨commT4AbEquiv m⟩, (commT4Group_not_up m (by omega)).1⟩

/-- Headline `cPrime_t4_torsionFree_not_uniqueProds` parameterized by the `C'(1/8)` torsion
theorem. -/
theorem cPrime_t4_torsionFree_not_uniqueProds_of_torsion
    (htors : ∀ (R : List (Word 2)) (lam : ℚ),
      lam ≤ 1 / 8 → SatisfiesCPrime R lam → NoProperPower R →
      IsMulTorsionFree (PresGroup R)) :
    (∀ m : ℕ, 29 ≤ m →
      IsMulTorsionFree (PosT4Group m) ∧
      ¬ UniqueProds (PosT4Group m) ∧
      ¬ Collision.Diffuse (PosT4Group m) ∧
      ¬ Collision.IsLeftOrderable (PosT4Group m)) ∧
    (∀ (lam : ℚ) (p : ℕ), 0 < lam →
      ∃ m : ℕ,
        IsPositiveRels (posT4Rels m) ∧
        SatisfiesCPrime (posT4Rels m) lam ∧
        SatisfiesC (posT4Rels m) p ∧
        SatisfiesT (posT4Rels m) 4 ∧
        NoProperPower (posT4Rels m) ∧
        IsMulTorsionFree (PosT4Group m) ∧
        ¬ UniqueProds (PosT4Group m)) := by
  have hsc_all := posT4Rels_smallCancellation_and_t4_proved
  have hnu_all := posT4Group_not_uniqueProds_and_abelianization_proved
  have htf : ∀ m : ℕ, 29 ≤ m → IsMulTorsionFree (PosT4Group m) := by
    intro m hm29
    have hsc := hsc_all.2 m (by omega)
    exact htors (posT4Rels m) (1 / 8) le_rfl (hsc.2.2.2.2.2.2.2.1 hm29) hsc.2.2.1
  refine ⟨fun m hm29 ↦ ?_, fun lam p hlam ↦ ?_⟩
  · have hnu := hnu_all.1 m (by omega)
    exact ⟨htf m hm29, hnu.1, hnu.2.1, hnu.2.2.1⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt (4 / lam)
    let m := max 29 (max N (4 * p))
    have hm29 : 29 ≤ m := le_max_left _ _
    have hsc := hsc_all.2 m (by omega)
    have hcp : SatisfiesCPrime (posT4Rels m) lam := by
      apply hsc.2.2.2.2.1
      have hmN : (4 : ℚ) / lam < (m : ℚ) :=
        lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left _ _) (le_max_right 29 _))
      have hmlam : 4 < lam * (m : ℚ) := by
        have := (div_lt_iff₀ hlam).mp hmN
        linarith
      have hmpos : (0 : ℚ) < (m : ℚ) := by
        have : 0 < m := by omega
        exact_mod_cast this
      nlinarith
    have hC : SatisfiesC (posT4Rels m) p := by
      apply hsc.2.2.2.2.2.2.2.2
      have hmp : 4 * p ≤ m := le_trans (le_max_right _ _) (le_max_right 29 _)
      have hsub1 : m - 1 ≤ m := Nat.sub_le m 1
      have hsub2 : p - 1 ≤ p := Nat.sub_le p 1
      have h1 : 4 * (m - 1) * (p - 1) ≤ 4 * m * p := by nlinarith
      have h2 : 4 * m * p ≤ m * m := by nlinarith
      nlinarith
    exact ⟨m, posT4Rels_positive m, hcp, hC, satisfiesT4_of_positive _ (posT4Rels_positive m),
      hsc.2.2.1, htf m hm29, (hnu_all.1 m (by omega)).1⟩

end T4UP.Proof
