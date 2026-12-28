/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Census.Soundness
public import Order.Hyperbolic3.Census.TwoMonoid
public import Order.SmallCancellation.Ivanov.Abelianization
public import Order.SmallCancellation.Ivanov.PieceBound
import Mathlib.Tactic

/-!
# Failure of `UniqueProds`, `Diffuse`, and `IsLeftOrderable` for `IvanovGroup m`

This module proves:
* `ivanovGroup_cPrime_not_uniqueProds` (Headline 4), via
  `Classify.Proof.not_uniqueProds_of_twoMonoid` and `ivanovRels_cPrime_and_noProperPower`;
* `ivanov_classify_cert_verified` (Headline 7), via `decide` on the computable `NonUPCert.check`
  for `m = 20` and `m = 28` and `Classify.Proved.NonUPCert.sound`.
-/

@[expose] public section

namespace Ivanov.Proof

open Classify

private lemma evalWord_append {n : ℕ} (R : List (Word n)) (w₁ w₂ : Word n) :
    evalWord R (w₁ ++ w₂) = evalWord R w₁ * evalWord R w₂ := by
  rw [evalWord, evalWord, evalWord,
    show FreeGroup.mk (w₁ ++ w₂) = FreeGroup.mk w₁ * FreeGroup.mk w₂ from rfl, map_mul]

private lemma evalWord_repeatWord_g0 (R : List (Word 2)) (k : ℕ) :
    evalWord R (repeatWord [g0] k) = (PresentedGroup.of (rels := relSet R) (0 : Fin 2)) ^ k := by
  induction k with
  | zero =>
    rw [repeatWord, evalWord, show FreeGroup.mk ([] : Word 2) = 1 from rfl, map_one, pow_zero]
  | succ k ih =>
    rw [repeatWord, evalWord_append, ih, pow_succ']
    rfl

private lemma evalWord_repeatWord_G0 (R : List (Word 2)) (k : ℕ) :
    evalWord R (repeatWord [G0] k) =
      (PresentedGroup.of (rels := relSet R) (0 : Fin 2))⁻¹ ^ k := by
  induction k with
  | zero =>
    rw [repeatWord, evalWord, show FreeGroup.mk ([] : Word 2) = 1 from rfl, map_one, pow_zero]
  | succ k ih =>
    rw [repeatWord, evalWord_append, ih, pow_succ']
    have hG0 : evalWord R [G0] = (PresentedGroup.of (rels := relSet R) (0 : Fin 2))⁻¹ := by
      rw [evalWord]
      change PresentedGroup.mk (relSet R) ((FreeGroup.of (0 : Fin 2))⁻¹) = _
      rw [map_inv]
      rfl
    rw [hG0]

private lemma evalWord_ivanovPosRel_eq_prod (R : List (Word 2)) (m : ℕ) :
    (((List.range m).map (· + 1)).map fun p ↦
      (PresentedGroup.of (rels := relSet R) (0 : Fin 2)) ^ p *
        PresentedGroup.of (rels := relSet R) (1 : Fin 2)).prod =
      evalWord R (ivanovPosRel m) := by
  induction m with
  | zero =>
    simp [ivanovPosRel, evalWord, show FreeGroup.mk ([] : Word 2) = 1 from rfl]
  | succ m ih =>
    have hstep : ivanovPosRel (m + 1) =
        ivanovPosRel m ++ (repeatWord [g0] (m + 1) ++ [g1]) := by
      simp [ivanovPosRel, List.range_succ]
    rw [List.range_succ, List.map_append, List.map_append, List.prod_append, ih, hstep,
      evalWord_append, evalWord_append, evalWord_repeatWord_g0]
    simp [evalWord]
    rfl

private lemma evalWord_ivanovNegRel_eq_prod (R : List (Word 2)) (m : ℕ) :
    (((List.range m).map (· + 1)).map fun q ↦
      (PresentedGroup.of (rels := relSet R) (0 : Fin 2))⁻¹ ^ q *
        PresentedGroup.of (rels := relSet R) (1 : Fin 2)).prod =
      evalWord R (ivanovNegRel m) := by
  induction m with
  | zero =>
    simp [ivanovNegRel, evalWord, show FreeGroup.mk ([] : Word 2) = 1 from rfl]
  | succ m ih =>
    have hstep : ivanovNegRel (m + 1) =
        ivanovNegRel m ++ (repeatWord [G0] (m + 1) ++ [g1]) := by
      simp [ivanovNegRel, List.range_succ]
    rw [List.range_succ, List.map_append, List.map_append, List.prod_append, ih, hstep,
      evalWord_append, evalWord_append, evalWord_repeatWord_G0]
    simp [evalWord]
    rfl

/-- Every `IvanovGroup m` (`m ≥ 2`) fails `UniqueProds`. -/
theorem ivanovGroup_not_uniqueProds (m : ℕ) (hm : 2 ≤ m) :
    ¬ UniqueProds (IvanovGroup m) := by
  obtain ⟨hu, hs⟩ := ivanovGroup_gens_ne_one hm
  let ps : List ℕ := (List.range m).map (· + 1)
  have hps_ne : ps ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [ps] at this; omega
  have hps_pos : ∀ p ∈ ps, 1 ≤ p := by
    intro p hp
    simp only [ps, List.mem_map, List.mem_range] at hp
    obtain ⟨i, -, rfl⟩ := hp; omega
  have hpos : (ps.map fun p ↦
      (PresentedGroup.of (rels := relSet (ivanovRels m)) (0 : Fin 2)) ^ p *
        PresentedGroup.of (rels := relSet (ivanovRels m)) (1 : Fin 2)).prod = 1 := by
    rw [evalWord_ivanovPosRel_eq_prod]
    exact (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.subset_normalClosure ⟨ivanovPosRel m, by simp [ivanovRels], rfl⟩)
  have hneg : (ps.map fun q ↦
      (PresentedGroup.of (rels := relSet (ivanovRels m)) (0 : Fin 2))⁻¹ ^ q *
        PresentedGroup.of (rels := relSet (ivanovRels m)) (1 : Fin 2)).prod = 1 := by
    rw [evalWord_ivanovNegRel_eq_prod]
    exact (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.subset_normalClosure ⟨ivanovNegRel m, by simp [ivanovRels], rfl⟩)
  exact Classify.Proof.not_uniqueProds_of_twoMonoid hu hs ps ps hps_ne hps_ne hps_pos hps_pos
    hpos hneg

/-- Headline 4: `IvanovGroup m` fails `UniqueProds`, `Diffuse`, and `IsLeftOrderable` for all
`m ≥ 2`, and gives `C'(λ)` non-proper-power non-UP presentations for every `λ > 0`. -/
theorem ivanovGroup_cPrime_not_uniqueProds :
    (∀ m : ℕ, 2 ≤ m →
      ¬ UniqueProds (IvanovGroup m) ∧
      ¬ Collision.Diffuse (IvanovGroup m) ∧
      ¬ Collision.IsLeftOrderable (IvanovGroup m)) ∧
    (∀ lam : ℚ, 0 < lam →
      ∃ m : ℕ, SatisfiesCPrime (ivanovRels m) lam ∧ NoProperPower (ivanovRels m) ∧
        ¬ UniqueProds (IvanovGroup m)) := by
  constructor
  · intro m hm
    have hnotUP : ¬ UniqueProds (IvanovGroup m) := ivanovGroup_not_uniqueProds m hm
    have hnotDiff : ¬ Collision.Diffuse (IvanovGroup m) := fun h ↦
      hnotUP (@Collision.Diffuse.toUniqueProds _ _ h)
    have hnotLO : ¬ Collision.IsLeftOrderable (IvanovGroup m) := fun h ↦
      hnotDiff h.diffuse
    exact ⟨hnotUP, hnotDiff, hnotLO⟩
  · intro lam hlam
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / lam)
    let m : ℕ := max 3 N
    have hm3 : 3 ≤ m := le_max_left 3 N
    have hmN : (N : ℚ) ≤ (m : ℚ) := by exact_mod_cast le_max_right 3 N
    have h4lt : 4 < lam * (m : ℚ) := by
      have h1 : 4 / lam < (m : ℚ) := lt_of_lt_of_le hN hmN
      have h2 : 4 < (m : ℚ) * lam := (div_lt_iff₀ hlam).mp h1
      linarith
    have hcp_all := ivanovRels_cPrime_and_noProperPower m hm3
    refine ⟨m, hcp_all.2.2.2.2.1 lam ?_, hcp_all.2.2.1, ivanovGroup_not_uniqueProds m (by omega)⟩
    have hm_pos : (0 : ℚ) < (m : ℚ) := by
      have : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm3
      linarith
    nlinarith

private lemma freeReduce_eq_freeGroup_reduce {n : ℕ} (w : Word n) :
    freeReduce w = FreeGroup.reduce w := by
  induction w with
  | nil => rfl
  | cons l rest ih =>
    rw [freeReduce, ih, FreeGroup.reduce.cons]
    cases FreeGroup.reduce rest with
    | nil => rfl
    | cons k tail =>
      dsimp only [freeReduceStep]
      by_cases h1 : l.1 = k.1
      · by_cases h2 : l.2 = !k.2
        · have hk2 : k.2 = !l.2 := by cases hl : l.2 <;> cases hk : k.2 <;> simp [hl, hk] at h2 ⊢
          have hcond : (k.1 == l.1 && k.2 == !l.2) = true := by simp [h1, hk2]
          rw [hcond]
          simp only [h1, h2, and_self, ↓reduceIte]
        · have hk2 : ¬ (k.2 = !l.2) := by
            cases hl : l.2 <;> cases hk : k.2 <;> simp [hl, hk] at h2 ⊢
          have hcond : (k.1 == l.1 && k.2 == !l.2) = false := by simp [h1, hk2]
          rw [hcond]
          simp only [h1, h2, and_false, Bool.false_eq_true, ↓reduceIte]
      · have h1' : k.1 ≠ l.1 := Ne.symm h1
        simp [h1, h1']

private lemma freeReduce_wordInv_append_self {n : ℕ} (w : Word n) :
    freeReduce (wordInv w ++ w) = [] := by
  rw [freeReduce_eq_freeGroup_reduce]
  have h1 : FreeGroup.mk (wordInv w ++ w) = FreeGroup.mk ([] : Word n) := by
    rw [show FreeGroup.mk (wordInv w ++ w) = FreeGroup.mk (wordInv w) * FreeGroup.mk w from rfl,
      freeGroup_mk_wordInv, inv_mul_cancel]
    rfl
  exact (FreeGroup.reduce.sound h1).trans FreeGroup.reduce_nil

private lemma matMulMod_ut (m b c : ℕ) :
    matMulMod m ⟨1 % m, b % m, 0, 1 % m⟩ ⟨1 % m, c % m, 0, 1 % m⟩ =
      ⟨1 % m, (b + c) % m, 0, 1 % m⟩ := by
  unfold matMulMod
  simp only [mul_zero, add_zero, zero_mul, zero_add]
  congr 1
  · exact (Nat.mul_mod 1 1 m).symm.trans (by simp)
  · calc (1 % m * (c % m) + b % m * (1 % m)) % m
        = ((1 % m * (c % m)) % m + (b % m * (1 % m)) % m) % m := Nat.add_mod _ _ _
      _ = ((1 * c) % m + (b * 1) % m) % m := by
          rw [← Nat.mul_mod 1 c m, ← Nat.mul_mod b 1 m]
      _ = (c + b) % m := by rw [one_mul, mul_one, ← Nat.add_mod]
      _ = (b + c) % m := by rw [add_comm]
  · exact (Nat.mul_mod 1 1 m).symm.trans (by simp)

private lemma matInvMod_ut (m b : ℕ) :
    matInvMod m ⟨1 % m, b % m, 0, 1 % m⟩ = ⟨1 % m, (m - b % m) % m, 0, 1 % m⟩ := by
  unfold matInvMod
  simp

private lemma ivanovCert_check_true (m : ℕ) (hm : 3 ≤ m) :
    (ivanovCert m).check (ivanovRels m) = true := by
  have hm_pos : 0 < m := by omega
  let rep : SL2ModRep 2 :=
    { modulus := m, gens := [⟨1 % m, 2 % m, 0, 1 % m⟩, ⟨1 % m, 1 % m, 0, 1 % m⟩] }
  let stepFn : Mat2Mod → Fin 2 × Bool → Mat2Mod := fun acc l ↦
    let g := rep.gens.getD l.1.1 (idMat m)
    matMulMod m acc (if l.2 then g else matInvMod m g)
  have hfold_g0 : ∀ (k b : ℕ),
      (repeatWord [g0] k).foldl stepFn ⟨1 % m, b % m, 0, 1 % m⟩ =
        ⟨1 % m, (b + 2 * k) % m, 0, 1 % m⟩ := by
    intro k
    induction k with
    | zero => intro b; simp [repeatWord]
    | succ k ih =>
      intro b
      simp only [repeatWord, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hstep1 : stepFn ⟨1 % m, b % m, 0, 1 % m⟩ g0 = ⟨1 % m, (b + 2) % m, 0, 1 % m⟩ := by
        simpa [stepFn, rep, g0] using matMulMod_ut m b 2
      rw [hstep1, ih]
      congr 1
      have h1 : b + 2 + 2 * k = b + 2 * (k + 1) := by omega
      rw [← h1]
  have hfold_G0 : ∀ (k b : ℕ),
      (repeatWord [G0] k).foldl stepFn ⟨1 % m, b % m, 0, 1 % m⟩ =
        ⟨1 % m, (b + (m - 2) * k) % m, 0, 1 % m⟩ := by
    intro k
    induction k with
    | zero => intro b; simp [repeatWord]
    | succ k ih =>
      intro b
      simp only [repeatWord, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have h2m : 2 % m = 2 := Nat.mod_eq_of_lt (by omega)
      have hstep1 : stepFn ⟨1 % m, b % m, 0, 1 % m⟩ G0 =
          ⟨1 % m, (b + (m - 2)) % m, 0, 1 % m⟩ := by
        have hinv : matInvMod m ⟨1 % m, 2 % m, 0, 1 % m⟩ = ⟨1 % m, (m - 2) % m, 0, 1 % m⟩ := by
          rw [matInvMod_ut, h2m]
        simpa [stepFn, rep, G0, hinv] using matMulMod_ut m b (m - 2)
      rw [hstep1, ih]
      congr 1
      have h1 : b + (m - 2) + (m - 2) * k = b + (m - 2) * (k + 1) := by ring
      rw [← h1]
  have hfold_pos : ∀ (k b : ℕ),
      (ivanovPosRel k).foldl stepFn ⟨1 % m, b % m, 0, 1 % m⟩ =
        ⟨1 % m, (b + k * (k + 1) + k) % m, 0, 1 % m⟩ := by
    intro k
    induction k with
    | zero => intro b; simp [ivanovPosRel]
    | succ k ih =>
      intro b
      have hstep : ivanovPosRel (k + 1) =
          ivanovPosRel k ++ (repeatWord [g0] (k + 1) ++ [g1]) := by
        simp [ivanovPosRel, List.range_succ]
      rw [hstep, List.foldl_append, List.foldl_append, ih, hfold_g0]
      simp only [List.foldl_cons, List.foldl_nil]
      have hstep_g1 : ∀ c, stepFn ⟨1 % m, c % m, 0, 1 % m⟩ g1 =
          ⟨1 % m, (c + 1) % m, 0, 1 % m⟩ := fun c ↦ by
        simpa [stepFn, rep, g1] using matMulMod_ut m c 1
      rw [hstep_g1]
      congr 1
      have h1 : b + k * (k + 1) + k + 2 * (k + 1) + 1 = b + (k + 1) * (k + 1 + 1) + (k + 1) := by
        ring
      rw [← h1]
  have hfold_neg : ∀ (k b : ℕ),
      (ivanovNegRel k).foldl stepFn ⟨1 % m, b % m, 0, 1 % m⟩ =
        ⟨1 % m, (b + (m - 2) * (k * (k + 1) / 2) + k) % m, 0, 1 % m⟩ := by
    intro k
    induction k with
    | zero => intro b; simp [ivanovNegRel]
    | succ k ih =>
      intro b
      have hstep : ivanovNegRel (k + 1) =
          ivanovNegRel k ++ (repeatWord [G0] (k + 1) ++ [g1]) := by
        simp [ivanovNegRel, List.range_succ]
      rw [hstep, List.foldl_append, List.foldl_append, ih, hfold_G0]
      simp only [List.foldl_cons, List.foldl_nil]
      have hstep_g1 : ∀ c, stepFn ⟨1 % m, c % m, 0, 1 % m⟩ g1 =
          ⟨1 % m, (c + 1) % m, 0, 1 % m⟩ := fun c ↦ by
        simpa [stepFn, rep, g1] using matMulMod_ut m c 1
      rw [hstep_g1]
      congr 1
      have htri : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
        have h1 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
        rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      have h1 : b + (m - 2) * (k * (k + 1) / 2) + k + (m - 2) * (k + 1) + 1 =
          b + (m - 2) * ((k + 1) * (k + 1 + 1) / 2) + (k + 1) := by
        rw [htri]; ring
      rw [← h1]
  have heval_pos : evalMat rep (ivanovPosRel m) = idMat m := by
    have h1 := hfold_pos m 0
    have h0 : (0 + m * (m + 1) + m) % m = 0 := by
      have : 0 + m * (m + 1) + m = m * (m + 2) := by ring
      rw [this, Nat.mul_mod_right]
    simpa [evalMat, idMat, stepFn, h0] using h1
  have heval_neg : evalMat rep (ivanovNegRel m) = idMat m := by
    have h1 := hfold_neg m 0
    have h0 : (0 + (m - 2) * (m * (m + 1) / 2) + m) % m = 0 := by
      rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
      · cases t with
        | zero => omega
        | succ t' =>
          have hm_eq : m = 2 * (t' + 1) := by omega
          have hdiv : m * (m + 1) / 2 = (t' + 1) * (m + 1) := by
            rw [hm_eq, show 2 * (t' + 1) * (2 * (t' + 1) + 1) =
              2 * ((t' + 1) * (2 * (t' + 1) + 1)) by ring,
              Nat.mul_div_cancel_left _ (by decide)]
          have hsub : m - 2 = 2 * t' := by omega
          have hfac : 0 + (m - 2) * (m * (m + 1) / 2) + m =
              m * (t' * (m + 1) + 1) := by
            rw [hdiv, hsub, hm_eq]; ring
          rw [hfac, Nat.mul_mod_right]
      · have hdiv : m * (m + 1) / 2 = m * (t + 1) := by
          have : m + 1 = 2 * (t + 1) := by omega
          rw [this, show m * (2 * (t + 1)) = 2 * (m * (t + 1)) by ring,
            Nat.mul_div_cancel_left _ (by decide)]
        have hfac : 0 + (m - 2) * (m * (m + 1) / 2) + m =
            m * ((m - 2) * (t + 1) + 1) := by
          rw [hdiv]; ring
        rw [hfac, Nat.mul_mod_right]
    rw [h0] at h1
    simpa [evalMat, idMat, stepFn, rep] using h1
  have hcheckRep : checkRep (ivanovRels m) rep = true := by
    have hdet : ∀ b, isDetOne m ⟨1 % m, b % m, 0, 1 % m⟩ = true := fun b ↦ by
      simp only [isDetOne, mul_zero, zero_add, beq_iff_eq]
      exact (Nat.mul_mod 1 1 m).symm.trans (by simp)
    have hm2 : 2 ≤ m := by omega
    simp [checkRep, ivanovRels, rep, hm2, hdet 2, hdet 1, heval_pos, heval_neg]
  have hu_ne : evalMat rep [g0] ≠ idMat m := by
    have h1 := hfold_g0 1 0
    have h2 : evalMat rep [g0] = ⟨1 % m, 2 % m, 0, 1 % m⟩ := by
      simpa [evalMat, idMat, stepFn, repeatWord] using h1
    rw [h2]
    intro heq
    have hb : 2 % m = 0 := congrArg Mat2Mod.b heq
    rw [Nat.mod_eq_of_lt (by omega)] at hb
    omega
  have hs_ne : evalMat rep [g1] ≠ idMat m := by
    have h1 : evalMat rep [g1] = ⟨1 % m, 1 % m, 0, 1 % m⟩ := by
      simpa [evalMat, idMat, stepFn, rep, g1] using matMulMod_ut m 0 1
    rw [h1]
    intro heq
    have hb : 1 % m = 0 := congrArg Mat2Mod.b heq
    rw [Nat.mod_eq_of_lt (by omega)] at hb
    omega
  have hposWord : posRelWord [g0] [g1] ((List.range m).map (· + 1)) = ivanovPosRel m := by
    simp [posRelWord, ivanovPosRel, List.flatMap_map]
  have hnegWord : negRelWord [g0] [g1] ((List.range m).map (· + 1)) = ivanovNegRel m := by
    simp [negRelWord, ivanovNegRel, wordInv, List.flatMap_map, g0, G0]
  have hcheckPos : checkTrivial (ivanovRels m) (ivanovPosRel m) [⟨0, 0, 0, true⟩] = true := by
    have hfr : freeReduce (ivanovPosRel m) = ivanovPosRel m := by
      rw [freeReduce_eq_freeGroup_reduce]
      exact freeGroup_reduce_eq_self_of_isFreelyReduced
        (isFreelyReduced_of_isCyclicallyReduced (ivanovPosRel_isCyclicallyReduced m))
    have hrot : rotateWord (wordInv (ivanovPosRel m)) 0 = wordInv (ivanovPosRel m) :=
      rotateList_zero _
    simp [checkTrivial, hfr, applyStep, ivanovRels, hrot, freeReduce_wordInv_append_self]
  have hcheckNeg : checkTrivial (ivanovRels m) (ivanovNegRel m) [⟨0, 1, 0, true⟩] = true := by
    have hfr : freeReduce (ivanovNegRel m) = ivanovNegRel m := by
      rw [freeReduce_eq_freeGroup_reduce]
      exact freeGroup_reduce_eq_self_of_isFreelyReduced
        (isFreelyReduced_of_isCyclicallyReduced (ivanovNegRel_isCyclicallyReduced m))
    have hrot : rotateWord (wordInv (ivanovNegRel m)) 0 = wordInv (ivanovNegRel m) :=
      rotateList_zero _
    simp [checkTrivial, hfr, applyStep, ivanovRels, hrot, freeReduce_wordInv_append_self]
  simp only [ivanovCert, NonUPCert.check, hposWord, hnegWord, hcheckPos, hcheckNeg, Bool.and_true]
  change checkRep (ivanovRels m) rep && (evalMat rep [g0] != idMat m) &&
    (evalMat rep [g1] != idMat m) &&
    !((List.range m).map (· + 1)).isEmpty && !((List.range m).map (· + 1)).isEmpty &&
    ((List.range m).map (· + 1)).all (fun p ↦ decide (1 ≤ p)) &&
    ((List.range m).map (· + 1)).all (fun q ↦ decide (1 ≤ q)) = true
  have hne_range : ((List.range m).map (· + 1)).isEmpty = false := by
    cases m with
    | zero => omega
    | succ m' => simp [List.range_succ]
  have hall_pos : ((List.range m).map (· + 1)).all (fun p ↦ decide (1 ≤ p)) = true := by
    rw [List.all_eq_true]
    intro p hp
    simp only [List.mem_map, List.mem_range] at hp
    obtain ⟨i, -, rfl⟩ := hp
    simp
  simp [hcheckRep, hu_ne, hs_ne, hne_range, hall_pos]

/-- Headline 7: the computable two-monoid certificates for `m = 20` and `m = 28` verify and
certify `¬ UniqueProds IvanovGroup20` and `¬ UniqueProds IvanovGroup28`. -/
theorem ivanov_classify_cert_verified :
    (ivanovCert 20).check (ivanovRels 20) = true ∧
    (ivanovCert 28).check (ivanovRels 28) = true ∧
    ¬ UniqueProds IvanovGroup20 ∧
    ¬ UniqueProds IvanovGroup28 := by
  have h20 : (ivanovCert 20).check (ivanovRels 20) = true := ivanovCert_check_true 20 (by omega)
  have h28 : (ivanovCert 28).check (ivanovRels 28) = true := ivanovCert_check_true 28 (by omega)
  exact ⟨h20, h28,
    Classify.Proof.NonUPCert.sound (ivanovRels 20) (ivanovCert 20) h20,
    Classify.Proof.NonUPCert.sound (ivanovRels 28) (ivanovCert 28) h28⟩

end Ivanov.Proof
