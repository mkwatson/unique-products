module

public import Order.Kappa.DiffuseExt
public import Order.Kappa.PromislowData
public import Order.Kappa.Statement

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Odd-dimensional generalized Hantzsche–Wendt groups

This file analyzes the `(2m + 1)`-dimensional generalized Hantzsche–Wendt Bieberbach group
`HantzscheWendt m` (`m ≥ 1`), whose holonomy is `(ℤ/2ℤ)^{2m}` of order `4^m`, and proves:

* `Kappa.hantzscheWendt_torsionFree`: `HantzscheWendt m` is torsion-free for every `m ≥ 1`.
* `Kappa.collisionCapacity_hantzscheWendt`: `collisionCapacity (HantzscheWendt m) = 2` for every
  `m ≥ 1`, refuting the naive conjecture `κ(G) = |holonomy|`.

The key invariant is the generator-parity subset `S(g) ⊆ Fin (2 * m)` recording which generators
`hwGen m k` appear an odd number of times in `g`. It determines both the diagonal sign vector and
the mod-2 translation vector, simultaneously yielding a direct torsion-freeness proof and an
inductive poly-`ℤ` filtration showing that the index-2 stabilizer of coordinate `0` is diffuse.
-/

@[expose] public section

namespace Kappa

open Collision Finset KappaLaws

namespace HW

/-- A permutation of `Fin n → ℤ` is diagonal affine if each coordinate acts as
`v i ↦ ε i * v i + t i` with `ε i ∈ {1, -1}`. -/
def IsDiagAff {n : ℕ} (g : Equiv.Perm (Fin n → ℤ)) : Prop :=
  ∃ (ε t : Fin n → ℤ), (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ v i, g v i = ε i * v i + t i

/-- The linear sign of a permutation `g` on coordinate `i` (valid when `IsDiagAff g`). -/
def signOf {n : ℕ} (g : Equiv.Perm (Fin n → ℤ)) (i : Fin n) : ℤ :=
  g (fun _ ↦ 1) i - g 0 i

/-- The translation shift of `g` on coordinate `i`. -/
def transOf {n : ℕ} (g : Equiv.Perm (Fin n → ℤ)) (i : Fin n) : ℤ :=
  g 0 i

lemma diagAff_apply {n : ℕ} {g : Equiv.Perm (Fin n → ℤ)} (hg : IsDiagAff g)
    (v : Fin n → ℤ) (i : Fin n) :
    g v i = signOf g i * v i + transOf g i := by
  obtain ⟨ε, t, -, hact⟩ := hg
  have h0 : g 0 i = t i := by simpa using hact 0 i
  have h1 : g (fun _ ↦ 1) i = ε i + t i := by simpa using hact (fun _ ↦ 1) i
  have hε : signOf g i = ε i := by unfold signOf; omega
  rw [hε, transOf, h0]
  exact hact v i

lemma signOf_eq_one_or_neg_one {n : ℕ} {g : Equiv.Perm (Fin n → ℤ)} (hg : IsDiagAff g)
    (i : Fin n) : signOf g i = 1 ∨ signOf g i = -1 := by
  obtain ⟨ε, t, hε, hact⟩ := hg
  have h0 : g 0 i = t i := by simpa using hact 0 i
  have h1 : g (fun _ ↦ 1) i = ε i + t i := by simpa using hact (fun _ ↦ 1) i
  have : signOf g i = ε i := by unfold signOf; omega
  rw [this]
  exact hε i

lemma diagAff_mul_sign {n : ℕ} {g₁ g₂ : Equiv.Perm (Fin n → ℤ)}
    (h₁ : IsDiagAff g₁) (h₂ : IsDiagAff g₂) (i : Fin n) :
    signOf (g₁ * g₂) i = signOf g₁ i * signOf g₂ i := by
  have ha1 := diagAff_apply h₁
  have ha2 := diagAff_apply h₂
  change g₁ (g₂ (fun _ ↦ 1)) i - g₁ (g₂ 0) i = signOf g₁ i * signOf g₂ i
  rw [ha1, ha1, ha2, ha2]
  simp only [Pi.zero_apply, mul_zero, zero_add]
  ring

lemma diagAff_mul_trans {n : ℕ} {g₁ g₂ : Equiv.Perm (Fin n → ℤ)}
    (h₁ : IsDiagAff g₁) (_h₂ : IsDiagAff g₂) (i : Fin n) :
    transOf (g₁ * g₂) i = signOf g₁ i * transOf g₂ i + transOf g₁ i := by
  have ha1 := diagAff_apply h₁
  unfold transOf
  change g₁ (g₂ 0) i = _
  rw [ha1]
  rfl

/-- Target sign on coordinate `i` determined by a generator-parity subset `S ⊆ Fin (2 * m)`. -/
def targetSign (m : ℕ) (S : Finset (Fin (2 * m))) (i : Fin (2 * m + 1)) : ℤ :=
  (-1 : ℤ) ^ (S.filter fun k : Fin (2 * m) ↦ k.castSucc ≠ i).card

/-- Target mod-2 translation on coordinate `i` determined by `S ⊆ Fin (2 * m)`. -/
def targetMod2 (m : ℕ) (S : Finset (Fin (2 * m))) (i : Fin (2 * m + 1)) : ZMod 2 :=
  ((S.filter fun k : Fin (2 * m) ↦ k.castSucc = i ∨ k.succ = i).card : ZMod 2)

/-- Structural invariant satisfied by every element `g ∈ HantzscheWendt m`: `g` is diagonal affine
and its signs and mod-2 translations match `targetSign m S` and `targetMod2 m S` for some
`S : Finset (Fin (2 * m))`. -/
def IsHWForm (m : ℕ) (g : Equiv.Perm (Fin (2 * m + 1) → ℤ)) : Prop :=
  IsDiagAff g ∧ ∃ S : Finset (Fin (2 * m)),
    (∀ i, signOf g i = targetSign m S i) ∧
    (∀ i, (transOf g i : ZMod 2) = targetMod2 m S i)

private lemma symmDiff_filter_card_mod2 {α : Type*} [DecidableEq α]
    (S T : Finset α) (P : α → Prop) [DecidablePred P] :
    ((symmDiff S T).filter P).card % 2 = ((S.filter P).card + (T.filter P).card) % 2 := by
  have h1 : (symmDiff S T).filter P = symmDiff (S.filter P) (T.filter P) := by
    ext x
    simp only [mem_filter, Finset.mem_symmDiff]
    tauto
  rw [h1]
  let A := S.filter P
  let B := T.filter P
  have hdisj : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  have hsd : symmDiff A B = (A \ B) ∪ (B \ A) := rfl
  have hA : (A \ B).card + (A ∩ B).card = A.card := card_sdiff_add_card_inter A B
  have hB : (B \ A).card + (A ∩ B).card = B.card := by
    rw [inter_comm]; exact card_sdiff_add_card_inter B A
  rw [hsd, card_union_of_disjoint hdisj]
  change ((A \ B).card + (B \ A).card) % 2 = (A.card + B.card) % 2
  omega

private lemma neg_one_pow_symmDiff {α : Type*} [DecidableEq α]
    (S T : Finset α) (P : α → Prop) [DecidablePred P] :
    (-1 : ℤ) ^ ((symmDiff S T).filter P).card =
      (-1 : ℤ) ^ (S.filter P).card * (-1 : ℤ) ^ (T.filter P).card := by
  rw [← pow_add]
  have hmod := symmDiff_filter_card_mod2 S T P
  have h1 : ∀ a b : ℕ, a % 2 = b % 2 → (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
    intro a b hab
    rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, hab, pow_add, pow_add,
      pow_mul, pow_mul]
    norm_num
  exact h1 _ _ hmod

private lemma zmod2_cast_symmDiff {α : Type*} [DecidableEq α]
    (S T : Finset α) (P : α → Prop) [DecidablePred P] :
    (((symmDiff S T).filter P).card : ZMod 2) =
      ((S.filter P).card : ZMod 2) + ((T.filter P).card : ZMod 2) := by
  have hmod := symmDiff_filter_card_mod2 S T P
  rw [← Nat.cast_add]
  have h1 : ∀ a b : ℕ, a % 2 = b % 2 → (a : ZMod 2) = (b : ZMod 2) := by
    intro a b hab
    rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, hab]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := rfl
    simp [h2]
  exact h1 _ _ hmod

private lemma isHWForm_one (m : ℕ) : IsHWForm m 1 := by
  refine ⟨⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ Or.inl rfl, fun v i ↦ by simp⟩, ∅, ?_, ?_⟩
  · intro i; simp [signOf, targetSign]
  · intro i; simp [transOf, targetMod2]

private lemma isHWForm_hwGen (m : ℕ) (k : Fin (2 * m)) : IsHWForm m (hwGen m k) := by
  have hne : k.succ ≠ k.castSucc := fun h ↦
    Nat.succ_ne_self k.val (congrArg Fin.val h)
  have hda : IsDiagAff (hwGen m k) := by
    refine ⟨fun i ↦ if i = k.castSucc then 1 else -1,
      fun i ↦ if i = k.castSucc ∨ i = k.succ then 1 else 0,
      fun i ↦ by by_cases h : i = k.castSucc <;> simp [h], fun v i ↦ ?_⟩
    change (if i = k.castSucc then v i + 1
      else if i = k.succ then -v i + 1 else -v i) = _
    by_cases h1 : i = k.castSucc
    · simp [h1]
    · by_cases h2 : i = k.succ
      · simp [h2, hne]
      · simp [h1, h2]
  refine ⟨hda, {k}, ?_, ?_⟩
  · intro i
    unfold signOf targetSign
    change (if i = k.castSucc then (1 : ℤ) + 1
      else if i = k.succ then -1 + 1 else -1) -
      (if i = k.castSucc then (0 : ℤ) + 1
      else if i = k.succ then -0 + 1 else -0) = _
    by_cases h1 : i = k.castSucc
    · subst h1
      have hfilt : (({k} : Finset (Fin (2 * m))).filter fun j ↦ j.castSucc ≠ k.castSucc) = ∅ := by
        ext j; simp
      rw [hfilt]; simp
    · have hk : k.castSucc ≠ i := Ne.symm h1
      have hfilt : (({k} : Finset (Fin (2 * m))).filter fun j ↦ j.castSucc ≠ i) = {k} := by
        ext j
        simp only [mem_filter, mem_singleton, and_iff_left_iff_imp]
        rintro rfl
        exact hk
      rw [hfilt]
      by_cases h2 : i = k.succ <;> simp [h1, h2, hne]
  · intro i
    unfold transOf targetMod2
    have hval : hwGen m k 0 i =
        if i = k.castSucc then 1 else if i = k.succ then 1 else 0 := by
      change (if i = k.castSucc then (0 : ℤ) + 1
        else if i = k.succ then -0 + 1 else -0) = _
      by_cases h1 : i = k.castSucc
      · simp [h1]
      · by_cases h2 : i = k.succ <;> simp [h1, h2]
    rw [hval]
    by_cases h1 : i = k.castSucc
    · subst h1
      have hfilt : (({k} : Finset (Fin (2 * m))).filter fun j ↦
          j.castSucc = k.castSucc ∨ j.succ = k.castSucc) = {k} := by
        ext j
        simp only [mem_filter, mem_singleton, and_iff_left_iff_imp]
        rintro rfl
        exact Or.inl rfl
      rw [hfilt]; simp
    · by_cases h2 : i = k.succ
      · subst h2
        have hfilt : (({k} : Finset (Fin (2 * m))).filter fun j ↦
            j.castSucc = k.succ ∨ j.succ = k.succ) = {k} := by
          ext j
          simp only [mem_filter, mem_singleton, and_iff_left_iff_imp]
          rintro rfl
          exact Or.inr rfl
        rw [hfilt]; simp [h1]
      · have hfilt : (({k} : Finset (Fin (2 * m))).filter fun j ↦
            j.castSucc = i ∨ j.succ = i) = ∅ := by
          ext j; simp only [mem_filter, mem_singleton, notMem_empty, iff_false, not_and]
          rintro rfl (h | h)
          · exact h1 h.symm
          · exact h2 h.symm
        rw [hfilt]; simp [h1, h2]

private lemma isHWForm_hwTrans (m : ℕ) (j : Fin (2 * m + 1)) : IsHWForm m (hwTrans m j) := by
  have hda : IsDiagAff (hwTrans m j) := by
    refine ⟨fun _ ↦ 1, fun i ↦ if i = j then 2 else 0, fun _ ↦ Or.inl rfl, fun v i ↦ ?_⟩
    change (if i = j then v i + 2 else v i) = _
    by_cases h : i = j <;> simp [h]
  refine ⟨hda, ∅, ?_, ?_⟩
  · intro i
    unfold signOf targetSign
    change (if i = j then (1 : ℤ) + 2 else 1) - (if i = j then (0 : ℤ) + 2 else 0) = 1
    by_cases h : i = j <;> simp [h]
  · intro i
    unfold transOf targetMod2
    have hval : hwTrans m j 0 i = if i = j then 2 else 0 := by
      change (if i = j then (0 : ℤ) + 2 else 0) = _
      by_cases h : i = j <;> simp [h]
    rw [hval]
    by_cases h : i = j
    · simp only [h, ↓reduceIte, filter_empty, card_empty, Nat.cast_zero]; decide
    · simp [h]

private lemma isHWForm_mul {m : ℕ} {g₁ g₂ : Equiv.Perm (Fin (2 * m + 1) → ℤ)}
    (h₁ : IsHWForm m g₁) (h₂ : IsHWForm m g₂) : IsHWForm m (g₁ * g₂) := by
  rcases h₁ with ⟨hda₁, S₁, hs₁, ht₁⟩
  rcases h₂ with ⟨hda₂, S₂, hs₂, ht₂⟩
  have hda : IsDiagAff (g₁ * g₂) := by
    refine ⟨fun i ↦ signOf g₁ i * signOf g₂ i,
      fun i ↦ signOf g₁ i * transOf g₂ i + transOf g₁ i, ?_, ?_⟩
    · intro i
      rcases signOf_eq_one_or_neg_one hda₁ i with h | h <;>
        rcases signOf_eq_one_or_neg_one hda₂ i with h' | h' <;> simp [h, h']
    · intro v i
      change g₁ (g₂ v) i = _
      rw [diagAff_apply hda₁, diagAff_apply hda₂]
      ring
  refine ⟨hda, symmDiff S₁ S₂, ?_, ?_⟩
  · intro i
    rw [diagAff_mul_sign hda₁ hda₂, hs₁, hs₂]
    exact (neg_one_pow_symmDiff S₁ S₂ _).symm
  · intro i
    rw [diagAff_mul_trans hda₁ hda₂]
    have hsign_mod : (signOf g₁ i : ZMod 2) = 1 := by
      rcases signOf_eq_one_or_neg_one hda₁ i with h | h
      · simp [h]
      · rw [h]; decide
    push_cast
    rw [hsign_mod, one_mul, ht₁, ht₂, add_comm]
    exact (zmod2_cast_symmDiff S₁ S₂ _).symm

private lemma isHWForm_inv {m : ℕ} {g : Equiv.Perm (Fin (2 * m + 1) → ℤ)}
    (hg : IsHWForm m g) : IsHWForm m g⁻¹ := by
  rcases hg with ⟨hda, S, hs, ht⟩
  have hda_inv : IsDiagAff g⁻¹ := by
    refine ⟨fun i ↦ signOf g i, fun i ↦ -(signOf g i * transOf g i),
      signOf_eq_one_or_neg_one hda, fun v i ↦ ?_⟩
    have hsq : signOf g i * signOf g i = 1 := by
      rcases signOf_eq_one_or_neg_one hda i with h | h <;> simp [h]
    have hv : g (g⁻¹ v) i = v i := congrFun (g.apply_symm_apply v) i
    rw [diagAff_apply hda] at hv
    calc
      g⁻¹ v i = signOf g i * (signOf g i * g⁻¹ v i) := by rw [← mul_assoc, hsq, one_mul]
      _ = signOf g i * (v i - transOf g i) := by congr 1; omega
      _ = signOf g i * v i + -(signOf g i * transOf g i) := by ring
  refine ⟨hda_inv, S, ?_, ?_⟩
  · intro i
    have h1 := diagAff_mul_sign hda hda_inv i
    rw [mul_inv_cancel] at h1
    have h1' : signOf (1 : Equiv.Perm (Fin (2 * m + 1) → ℤ)) i = 1 := by simp [signOf]
    rw [h1'] at h1
    have hsq : signOf g i * signOf g i = 1 := by
      rcases signOf_eq_one_or_neg_one hda i with h | h <;> simp [h]
    have heq : signOf g⁻¹ i = signOf g i := by
      calc
        signOf g⁻¹ i = (signOf g i * signOf g i) * signOf g⁻¹ i := by rw [hsq, one_mul]
        _ = signOf g i * (signOf g i * signOf g⁻¹ i) := by rw [mul_assoc]
        _ = signOf g i * 1 := by rw [← h1]
        _ = signOf g i := mul_one _
    rw [heq, hs]
  · intro i
    have h1 := diagAff_mul_trans hda hda_inv i
    rw [mul_inv_cancel] at h1
    have h0 : transOf (1 : Equiv.Perm (Fin (2 * m + 1) → ℤ)) i = 0 := rfl
    rw [h0] at h1
    have hsign_mod : (signOf g i : ZMod 2) = 1 := by
      rcases signOf_eq_one_or_neg_one hda i with h | h
      · simp [h]
      · rw [h]; decide
    have hsum : ((signOf g i * transOf g⁻¹ i + transOf g i : ℤ) : ZMod 2) = 0 := by
      rw [← h1]; rfl
    push_cast at hsum
    rw [hsign_mod, one_mul] at hsum
    have heq : (transOf g⁻¹ i : ZMod 2) = (transOf g i : ZMod 2) := by
      have hchar : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
      exact hchar _ _ hsum
    rw [heq, ht]

/-- Every element of `HantzscheWendt m` satisfies `IsHWForm m`. -/
lemma isHWForm_of_mem {m : ℕ} {g : Equiv.Perm (Fin (2 * m + 1) → ℤ)}
    (hg : g ∈ HantzscheWendt m) : IsHWForm m g := by
  refine Subgroup.closure_induction ?_ (isHWForm_one m) (fun _ _ _ _ h₁ h₂ ↦ isHWForm_mul h₁ h₂)
    (fun _ _ h ↦ isHWForm_inv h) hg
  rintro x (⟨k, rfl⟩ | ⟨j, rfl⟩)
  · exact isHWForm_hwGen m k
  · exact isHWForm_hwTrans m j

/-- Evaluating `targetMod2 m S` at `k.castSucc` when `k = S.min' hS` yields `1`. -/
lemma targetMod2_min {m : ℕ} {S : Finset (Fin (2 * m))} (hS : S.Nonempty) :
    targetMod2 m S (S.min' hS).castSucc = 1 := by
  let k₀ := S.min' hS
  have hfilt : (S.filter fun k : Fin (2 * m) ↦ k.castSucc = k₀.castSucc ∨ k.succ = k₀.castSucc) =
      {k₀} := by
    ext k
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hkS, h1 | h2⟩
      · exact Fin.castSucc_injective _ h1
      · exfalso
        have hle : k₀ ≤ k := min'_le S k hkS
        have hval : k.val + 1 = k₀.val := congrArg Fin.val h2
        have : k₀.val ≤ k.val := hle
        omega
    · rintro rfl
      exact ⟨min'_mem S hS, Or.inl rfl⟩
  rw [targetMod2, hfilt, card_singleton, Nat.cast_one]

/-- Evaluating `targetMod2 m S` at `k.succ` when `k = S.max' hS` yields `1`. -/
lemma targetMod2_max {m : ℕ} {S : Finset (Fin (2 * m))} (hS : S.Nonempty) :
    targetMod2 m S (S.max' hS).succ = 1 := by
  let k₁ := S.max' hS
  have hfilt : (S.filter fun k : Fin (2 * m) ↦ k.castSucc = k₁.succ ∨ k.succ = k₁.succ) =
      {k₁} := by
    ext k
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hkS, h1 | h2⟩
      · exfalso
        have hle : k ≤ k₁ := le_max' S k hkS
        have hval : k.val = k₁.val + 1 := congrArg Fin.val h1
        have : k.val ≤ k₁.val := hle
        omega
      · exact Fin.succ_injective _ h2
    · rintro rfl
      exact ⟨max'_mem S hS, Or.inr rfl⟩
  rw [targetMod2, hfilt, card_singleton, Nat.cast_one]

/-- Evaluating `targetSign m S` at `k₀.castSucc` (`k₀ ∈ S`) yields `(-1) ^ (S.card - 1)`. -/
lemma targetSign_mem_castSucc {m : ℕ} {S : Finset (Fin (2 * m))} {k₀ : Fin (2 * m)}
    (hk₀ : k₀ ∈ S) :
    targetSign m S k₀.castSucc = (-1 : ℤ) ^ (S.card - 1) := by
  have hfilt : (S.filter fun k : Fin (2 * m) ↦ k.castSucc ≠ k₀.castSucc) = S.erase k₀ := by
    ext k
    simp [Fin.castSucc_inj, and_comm]
  rw [targetSign, hfilt, card_erase_of_mem hk₀]

/-- Evaluating `targetSign m S` at `i` when no `k ∈ S` has `k.castSucc = i` yields
`(-1) ^ S.card`. -/
lemma targetSign_not_mem {m : ℕ} {S : Finset (Fin (2 * m))} {i : Fin (2 * m + 1)}
    (hi : ∀ k ∈ S, k.castSucc ≠ i) :
    targetSign m S i = (-1 : ℤ) ^ S.card := by
  have hfilt : (S.filter fun k : Fin (2 * m) ↦ k.castSucc ≠ i) = S :=
    filter_true_of_mem hi
  rw [targetSign, hfilt]

/-- If `g` is diagonal affine and fixes the sign (`signOf g i = 1`) on coordinate `i`, then
`transOf (g ^ n) i = n * transOf g i`. -/
lemma pow_trans_of_sign_one {n d : ℕ} {g : Equiv.Perm (Fin d → ℤ)}
    (hg : IsDiagAff g) {i : Fin d} (hsign : signOf g i = 1) :
    transOf (g ^ n) i = (n : ℤ) * transOf g i := by
  have hda_pow : ∀ k : ℕ, IsDiagAff (g ^ k) ∧ signOf (g ^ k) i = 1 ∧
      transOf (g ^ k) i = (k : ℤ) * transOf g i := by
    intro k
    induction k with
    | zero =>
      refine ⟨⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ Or.inl rfl, fun v j ↦ by simp⟩,
        by simp [signOf], by simp [transOf]⟩
    | succ k ih =>
      obtain ⟨hda_k, hs_k, ht_k⟩ := ih
      have hda_s : IsDiagAff (g ^ k * g) := by
        refine ⟨fun j ↦ signOf (g ^ k) j * signOf g j,
          fun j ↦ signOf (g ^ k) j * transOf g j + transOf (g ^ k) j, ?_, ?_⟩
        · intro j
          rcases signOf_eq_one_or_neg_one hda_k j with h | h <;>
            rcases signOf_eq_one_or_neg_one hg j with h' | h' <;> simp [h, h']
        · intro v j
          change (g ^ k) (g v) j = _
          rw [diagAff_apply hda_k, diagAff_apply hg]
          ring
      rw [pow_succ]
      refine ⟨hda_s, ?_, ?_⟩
      · rw [diagAff_mul_sign hda_k hg, hs_k, hsign, mul_one]
      · rw [diagAff_mul_trans hda_k hg, hs_k, ht_k, one_mul]
        push_cast; ring
  exact (hda_pow n).2.2

/-- Unique recovery of `S` from `targetMod2 m S`: two subsets with identical mod-2 translation
vectors are equal. -/
lemma targetMod2_injective (m : ℕ) {S T : Finset (Fin (2 * m))}
    (h : ∀ i, targetMod2 m S i = targetMod2 m T i) : S = T := by
  by_contra hne
  have hsd : (symmDiff S T).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hemp
    exact hne (symmDiff_eq_bot.mp hemp)
  have hzero : ∀ i, targetMod2 m (symmDiff S T) i = 0 := by
    intro i
    unfold targetMod2
    rw [zmod2_cast_symmDiff]
    change targetMod2 m S i + targetMod2 m T i = 0
    rw [h i]
    have hself : ∀ x : ZMod 2, x + x = 0 := by decide
    exact hself _
  have h1 := targetMod2_min hsd
  rw [hzero] at h1
  exact absurd h1 (by decide)

/-- The unique generator-parity subset `S(g) ⊆ Fin (2 * m)` associated to `g ∈ HantzscheWendt m`. -/
noncomputable def subsetOf {m : ℕ} (g : HantzscheWendt m) : Finset (Fin (2 * m)) :=
  (isHWForm_of_mem g.2).2.choose

lemma signOf_eq_targetSign {m : ℕ} (g : HantzscheWendt m) (i : Fin (2 * m + 1)) :
    signOf g.1 i = targetSign m (subsetOf g) i :=
  (isHWForm_of_mem g.2).2.choose_spec.1 i

lemma transOf_mod2_eq_targetMod2 {m : ℕ} (g : HantzscheWendt m) (i : Fin (2 * m + 1)) :
    (transOf g.1 i : ZMod 2) = targetMod2 m (subsetOf g) i :=
  (isHWForm_of_mem g.2).2.choose_spec.2 i

lemma subsetOf_mul {m : ℕ} (g₁ g₂ : HantzscheWendt m) :
    subsetOf (g₁ * g₂) = symmDiff (subsetOf g₁) (subsetOf g₂) := by
  apply targetMod2_injective m
  intro i
  rw [← transOf_mod2_eq_targetMod2 (g₁ * g₂) i]
  have hda₁ := (isHWForm_of_mem g₁.2).1
  have hda₂ := (isHWForm_of_mem g₂.2).1
  change (transOf (g₁.1 * g₂.1) i : ZMod 2) = _
  rw [diagAff_mul_trans hda₁ hda₂]
  have hsign_mod : (signOf g₁.1 i : ZMod 2) = 1 := by
    rcases signOf_eq_one_or_neg_one hda₁ i with h | h
    · simp [h]
    · rw [h]; decide
  push_cast
  rw [hsign_mod, one_mul, transOf_mod2_eq_targetMod2 g₁, transOf_mod2_eq_targetMod2 g₂, add_comm]
  exact (zmod2_cast_symmDiff (subsetOf g₁) (subsetOf g₂) _).symm

lemma subsetOf_one (m : ℕ) : subsetOf (1 : HantzscheWendt m) = ∅ := by
  apply targetMod2_injective m
  intro i
  rw [← transOf_mod2_eq_targetMod2 1 i]
  simp [transOf, targetMod2]

lemma subsetOf_inv {m : ℕ} (g : HantzscheWendt m) : subsetOf g⁻¹ = subsetOf g := by
  have h := subsetOf_mul g g⁻¹
  rw [mul_inv_cancel, subsetOf_one] at h
  exact (symmDiff_eq_bot.mp h.symm).symm

end HW

/-! ### Torsion-freeness of `HantzscheWendt m` -/

open HW

/-- Every odd-dimensional generalized Hantzsche–Wendt group `G_{2m+1}` (`m ≥ 1`) is torsion-free. -/
theorem hantzscheWendt_torsionFree (m : ℕ) (_hm : 1 ≤ m) :
    IsMulTorsionFree (HantzscheWendt m) where
  eq_of_pow_eq_pow_of_commute {n} hn {a b} hab hpow := by
    let g : HantzscheWendt m := a * b⁻¹
    have hgn : g ^ n = 1 := by
      rw [hab.inv_right.mul_pow, hpow, inv_pow, mul_inv_cancel]
    have hg1 : g = 1 := by
      have hda := (isHWForm_of_mem g.2).1
      let S := subsetOf g
      by_cases hSne : S.Nonempty
      · exfalso
        by_cases hodd : S.card % 2 = 1
        · let i := (S.min' hSne).castSucc
          have hsign : signOf g.1 i = 1 := by
            rw [signOf_eq_targetSign g i, targetSign_mem_castSucc (min'_mem S hSne)]
            have heven : Even (S.card - 1) := by rw [Nat.even_iff]; omega
            exact heven.neg_one_pow
          have hmod1 : (transOf g.1 i : ZMod 2) = 1 := by
            rw [transOf_mod2_eq_targetMod2 g i]
            exact targetMod2_min hSne
          have ht0 : transOf (g.1 ^ n) i = 0 := by
            have h1 : g.1 ^ n = 1 := by simpa [Subgroup.coe_pow] using congrArg Subtype.val hgn
            rw [h1]; rfl
          rw [pow_trans_of_sign_one hda hsign] at ht0
          have hti : transOf g.1 i = 0 :=
            (mul_eq_zero.mp ht0).resolve_left (Int.natCast_ne_zero.mpr hn)
          rw [hti] at hmod1
          exact absurd hmod1 (by decide)
        · let i := (S.max' hSne).succ
          have hsign : signOf g.1 i = 1 := by
            rw [signOf_eq_targetSign g i, targetSign_not_mem]
            · have heven : Even S.card := by rw [Nat.even_iff]; omega
              exact heven.neg_one_pow
            · intro k hk heq
              have hle : k ≤ S.max' hSne := le_max' S k hk
              have hval : k.val = (S.max' hSne).val + 1 := congrArg Fin.val heq
              have : k.val ≤ (S.max' hSne).val := hle
              omega
          have hmod1 : (transOf g.1 i : ZMod 2) = 1 := by
            rw [transOf_mod2_eq_targetMod2 g i]
            exact targetMod2_max hSne
          have ht0 : transOf (g.1 ^ n) i = 0 := by
            have h1 : g.1 ^ n = 1 := by simpa [Subgroup.coe_pow] using congrArg Subtype.val hgn
            rw [h1]; rfl
          rw [pow_trans_of_sign_one hda hsign] at ht0
          have hti : transOf g.1 i = 0 :=
            (mul_eq_zero.mp ht0).resolve_left (Int.natCast_ne_zero.mpr hn)
          rw [hti] at hmod1
          exact absurd hmod1 (by decide)
      · have hSempty : S = ∅ := not_nonempty_iff_eq_empty.mp hSne
        apply Subtype.ext
        apply Equiv.ext
        intro v
        funext i
        have hsign : signOf g.1 i = 1 := by
          rw [signOf_eq_targetSign g i]
          change targetSign m S i = 1
          rw [hSempty]
          simp [targetSign]
        have ht0 : transOf (g.1 ^ n) i = 0 := by
          have h1 : g.1 ^ n = 1 := by simpa [Subgroup.coe_pow] using congrArg Subtype.val hgn
          rw [h1]; rfl
        rw [pow_trans_of_sign_one hda hsign] at ht0
        have hti : transOf g.1 i = 0 :=
          (mul_eq_zero.mp ht0).resolve_left (Int.natCast_ne_zero.mpr hn)
        rw [diagAff_apply hda, hsign, hti]
        simp
    exact mul_inv_eq_one.mp hg1

/-! ### Embedding `PromislowGroup →* HantzscheWendt m` -/

private lemma hwGen_zero_apply (m : ℕ) (hm : 1 ≤ m) (v : Fin (2 * m + 1) → ℤ)
    (i : Fin (2 * m + 1)) :
    hwGen m ⟨0, by omega⟩ v i =
      if i.val = 0 then v i + 1 else if i.val = 1 then -v i + 1 else -v i := by
  simp only [hwGen, Equiv.coe_fn_mk, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]

private lemma hwGen_zero_inv_apply (m : ℕ) (hm : 1 ≤ m) (v : Fin (2 * m + 1) → ℤ)
    (i : Fin (2 * m + 1)) :
    (hwGen m ⟨0, by omega⟩)⁻¹ v i =
      if i.val = 0 then v i - 1 else if i.val = 1 then 1 - v i else -v i := by
  simp only [hwGen, Equiv.Perm.inv_def, Equiv.coe_fn_symm_mk, Fin.ext_iff, Fin.val_castSucc,
    Fin.val_succ]

private lemma hwGen_one_apply (m : ℕ) (hm : 1 ≤ m) (v : Fin (2 * m + 1) → ℤ)
    (i : Fin (2 * m + 1)) :
    hwGen m ⟨1, by omega⟩ v i =
      if i.val = 1 then v i + 1 else if i.val = 2 then -v i + 1 else -v i := by
  simp only [hwGen, Equiv.coe_fn_mk, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]

private lemma hwGen_one_inv_apply (m : ℕ) (hm : 1 ≤ m) (v : Fin (2 * m + 1) → ℤ)
    (i : Fin (2 * m + 1)) :
    (hwGen m ⟨1, by omega⟩)⁻¹ v i =
      if i.val = 1 then v i - 1 else if i.val = 2 then 1 - v i else -v i := by
  simp only [hwGen, Equiv.Perm.inv_def, Equiv.coe_fn_symm_mk, Fin.ext_iff, Fin.val_castSucc,
    Fin.val_succ]

private def hwGen0 (m : ℕ) (hm : 1 ≤ m) : HantzscheWendt m :=
  ⟨hwGen m ⟨0, by omega⟩, Subgroup.subset_closure (Or.inl ⟨⟨0, by omega⟩, rfl⟩)⟩

private def hwGen1 (m : ℕ) (hm : 1 ≤ m) : HantzscheWendt m :=
  ⟨hwGen m ⟨1, by omega⟩, Subgroup.subset_closure (Or.inl ⟨⟨1, by omega⟩, rfl⟩)⟩

private lemma promislowToHW_rels (m : ℕ) (hm : 1 ≤ m) :
    ∀ r ∈ promislowRels,
      FreeGroup.lift (fun b : Bool ↦ if b then hwGen1 m hm else hwGen0 m hm) r = 1 := by
  intro r hr
  rcases hr with rfl | rfl
  · apply Subtype.ext
    apply Equiv.ext
    intro v
    funext i
    change hwGen m ⟨0, by omega⟩ (hwGen m ⟨1, by omega⟩ (hwGen m ⟨1, by omega⟩
      ((hwGen m ⟨0, by omega⟩)⁻¹ (hwGen m ⟨1, by omega⟩ (hwGen m ⟨1, by omega⟩ v))))) i = v i
    simp only [hwGen_zero_apply m hm, hwGen_zero_inv_apply m hm, hwGen_one_apply m hm]
    by_cases hi0 : i.val = 0
    · simp [hi0]
    · by_cases hi1 : i.val = 1
      · simp [hi1]
      · by_cases hi2 : i.val = 2
        · simp [hi2]
        · simp [hi0, hi1, hi2]
  · apply Subtype.ext
    apply Equiv.ext
    intro v
    funext i
    change hwGen m ⟨1, by omega⟩ (hwGen m ⟨0, by omega⟩ (hwGen m ⟨0, by omega⟩
      ((hwGen m ⟨1, by omega⟩)⁻¹ (hwGen m ⟨0, by omega⟩ (hwGen m ⟨0, by omega⟩ v))))) i = v i
    simp only [hwGen_zero_apply m hm, hwGen_one_apply m hm, hwGen_one_inv_apply m hm]
    by_cases hi0 : i.val = 0
    · simp [hi0]
    · by_cases hi1 : i.val = 1
      · simp [hi1]
      · by_cases hi2 : i.val = 2
        · simp [hi2]
        · simp [hi0, hi1, hi2]

/-- Embedding `PromislowGroup →* HantzscheWendt m` sending `a ↦ hwGen m 0`, `b ↦ hwGen m 1`. -/
private def promislowToHW (m : ℕ) (hm : 1 ≤ m) : PromislowGroup →* HantzscheWendt m :=
  PresentedGroup.toGroup (promislowToHW_rels m hm)

private lemma promislowToHW_false (m : ℕ) (hm : 1 ≤ m) :
    promislowToHW m hm (PresentedGroup.of false) = hwGen0 m hm := by
  simp [promislowToHW]

private lemma promislowToHW_true (m : ℕ) (hm : 1 ≤ m) :
    promislowToHW m hm (PresentedGroup.of true) = hwGen1 m hm := by
  simp [promislowToHW]

/-- Faithful permutation action of `Aff3` on `Fin 3 → ℤ`. -/
def aff3ToPerm : Aff3 →* Equiv.Perm (Fin 3 → ℤ) where
  toFun g :=
    { toFun := fun v j ↦
        match j with
        | ⟨0, _⟩ => Aff3.sx g.s * v 0 + g.x
        | ⟨1, _⟩ => Aff3.sy g.s * v 1 + g.y
        | ⟨2, _⟩ => Aff3.sz g.s * v 2 + g.z
      invFun := fun v j ↦
        match j with
        | ⟨0, _⟩ => Aff3.sx g.s * (v 0 - g.x)
        | ⟨1, _⟩ => Aff3.sy g.s * (v 1 - g.y)
        | ⟨2, _⟩ => Aff3.sz g.s * (v 2 - g.z)
      left_inv := fun v ↦ by
        have hx : Aff3.sx g.s * Aff3.sx g.s = 1 := by
          have h : ∀ s : Fin 4, Aff3.sx s * Aff3.sx s = 1 := by decide
          exact h g.s
        have hy : Aff3.sy g.s * Aff3.sy g.s = 1 := by
          have h : ∀ s : Fin 4, Aff3.sy s * Aff3.sy s = 1 := by decide
          exact h g.s
        have hz : Aff3.sz g.s * Aff3.sz g.s = 1 := by
          have h : ∀ s : Fin 4, Aff3.sz s * Aff3.sz s = 1 := by decide
          exact h g.s
        funext j; fin_cases j
        · dsimp only
          calc Aff3.sx g.s * (Aff3.sx g.s * v 0 + g.x - g.x)
              = (Aff3.sx g.s * Aff3.sx g.s) * v 0 := by ring
            _ = v 0 := by rw [hx, one_mul]
        · dsimp only
          calc Aff3.sy g.s * (Aff3.sy g.s * v 1 + g.y - g.y)
              = (Aff3.sy g.s * Aff3.sy g.s) * v 1 := by ring
            _ = v 1 := by rw [hy, one_mul]
        · dsimp only
          calc Aff3.sz g.s * (Aff3.sz g.s * v 2 + g.z - g.z)
              = (Aff3.sz g.s * Aff3.sz g.s) * v 2 := by ring
            _ = v 2 := by rw [hz, one_mul]
      right_inv := fun v ↦ by
        have hx : Aff3.sx g.s * Aff3.sx g.s = 1 := by
          have h : ∀ s : Fin 4, Aff3.sx s * Aff3.sx s = 1 := by decide
          exact h g.s
        have hy : Aff3.sy g.s * Aff3.sy g.s = 1 := by
          have h : ∀ s : Fin 4, Aff3.sy s * Aff3.sy s = 1 := by decide
          exact h g.s
        have hz : Aff3.sz g.s * Aff3.sz g.s = 1 := by
          have h : ∀ s : Fin 4, Aff3.sz s * Aff3.sz s = 1 := by decide
          exact h g.s
        funext j; fin_cases j
        · dsimp only
          calc Aff3.sx g.s * (Aff3.sx g.s * (v 0 - g.x)) + g.x
              = (Aff3.sx g.s * Aff3.sx g.s) * (v 0 - g.x) + g.x := by ring
            _ = v 0 := by rw [hx, one_mul]; ring
        · dsimp only
          calc Aff3.sy g.s * (Aff3.sy g.s * (v 1 - g.y)) + g.y
              = (Aff3.sy g.s * Aff3.sy g.s) * (v 1 - g.y) + g.y := by ring
            _ = v 1 := by rw [hy, one_mul]; ring
        · dsimp only
          calc Aff3.sz g.s * (Aff3.sz g.s * (v 2 - g.z)) + g.z
              = (Aff3.sz g.s * Aff3.sz g.s) * (v 2 - g.z) + g.z := by ring
            _ = v 2 := by rw [hz, one_mul]; ring }
  map_one' := by
    apply Equiv.ext; intro v; funext j
    fin_cases j <;> simp [Aff3.sx, Aff3.sy, Aff3.sz]
  map_mul' g₁ g₂ := by
    have hsx : Aff3.sx (Aff3.xor4 g₁.s g₂.s) = Aff3.sx g₁.s * Aff3.sx g₂.s := by
      have h : ∀ a b : Fin 4, Aff3.sx (Aff3.xor4 a b) = Aff3.sx a * Aff3.sx b := by decide
      exact h g₁.s g₂.s
    have hsy : Aff3.sy (Aff3.xor4 g₁.s g₂.s) = Aff3.sy g₁.s * Aff3.sy g₂.s := by
      have h : ∀ a b : Fin 4, Aff3.sy (Aff3.xor4 a b) = Aff3.sy a * Aff3.sy b := by decide
      exact h g₁.s g₂.s
    have hsz : Aff3.sz (Aff3.xor4 g₁.s g₂.s) = Aff3.sz g₁.s * Aff3.sz g₂.s := by
      have h : ∀ a b : Fin 4, Aff3.sz (Aff3.xor4 a b) = Aff3.sz a * Aff3.sz b := by decide
      exact h g₁.s g₂.s
    apply Equiv.ext; intro v; funext j
    fin_cases j
    · change Aff3.sx (g₁ * g₂).s * v 0 + (g₁ * g₂).x =
        Aff3.sx g₁.s * (Aff3.sx g₂.s * v 0 + g₂.x) + g₁.x
      rw [Aff3.mul_s, Aff3.mul_x, hsx]; ring
    · change Aff3.sy (g₁ * g₂).s * v 1 + (g₁ * g₂).y =
        Aff3.sy g₁.s * (Aff3.sy g₂.s * v 1 + g₂.y) + g₁.y
      rw [Aff3.mul_s, Aff3.mul_y, hsy]; ring
    · change Aff3.sz (g₁ * g₂).s * v 2 + (g₁ * g₂).z =
        Aff3.sz g₁.s * (Aff3.sz g₂.s * v 2 + g₂.z) + g₁.z
      rw [Aff3.mul_s, Aff3.mul_z, hsz]; ring

lemma aff3ToPerm_injective : Function.Injective aff3ToPerm := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have h0 := congrFun (Equiv.ext_iff.mp hg 0)
  have h1 := congrFun (Equiv.ext_iff.mp hg (fun _ ↦ 1))
  have hx : g.x = 0 := by simpa [aff3ToPerm] using h0 0
  have hy : g.y = 0 := by simpa [aff3ToPerm] using h0 1
  have hz : g.z = 0 := by simpa [aff3ToPerm] using h0 2
  have hsx : Aff3.sx g.s = 1 := by simpa [aff3ToPerm, hx] using h1 0
  have hsy : Aff3.sy g.s = 1 := by simpa [aff3ToPerm, hy] using h1 1
  have hsz : Aff3.sz g.s = 1 := by simpa [aff3ToPerm, hz] using h1 2
  have hs0 : g.s = 0 := by
    have haux : ∀ s : Fin 4, Aff3.sx s = 1 → Aff3.sy s = 1 → Aff3.sz s = 1 → s = 0 := by decide
    exact haux g.s hsx hsy hsz
  exact Aff3.ext hs0 hx hy hz

/-- Projection of `HantzscheWendt m` onto its first three diagonal-affine coordinates. -/
private def hwProj3 (m : ℕ) (hm : 1 ≤ m) : HantzscheWendt m →* Equiv.Perm (Fin 3 → ℤ) where
  toFun g :=
    let i0 : Fin (2 * m + 1) := ⟨0, by omega⟩
    let i1 : Fin (2 * m + 1) := ⟨1, by omega⟩
    let i2 : Fin (2 * m + 1) := ⟨2, by omega⟩
    { toFun := fun v j ↦
        match j with
        | ⟨0, _⟩ => signOf g.1 i0 * v 0 + transOf g.1 i0
        | ⟨1, _⟩ => signOf g.1 i1 * v 1 + transOf g.1 i1
        | ⟨2, _⟩ => signOf g.1 i2 * v 2 + transOf g.1 i2
      invFun := fun v j ↦
        match j with
        | ⟨0, _⟩ => signOf g.1 i0 * (v 0 - transOf g.1 i0)
        | ⟨1, _⟩ => signOf g.1 i1 * (v 1 - transOf g.1 i1)
        | ⟨2, _⟩ => signOf g.1 i2 * (v 2 - transOf g.1 i2)
      left_inv := fun v ↦ by
        have hsq : ∀ i, signOf g.1 i * signOf g.1 i = 1 := fun i ↦ by
          rcases signOf_eq_one_or_neg_one (isHWForm_of_mem g.2).1 i with h | h <;> simp [h]
        funext j; fin_cases j
        · dsimp only
          calc signOf g.1 i0 * (signOf g.1 i0 * v 0 + transOf g.1 i0 - transOf g.1 i0)
              = (signOf g.1 i0 * signOf g.1 i0) * v 0 := by ring
            _ = v 0 := by rw [hsq i0, one_mul]
        · dsimp only
          calc signOf g.1 i1 * (signOf g.1 i1 * v 1 + transOf g.1 i1 - transOf g.1 i1)
              = (signOf g.1 i1 * signOf g.1 i1) * v 1 := by ring
            _ = v 1 := by rw [hsq i1, one_mul]
        · dsimp only
          calc signOf g.1 i2 * (signOf g.1 i2 * v 2 + transOf g.1 i2 - transOf g.1 i2)
              = (signOf g.1 i2 * signOf g.1 i2) * v 2 := by ring
            _ = v 2 := by rw [hsq i2, one_mul]
      right_inv := fun v ↦ by
        have hsq : ∀ i, signOf g.1 i * signOf g.1 i = 1 := fun i ↦ by
          rcases signOf_eq_one_or_neg_one (isHWForm_of_mem g.2).1 i with h | h <;> simp [h]
        funext j; fin_cases j
        · dsimp only
          calc signOf g.1 i0 * (signOf g.1 i0 * (v 0 - transOf g.1 i0)) + transOf g.1 i0
              = (signOf g.1 i0 * signOf g.1 i0) * (v 0 - transOf g.1 i0) +
                  transOf g.1 i0 := by ring
            _ = v 0 := by rw [hsq i0, one_mul]; ring
        · dsimp only
          calc signOf g.1 i1 * (signOf g.1 i1 * (v 1 - transOf g.1 i1)) + transOf g.1 i1
              = (signOf g.1 i1 * signOf g.1 i1) * (v 1 - transOf g.1 i1) +
                  transOf g.1 i1 := by ring
            _ = v 1 := by rw [hsq i1, one_mul]; ring
        · dsimp only
          calc signOf g.1 i2 * (signOf g.1 i2 * (v 2 - transOf g.1 i2)) + transOf g.1 i2
              = (signOf g.1 i2 * signOf g.1 i2) * (v 2 - transOf g.1 i2) +
                  transOf g.1 i2 := by ring
            _ = v 2 := by rw [hsq i2, one_mul]; ring }
  map_one' := by
    apply Equiv.ext; intro v; funext j; fin_cases j <;> simp [signOf, transOf]
  map_mul' g₁ g₂ := by
    have h₁ := (isHWForm_of_mem g₁.2).1
    have h₂ := (isHWForm_of_mem g₂.2).1
    let i0 : Fin (2 * m + 1) := ⟨0, by omega⟩
    let i1 : Fin (2 * m + 1) := ⟨1, by omega⟩
    let i2 : Fin (2 * m + 1) := ⟨2, by omega⟩
    apply Equiv.ext; intro v; funext j
    fin_cases j
    · change signOf (g₁.1 * g₂.1) i0 * v 0 + transOf (g₁.1 * g₂.1) i0 =
        signOf g₁.1 i0 * (signOf g₂.1 i0 * v 0 + transOf g₂.1 i0) + transOf g₁.1 i0
      rw [diagAff_mul_sign h₁ h₂, diagAff_mul_trans h₁ h₂]; ring
    · change signOf (g₁.1 * g₂.1) i1 * v 1 + transOf (g₁.1 * g₂.1) i1 =
        signOf g₁.1 i1 * (signOf g₂.1 i1 * v 1 + transOf g₂.1 i1) + transOf g₁.1 i1
      rw [diagAff_mul_sign h₁ h₂, diagAff_mul_trans h₁ h₂]; ring
    · change signOf (g₁.1 * g₂.1) i2 * v 2 + transOf (g₁.1 * g₂.1) i2 =
        signOf g₁.1 i2 * (signOf g₂.1 i2 * v 2 + transOf g₂.1 i2) + transOf g₁.1 i2
      rw [diagAff_mul_sign h₁ h₂, diagAff_mul_trans h₁ h₂]; ring

private lemma hwProj3_hwGen0 (m : ℕ) (hm : 1 ≤ m) :
    hwProj3 m hm (hwGen0 m hm) = aff3ToPerm Aff3.genA := by
  apply Equiv.ext; intro v; funext j
  fin_cases j
  · change signOf (hwGen m ⟨0, by omega⟩) ⟨0, by omega⟩ * v 0 +
      transOf (hwGen m ⟨0, by omega⟩) ⟨0, by omega⟩ =
      Aff3.sx Aff3.genA.s * v 0 + Aff3.genA.x
    simp only [signOf, transOf, hwGen_zero_apply m hm, Pi.zero_apply, Aff3.genA, Aff3.sx]
    norm_num
  · change signOf (hwGen m ⟨0, by omega⟩) ⟨1, by omega⟩ * v 1 +
      transOf (hwGen m ⟨0, by omega⟩) ⟨1, by omega⟩ =
      Aff3.sy Aff3.genA.s * v 1 + Aff3.genA.y
    simp only [signOf, transOf, hwGen_zero_apply m hm, Pi.zero_apply, Aff3.genA, Aff3.sy]
    norm_num
  · change signOf (hwGen m ⟨0, by omega⟩) ⟨2, by omega⟩ * v 2 +
      transOf (hwGen m ⟨0, by omega⟩) ⟨2, by omega⟩ =
      Aff3.sz Aff3.genA.s * v 2 + Aff3.genA.z
    simp only [signOf, transOf, hwGen_zero_apply m hm, Pi.zero_apply, Aff3.genA, Aff3.sz]
    norm_num

private lemma hwProj3_hwGen1 (m : ℕ) (hm : 1 ≤ m) :
    hwProj3 m hm (hwGen1 m hm) = aff3ToPerm Aff3.genB := by
  apply Equiv.ext; intro v; funext j
  fin_cases j
  · change signOf (hwGen m ⟨1, by omega⟩) ⟨0, by omega⟩ * v 0 +
      transOf (hwGen m ⟨1, by omega⟩) ⟨0, by omega⟩ =
      Aff3.sx Aff3.genB.s * v 0 + Aff3.genB.x
    simp only [signOf, transOf, hwGen_one_apply m hm, Pi.zero_apply, Aff3.genB, Aff3.sx]
    norm_num
  · change signOf (hwGen m ⟨1, by omega⟩) ⟨1, by omega⟩ * v 1 +
      transOf (hwGen m ⟨1, by omega⟩) ⟨1, by omega⟩ =
      Aff3.sy Aff3.genB.s * v 1 + Aff3.genB.y
    simp only [signOf, transOf, hwGen_one_apply m hm, Pi.zero_apply, Aff3.genB, Aff3.sy]
    norm_num
  · change signOf (hwGen m ⟨1, by omega⟩) ⟨2, by omega⟩ * v 2 +
      transOf (hwGen m ⟨1, by omega⟩) ⟨2, by omega⟩ =
      Aff3.sz Aff3.genB.s * v 2 + Aff3.genB.z
    simp only [signOf, transOf, hwGen_one_apply m hm, Pi.zero_apply, Aff3.genB, Aff3.sz]
    norm_num

private lemma promislowToHW_injective (m : ℕ) (hm : 1 ≤ m) :
    Function.Injective (promislowToHW m hm) := by
  have hgen : ∀ b : Bool,
      hwProj3 m hm (promislowToHW m hm (PresentedGroup.of b)) =
        aff3ToPerm (promislowToAff (PresentedGroup.of b)) := by
    intro b
    cases b
    · rw [promislowToHW_false, hwProj3_hwGen0]
      exact congrArg aff3ToPerm promislowToAff_pA.symm
    · rw [promislowToHW_true, hwProj3_hwGen1]
      exact congrArg aff3ToPerm promislowToAff_pB.symm
  have hcomp : ∀ g : PromislowGroup,
      hwProj3 m hm (promislowToHW m hm g) = aff3ToPerm (promislowToAff g) := by
    intro g
    induction g using QuotientGroup.induction_on with
    | H w =>
      induction w using FreeGroup.induction_on with
      | one =>
        change hwProj3 m hm (promislowToHW m hm 1) = aff3ToPerm (promislowToAff 1)
        simp only [map_one]
      | of b => exact hgen b
      | inv_of b =>
        change hwProj3 m hm (promislowToHW m hm (PresentedGroup.of b)⁻¹) =
          aff3ToPerm (promislowToAff (PresentedGroup.of b)⁻¹)
        rw [map_inv, map_inv, map_inv, map_inv, hgen b]
      | mul w₁ w₂ ih₁ ih₂ =>
        let g₁ : PromislowGroup := QuotientGroup.mk w₁
        let g₂ : PromislowGroup := QuotientGroup.mk w₂
        change hwProj3 m hm (promislowToHW m hm (g₁ * g₂)) =
          aff3ToPerm (promislowToAff (g₁ * g₂))
        rw [map_mul, map_mul, map_mul, map_mul, ih₁, ih₂]
  intro g₁ g₂ h
  apply promislowToAff_injective
  apply aff3ToPerm_injective
  rw [← hcomp g₁, ← hcomp g₂, h]

/-! ### Index-2 diffuse subgroup of `HantzscheWendt m` -/

/-- **Exact capacity of all odd-dimensional Hantzsche–Wendt groups**: for every `m ≥ 1`,
`collisionCapacity (HantzscheWendt m) = 2`, refuting `κ(G) = |holonomy|`. -/
theorem collisionCapacity_hantzscheWendt (m : ℕ) (hm : 1 ≤ m) :
    collisionCapacity (HantzscheWendt m) = 2 := by
  refine le_antisymm ?_ ?_
  · -- Upper bound: construct the index-2 coordinate-0 stabilizer `H` and prove `Diffuse H`
    -- via a poly-`ℤ` filtration peeling coordinates `0`, then `2m, 2m - 1, ..., 1`.
    let i0 : Fin (2 * m + 1) := ⟨0, by omega⟩
    let sign0 : HantzscheWendt m →* Multiplicative (ZMod 2) :=
      { toFun := fun g ↦ Multiplicative.ofAdd (if signOf g.1 i0 = 1 then (0 : ZMod 2) else 1)
        map_one' := by simp [signOf]
        map_mul' := fun g₁ g₂ ↦ by
          have h₁ := (isHWForm_of_mem g₁.2).1
          have h₂ := (isHWForm_of_mem g₂.2).1
          change Multiplicative.ofAdd (if signOf (g₁.1 * g₂.1) i0 = 1 then (0 : ZMod 2) else 1) =
            Multiplicative.ofAdd ((if signOf g₁.1 i0 = 1 then (0 : ZMod 2) else 1) +
              (if signOf g₂.1 i0 = 1 then (0 : ZMod 2) else 1))
          rw [diagAff_mul_sign h₁ h₂]
          rcases signOf_eq_one_or_neg_one h₁ i0 with s₁ | s₁ <;>
            rcases signOf_eq_one_or_neg_one h₂ i0 with s₂ | s₂ <;>
            (rw [s₁, s₂]; decide) }
    let H : Subgroup (HantzscheWendt m) := sign0.ker
    have hH_sign : ∀ g : H, signOf g.1.1 i0 = 1 := by
      intro g
      have hg : sign0 g.1 = 1 := g.2
      rcases signOf_eq_one_or_neg_one (isHWForm_of_mem g.1.2).1 i0 with hs | hs
      · exact hs
      · exfalso
        change Multiplicative.ofAdd (if signOf g.1.1 i0 = 1 then (0 : ZMod 2) else 1) =
          Multiplicative.ofAdd (0 : ZMod 2) at hg
        rw [hs] at hg
        exact absurd hg (by decide)
    -- Index of `H` is 2 (`hwGen m 1` has `signOf = -1` on coordinate 0).
    have hH_index : H.index = 2 := by
      let _ : Fintype (Multiplicative (ZMod 2)) := Fintype.ofEquiv (ZMod 2) Multiplicative.ofAdd
      have hsurj : Function.Surjective sign0 := by
        intro q
        obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective q
        fin_cases a
        · exact ⟨1, map_one sign0⟩
        · let g1 : HantzscheWendt m :=
            ⟨hwGen m ⟨1, by omega⟩, Subgroup.subset_closure (Or.inl ⟨⟨1, by omega⟩, rfl⟩)⟩
          refine ⟨g1, ?_⟩
          change Multiplicative.ofAdd (if signOf (hwGen m ⟨1, by omega⟩) i0 = 1 then (0 : ZMod 2)
            else 1) = Multiplicative.ofAdd (1 : ZMod 2)
          have hs : signOf (hwGen m ⟨1, by omega⟩) i0 = -1 := by
            simp [signOf, hwGen, i0, Fin.ext_iff]
          rw [hs]
          rfl
      have hker := Subgroup.index_ker sign0
      rw [MonoidHom.range_eq_top.mpr hsurj] at hker
      change sign0.ker.index = 2
      rw [hker, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card,
        Fintype.card_congr Multiplicative.toAdd, ZMod.card]
    have hH_fin : H.FiniteIndex := ⟨by rw [hH_index]; omega⟩
    -- Coordinate-0 homomorphism `χ₀ : H →* Multiplicative ℤ`.
    let χ₀ : H →* Multiplicative ℤ :=
      { toFun := fun g ↦ Multiplicative.ofAdd (transOf g.1.1 i0)
        map_one' := rfl
        map_mul' := fun g₁ g₂ ↦ by
          have h₁ := (isHWForm_of_mem g₁.1.2).1
          have h₂ := (isHWForm_of_mem g₂.1.2).1
          change Multiplicative.ofAdd (transOf (g₁.1.1 * g₂.1.1) i0) =
            Multiplicative.ofAdd (transOf g₁.1.1 i0 + transOf g₂.1.1 i0)
          rw [diagAff_mul_trans h₁ h₂, hH_sign g₁, one_mul, add_comm] }
    -- Every `g ∈ χ₀.ker` has `Even (subsetOf g).card`.
    have hker0_even : ∀ g : χ₀.ker, Even (subsetOf g.1.1).card := by
      intro g
      have ht0 : transOf g.1.1.1 i0 = 0 := g.2
      have hmod0 : targetMod2 m (subsetOf g.1.1) i0 = 0 := by
        rw [← transOf_mod2_eq_targetMod2 g.1.1 i0, ht0]; rfl
      have h0not : (⟨0, by omega⟩ : Fin (2 * m)) ∉ subsetOf g.1.1 := by
        intro hmem
        have hfilt : ((subsetOf g.1.1).filter fun k : Fin (2 * m) ↦
            k.castSucc = i0 ∨ k.succ = i0) = {⟨0, by omega⟩} := by
          ext k
          simp only [mem_filter, mem_singleton]
          constructor
          · rintro ⟨_, h1 | h2⟩
            · exact Fin.ext (by have := congrArg Fin.val h1; simpa [i0] using this)
            · exfalso; have := congrArg Fin.val h2; dsimp [i0] at this; omega
          · rintro rfl
            exact ⟨hmem, Or.inl (Fin.ext rfl)⟩
        unfold targetMod2 at hmod0
        rw [hfilt, card_singleton, Nat.cast_one] at hmod0
        exact absurd hmod0 (by decide)
      have hsign1 : signOf g.1.1.1 i0 = 1 := hH_sign g.1
      rw [signOf_eq_targetSign g.1.1 i0, targetSign_not_mem] at hsign1
      · by_contra hnot
        have hodd : Odd (subsetOf g.1.1).card := Nat.not_even_iff_odd.mp hnot
        rw [hodd.neg_one_pow] at hsign1
        omega
      · intro k hk heq
        apply h0not
        have : k = ⟨0, by omega⟩ := Fin.ext (by have := congrArg Fin.val heq; simpa [i0] using this)
        rwa [← this]
    -- Inductive filtration `K d ≤ χ₀.ker` (`∀ k ∈ subsetOf g, k.val < d`).
    let K (d : ℕ) : Subgroup χ₀.ker :=
      { carrier := { g | ∀ k ∈ subsetOf g.1.1, k.val < d }
        one_mem' := by
          intro k hk
          change k ∈ subsetOf (1 : HantzscheWendt m) at hk
          rw [subsetOf_one] at hk
          exact absurd hk (notMem_empty k)
        mul_mem' := fun {a b} ha hb k hk ↦ by
          change k ∈ subsetOf (a.1.1 * b.1.1) at hk
          rw [subsetOf_mul] at hk
          rcases Finset.mem_symmDiff.mp hk with ⟨hka, _⟩ | ⟨hkb, _⟩
          · exact ha k hka
          · exact hb k hkb
        inv_mem' := fun {a} ha k hk ↦ by
          change k ∈ subsetOf (a.1.1)⁻¹ at hk
          rw [subsetOf_inv] at hk
          exact ha k hk }
    have hK_diffuse : ∀ d : ℕ, d ≤ 2 * m → Diffuse (K d) := by
      intro d hd
      induction d with
      | zero =>
        have hempty : ∀ g : K 0, subsetOf g.1.1.1 = ∅ := by
          intro g
          rw [eq_empty_iff_forall_notMem]
          intro k hk
          have := g.2 k hk
          omega
        let emb : K 0 →* (Fin (2 * m + 1) → Multiplicative ℤ) :=
          { toFun := fun g i ↦ Multiplicative.ofAdd (transOf g.1.1.1.1 i)
            map_one' := by funext i; rfl
            map_mul' := fun g₁ g₂ ↦ by
              funext i
              have h₁ := (isHWForm_of_mem g₁.1.1.1.2).1
              have h₂ := (isHWForm_of_mem g₂.1.1.1.2).1
              have hs1 : signOf g₁.1.1.1.1 i = 1 := by
                rw [signOf_eq_targetSign g₁.1.1.1 i, hempty g₁]; simp [targetSign]
              change Multiplicative.ofAdd (transOf (g₁.1.1.1.1 * g₂.1.1.1.1) i) =
                Multiplicative.ofAdd (transOf g₁.1.1.1.1 i + transOf g₂.1.1.1.1 i)
              rw [diagAff_mul_trans h₁ h₂, hs1, one_mul, add_comm] }
        have hemb_inj : Function.Injective emb := by
          rw [injective_iff_map_eq_one]
          intro g hg
          apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
          apply Equiv.ext; intro v; funext i
          have hda := (isHWForm_of_mem g.1.1.1.2).1
          have hs1 : signOf g.1.1.1.1 i = 1 := by
            rw [signOf_eq_targetSign g.1.1.1 i, hempty g]; simp [targetSign]
          have ht0 : transOf g.1.1.1.1 i = 0 := congrFun hg i
          rw [diagAff_apply hda, hs1, ht0]
          simp
        have : Diffuse (Fin (2 * m + 1) → Multiplicative ℤ) :=
          diffuse_pi_fin (2 * m + 1) (Multiplicative ℤ)
        exact Diffuse.of_injective emb hemb_inj
      | succ d ih =>
        have hKd : Diffuse (K d) := ih (by omega)
        let id1 : Fin (2 * m + 1) := ⟨d + 1, by omega⟩
        have hsign_d1 : ∀ g : K (d + 1), signOf g.1.1.1.1 id1 = 1 := by
          intro g
          rw [signOf_eq_targetSign g.1.1.1 id1, targetSign_not_mem]
          · exact (hker0_even g.1).neg_one_pow
          · intro k hk heq
            have hlt : k.val < d + 1 := g.2 k hk
            have hval : k.val = d + 1 := congrArg Fin.val heq
            omega
        let χ : K (d + 1) →* Multiplicative ℤ :=
          { toFun := fun g ↦ Multiplicative.ofAdd (transOf g.1.1.1.1 id1)
            map_one' := rfl
            map_mul' := fun g₁ g₂ ↦ by
              have h₁ := (isHWForm_of_mem g₁.1.1.1.2).1
              have h₂ := (isHWForm_of_mem g₂.1.1.1.2).1
              change Multiplicative.ofAdd (transOf (g₁.1.1.1.1 * g₂.1.1.1.1) id1) =
                Multiplicative.ofAdd (transOf g₁.1.1.1.1 id1 + transOf g₂.1.1.1.1 id1)
              rw [diagAff_mul_trans h₁ h₂, hsign_d1 g₁, one_mul, add_comm] }
        -- Every `g ∈ χ.ker` lies in `K d` because `transOf g (d + 1) = 0` rules out
        -- `d ∈ subsetOf g`.
        have hker_in : ∀ g : χ.ker, g.1.1 ∈ K d := by
          intro g k hk
          have hlt : k.val < d + 1 := g.1.2 k hk
          by_contra hge
          have hkeq : k = ⟨d, by omega⟩ := Fin.ext (show k.val = d by omega)
          have ht0 : transOf g.1.1.1.1.1 id1 = 0 := g.2
          have hmod0 : targetMod2 m (subsetOf g.1.1.1.1) id1 = 0 := by
            rw [← transOf_mod2_eq_targetMod2 g.1.1.1.1 id1, ht0]; rfl
          have hfilt : ((subsetOf g.1.1.1.1).filter fun j : Fin (2 * m) ↦
              j.castSucc = id1 ∨ j.succ = id1) = {⟨d, by omega⟩} := by
            ext j
            simp only [mem_filter, mem_singleton]
            constructor
            · rintro ⟨hj, h1 | h2⟩
              · exfalso
                have hjlt : j.val < d + 1 := g.1.2 j hj
                have hval : j.val = d + 1 := congrArg Fin.val h1
                omega
              · exact Fin.ext (by have := congrArg Fin.val h2; dsimp [id1] at this; omega)
            · rintro rfl
              exact ⟨hkeq ▸ hk, Or.inr (Fin.ext rfl)⟩
          unfold targetMod2 at hmod0
          rw [hfilt, card_singleton, Nat.cast_one] at hmod0
          exact absurd hmod0 (by decide)
        let incl : χ.ker →* K d :=
          { toFun := fun g ↦ ⟨g.1.1, hker_in g⟩
            map_one' := rfl
            map_mul' := fun _ _ ↦ rfl }
        have hincl_inj : Function.Injective incl := fun _ _ h ↦
          Subtype.ext (Subtype.ext (congrArg (fun z : K d ↦ z.1) h))
        have : Diffuse χ.ker := Diffuse.of_injective incl hincl_inj
        exact diffuse_of_ker_and_quotient χ
    have hKtop : Diffuse (K (2 * m)) := hK_diffuse (2 * m) le_rfl
    let toKtop : χ₀.ker →* K (2 * m) :=
      { toFun := fun g ↦ ⟨g, fun k _ ↦ k.isLt⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    have : Diffuse χ₀.ker := Diffuse.of_injective toKtop (fun _ _ h ↦ congrArg Subtype.val h)
    have : Diffuse H := diffuse_of_ker_and_quotient χ₀
    have hle := collisionCapacity_le_index_of_diffuse H
    rwa [hH_index] at hle
  · -- Lower bound: `PromislowGroup` embeds into `HantzscheWendt m`.
    rw [← collisionCapacity_promislow]
    exact collisionCapacity_le_of_injective (promislowToHW m hm).toMulHom
      (promislowToHW_injective m hm)

end Kappa
