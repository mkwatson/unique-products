/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.PeakFree.Family
public import Order.Hyperbolic3.PeakFree.SL2

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Supplemental results addressing review notes

This non-frozen file proves two companion facts requested during statement review:

1. **Bridge from the `M036.G` presentation to `m036Cover3`:** `M036.G` (the
   presentation in `Order.Hyperbolic3.M036.Statement` proved `UniqueProds` by `M036.Proved.up`)
   and `Witness.M44.GroupOfFilling` (the ambient group of `m036Cover3`) are definitionally distinct
   `PresentedGroup` types (two generators on `M036.Gen` vs `Bool`).
   We record the exact presentation isomorphism `m036PresEquivM44` and deduce
   `m036Cover3_uniqueProds_of_pres` (zero cover-shard imports).
2. **Disproof of the converse `UniqueProds → IsPeakFree` for `sl2Pairing` (Review Note 3):**
   The infinite cyclic elliptic subgroup `⟨diag((3 + 4 i) / 5, (3 - 4 i) / 5)⟩ ≤ SL(2, ℂ)` is
   isomorphic to `ℤ` (hence torsion-free, left-orderable, diffuse, and `UniqueProds`), yet fails
   `IsPeakFree (sl2Pairing Γ)` at `p = (1, 1)`, `q = (0, 1)` because every determinant modulus is
   identically `1`.
-/

@[expose] public section

namespace UPMech.Extras

open Complex Matrix Finset UPMech UPMech.Game UPMech.SL2 UPMech.Family

/-! ### Review Note 2: Exact presentation bridge to `m036Cover3` -/

/-- Exact copy of the two-generator presentation of `M036.G` (`Order.Hyperbolic3.M036.Statement`)
to exhibit the isomorphism with `Witness.M44.GroupOfFilling` without importing the cover shards. -/
inductive M036Gen : Type
  | a
  | b
  deriving DecidableEq

/-- First relator `aabaaBBABB` of `M036.G`. -/
def m036Rel₁ : FreeGroup M036Gen :=
  let a := FreeGroup.of M036Gen.a
  let b := FreeGroup.of M036Gen.b
  a * a * b * a * a * b⁻¹ * b⁻¹ * a⁻¹ * b⁻¹ * b⁻¹

/-- Second relator `abbabbbabbabaab` of `M036.G`. -/
def m036Rel₂ : FreeGroup M036Gen :=
  let a := FreeGroup.of M036Gen.a
  let b := FreeGroup.of M036Gen.b
  a * b * b * a * b * b * b * a * b * b * a * b * a * a * b

/-- Two-generator presentation isomorphic to `M036.G`. -/
abbrev M036Pres : Type := PresentedGroup ({m036Rel₁, m036Rel₂} : Set (FreeGroup M036Gen))

/-- Generator map from `M036Gen` into `Witness.M44.GroupOfFilling`. -/
def toM44Gen : M036Gen → Witness.M44.GroupOfFilling
  | M036Gen.a => Proof.gen Witness.M44.r Witness.M44.s false
  | M036Gen.b => Proof.gen Witness.M44.r Witness.M44.s true

/-- Generator map from `Bool` into `M036Pres`. -/
def fromM44Gen : Bool → M036Pres
  | false => PresentedGroup.of M036Gen.a
  | true => PresentedGroup.of M036Gen.b

/-- Defining relators of `M036Pres` vanish in `Witness.M44.GroupOfFilling`. -/
lemma toM44_rels (w : FreeGroup M036Gen)
    (hw : w ∈ ({m036Rel₁, m036Rel₂} : Set (FreeGroup M036Gen))) :
    FreeGroup.lift toM44Gen w = 1 := by
  have ha : FreeGroup.lift toM44Gen (FreeGroup.of M036Gen.a) =
      Proof.gen Witness.M44.r Witness.M44.s false := FreeGroup.lift_apply_of
  have hb : FreeGroup.lift toM44Gen (FreeGroup.of M036Gen.b) =
      Proof.gen Witness.M44.r Witness.M44.s true := FreeGroup.lift_apply_of
  rcases hw with rfl | rfl
  · have h1 := Proof.rel₁ Witness.M44.r Witness.M44.s
    change Proof.ev (Proof.gen Witness.M44.r Witness.M44.s)
      [Proof.L.a, Proof.L.a, Proof.L.b, Proof.L.a, Proof.L.a, Proof.L.B, Proof.L.B, Proof.L.A,
        Proof.L.B, Proof.L.B] = 1 at h1
    simp only [Proof.ev, Proof.letter, mul_one] at h1
    simp only [m036Rel₁, map_mul, map_inv, ha, hb]
    simpa only [mul_assoc] using h1
  · have h2 := Proof.rel₂ Witness.M44.r Witness.M44.s
    change Proof.ev (Proof.gen Witness.M44.r Witness.M44.s)
      [Proof.L.a, Proof.L.b, Proof.L.b, Proof.L.a, Proof.L.b, Proof.L.b, Proof.L.b, Proof.L.a,
        Proof.L.b, Proof.L.b, Proof.L.a, Proof.L.b, Proof.L.a, Proof.L.a, Proof.L.b] = 1 at h2
    simp only [Proof.ev, Proof.letter, mul_one] at h2
    simp only [m036Rel₂, map_mul, ha, hb]
    simpa only [mul_assoc] using h2

/-- Defining relators of `Witness.M44.GroupOfFilling` vanish in `M036Pres`. -/
lemma fromM44_rels (w : FreeGroup Bool)
    (hw : w ∈ Proof.rels Witness.M44.r Witness.M44.s) :
    FreeGroup.lift fromM44Gen w = 1 := by
  have ha : FreeGroup.lift fromM44Gen (FreeGroup.of false) = PresentedGroup.of M036Gen.a :=
    FreeGroup.lift_apply_of
  have hb : FreeGroup.lift fromM44Gen (FreeGroup.of true) = PresentedGroup.of M036Gen.b :=
    FreeGroup.lift_apply_of
  let R : Set (FreeGroup M036Gen) := {m036Rel₁, m036Rel₂}
  have hr1 : PresentedGroup.mk R m036Rel₁ = 1 := PresentedGroup.one_of_mem (by simp [R])
  have hr2 : PresentedGroup.mk R m036Rel₂ = 1 := PresentedGroup.one_of_mem (by simp [R])
  rcases (show w = Proof.ev FreeGroup.of Witness.M44.r ∨ w = Proof.ev FreeGroup.of Witness.M44.s by
    simpa [Proof.rels] using hw) with rfl | rfl
  · rw [show Witness.M44.r =
      [Proof.L.a, Proof.L.a, Proof.L.b, Proof.L.a, Proof.L.a, Proof.L.B, Proof.L.B, Proof.L.A,
        Proof.L.B, Proof.L.B] from rfl]
    simp only [Proof.ev, Proof.letter, map_mul, map_inv, ha, hb, mul_one]
    have h1 := hr1
    unfold m036Rel₁ at h1
    simp only [map_mul, map_inv] at h1
    simpa only [PresentedGroup.of, mul_assoc] using h1
  · rw [show Witness.M44.s =
      [Proof.L.a, Proof.L.b, Proof.L.b, Proof.L.a, Proof.L.b, Proof.L.b, Proof.L.b, Proof.L.a,
        Proof.L.b, Proof.L.b, Proof.L.a, Proof.L.b, Proof.L.a, Proof.L.a, Proof.L.b] from rfl]
    simp only [Proof.ev, Proof.letter, map_mul, ha, hb, mul_one]
    have h2 := hr2
    unfold m036Rel₂ at h2
    simp only [map_mul] at h2
    simpa only [PresentedGroup.of, mul_assoc] using h2

/-- Explicit isomorphism between the `M036.G` presentation and `Witness.M44.GroupOfFilling`. -/
def m036PresEquivM44 : M036Pres ≃* Witness.M44.GroupOfFilling where
  toFun := PresentedGroup.toGroup toM44_rels
  invFun := PresentedGroup.toGroup fromM44_rels
  left_inv x := by
    have h : (PresentedGroup.toGroup fromM44_rels).comp (PresentedGroup.toGroup toM44_rels) =
        MonoidHom.id M036Pres := by
      apply MonoidHom.ext; intro y
      change y ∈ ((PresentedGroup.toGroup fromM44_rels).comp (PresentedGroup.toGroup toM44_rels)).eqLocus
        (MonoidHom.id M036Pres)
      apply PresentedGroup.generated_by; intro g
      change (PresentedGroup.toGroup fromM44_rels)
        ((PresentedGroup.toGroup toM44_rels) (PresentedGroup.of g)) = PresentedGroup.of g
      cases g <;> simp [PresentedGroup.toGroup.of, toM44Gen, fromM44Gen, Proof.gen]
    exact congrArg (fun φ ↦ φ x) h
  right_inv x := by
    have h : (PresentedGroup.toGroup toM44_rels).comp (PresentedGroup.toGroup fromM44_rels) =
        MonoidHom.id Witness.M44.GroupOfFilling := by
      apply MonoidHom.ext; intro y
      change y ∈ ((PresentedGroup.toGroup toM44_rels).comp (PresentedGroup.toGroup fromM44_rels)).eqLocus
        (MonoidHom.id Witness.M44.GroupOfFilling)
      apply PresentedGroup.generated_by; intro b
      change (PresentedGroup.toGroup toM44_rels)
        ((PresentedGroup.toGroup fromM44_rels) (PresentedGroup.of b)) = PresentedGroup.of b
      cases b <;> simp [PresentedGroup.toGroup.of, toM44Gen, fromM44Gen, Proof.gen]
    exact congrArg (fun φ ↦ φ x) h
  map_mul' := (PresentedGroup.toGroup toM44_rels).map_mul

/-- `m036Cover3` inherits `UniqueProds` from `M036Pres` via `m036PresEquivM44`. -/
theorem m036Cover3_uniqueProds_of_pres (hup : UniqueProds M036Pres) : UniqueProds m036Cover3 :=
  uniqueProds_of_injective
    (m036PresEquivM44.symm.toMonoidHom.comp m036Cover3.subtype)
    (m036PresEquivM44.symm.injective.comp Subtype.val_injective)
    hup

/-! ### Review Note 3: Failure of the converse `UniqueProds → IsPeakFree` for `sl2Pairing` -/

noncomputable section EllipticCounterexample

/-- Unit complex number `ζ = (3 + 4 i) / 5` of infinite multiplicative order (`(3 + 4 i)^n ∉ ℝ`
for all `n ≥ 1`, because `3 + 4 i ≡ 3 + 4 i (mod 5)` never vanishes in the imaginary part). -/
def pythZeta : ℂ := ⟨3 / 5, 4 / 5⟩

lemma pythZeta_norm : ‖pythZeta‖ = 1 := by
  have hsq : ‖pythZeta‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [pythZeta]; norm_num
  nlinarith [norm_nonneg pythZeta]

lemma pythZeta_ne_zero : pythZeta ≠ 0 :=
  norm_pos_iff.mp (by rw [pythZeta_norm]; norm_num)

lemma pythZeta_inv : pythZeta⁻¹ = ⟨3 / 5, -4 / 5⟩ := by
  apply mul_left_cancel₀ pythZeta_ne_zero
  rw [mul_inv_cancel₀ pythZeta_ne_zero]
  apply Complex.ext <;> simp [pythZeta] <;> norm_num

/-- Gaussian integer sequence `(3 + 4 i)^n` satisfies `a_n ≡ 3 (mod 5)` and `b_n ≡ 4 (mod 5)` for
all `n ≥ 1`, proving that `pythZeta` is not a root of unity. -/
private lemma gaussian_pow_mod5 : ∀ n : ℕ, 0 < n →
    ∃ a b : ℤ, ((⟨3, 4⟩ : ℂ) ^ n) = ⟨(a : ℝ), (b : ℝ)⟩ ∧
      a % 5 = 3 ∧ b % 5 = 4 := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨3, 4, by simp, by omega, by omega⟩
    | succ k =>
      obtain ⟨a, b, hab, ha, hb⟩ := ih (Nat.succ_pos k)
      refine ⟨3 * a - 4 * b, 4 * a + 3 * b, ?_, by omega, by omega⟩
      rw [pow_succ, hab]
      apply Complex.ext <;> simp [mul_re, mul_im] <;> ring

lemma pythZeta_pow_ne_one {n : ℕ} (hn : 0 < n) : pythZeta ^ n ≠ 1 := by
  intro h1
  obtain ⟨a, b, hab, -, hb⟩ := gaussian_pow_mod5 n hn
  have h5 : (⟨3, 4⟩ : ℂ) = (5 : ℂ) * pythZeta := by
    apply Complex.ext <;> simp [pythZeta] <;> norm_num
  have hpow : (⟨3, 4⟩ : ℂ) ^ n = (5 : ℂ) ^ n := by
    rw [h5, mul_pow, h1, mul_one]
  rw [hab] at hpow
  have him := congrArg Complex.im hpow
  have h5im : ((5 : ℂ) ^ n).im = 0 := by
    have : ((5 : ℂ) ^ n) = (((5 : ℝ) ^ n : ℝ) : ℂ) := by norm_cast
    rw [this, Complex.ofReal_im]
  rw [h5im] at him
  change (b : ℝ) = 0 at him
  have hb0 : b = 0 := by exact_mod_cast him
  omega

/-- Elliptic infinite-order generator `diag(ζ, ζ⁻¹) ∈ SL(2, ℂ)`. -/
def ellipticGen : SL2C :=
  ⟨!![pythZeta, 0; 0, pythZeta⁻¹], by
    simp [Matrix.det_fin_two, mul_inv_cancel₀ pythZeta_ne_zero]⟩

/-- Cyclic elliptic subgroup `⟨ellipticGen⟩ ≤ SL(2, ℂ)` isomorphic to `ℤ`. -/
def ellipticSubgroup : Subgroup SL2C :=
  Subgroup.closure {ellipticGen}

private lemma ellipticGen_zpow_coe (n : ℤ) :
    (ellipticGen ^ n).1 = !![pythZeta ^ n, 0; 0, pythZeta ^ (-n)] := by
  have hnat : ∀ m : ℕ, (ellipticGen ^ m).1 = !![pythZeta ^ m, 0; 0, (pythZeta⁻¹) ^ m] := by
    intro m
    induction m with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ m ih =>
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, ellipticGen, pow_succ]
  cases n with
  | ofNat m => simpa [zpow_neg, zpow_natCast, inv_pow] using hnat m
  | negSucc m =>
    rw [zpow_negSucc, sl2_inv_coe, hnat (m + 1)]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [zpow_negSucc, inv_pow]
    · simp
    · simp
    · change pythZeta ^ (m + 1) = pythZeta ^ (-Int.negSucc m)
      rw [Int.neg_negSucc, zpow_natCast]

private lemma ellipticGen_zpow_eq_one {n : ℤ} (h : ellipticGen ^ n = 1) : n = 0 := by
  have h00 := congrArg (fun X : SL2C ↦ X.1 0 0) h
  rw [ellipticGen_zpow_coe] at h00
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.SpecialLinearGroup.coe_one,
    Matrix.one_apply_eq] at h00
  cases n with
  | ofNat m =>
    by_contra hm0
    have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ hm0 (by rw [h0]; rfl)
    exact pythZeta_pow_ne_one hm (by simpa using h00)
  | negSucc m =>
    have hinv : pythZeta ^ (m + 1) = 1 := by
      simpa [zpow_negSucc] using congrArg Inv.inv h00
    exact (pythZeta_pow_ne_one (Nat.succ_pos m) hinv).elim

/-- **Disproof of the converse `UniqueProds → IsPeakFree` for `sl2Pairing`**: `ellipticSubgroup`
is torsion-free, left-orderable, diffuse, and `UniqueProds`, yet fails `IsPeakFree`. -/
theorem converse_sl2Pairing_false :
    NoOrderTwo ellipticSubgroup ∧ Collision.IsLeftOrderable ellipticSubgroup ∧
      Collision.Diffuse ellipticSubgroup ∧ UniqueProds ellipticSubgroup ∧
      ¬ IsPeakFree (sl2Pairing ellipticSubgroup) := by
  let _ : DecidableEq ellipticSubgroup := Classical.decEq ellipticSubgroup
  have hmem : ∀ g ∈ ellipticSubgroup, ∃ n : ℤ, ellipticGen ^ n = g := fun _ hg ↦
    Subgroup.mem_closure_singleton.mp hg
  -- Explicit isomorphism `Multiplicative ℤ ≃* ellipticSubgroup`.
  let φ : Multiplicative ℤ →* ellipticSubgroup :=
    { toFun := fun n ↦
        ⟨ellipticGen ^ n.toAdd,
          Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_singleton _)) _⟩
      map_one' := Subtype.ext (zpow_zero _)
      map_mul' := fun a b ↦ Subtype.ext (zpow_add _ _ _) }
  have hφ_inj : Function.Injective φ := by
    intro a b heq
    have h1 : ellipticGen ^ (a.toAdd - b.toAdd) = 1 := by
      rw [zpow_sub]
      have hv : ellipticGen ^ a.toAdd = ellipticGen ^ b.toAdd := congrArg Subtype.val heq
      rw [hv, mul_inv_cancel]
    have h0 : a.toAdd - b.toAdd = 0 := ellipticGen_zpow_eq_one h1
    exact Multiplicative.toAdd.injective (by omega)
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨g, hg⟩
    obtain ⟨n, rfl⟩ := hmem g hg
    exact ⟨Multiplicative.ofAdd n, Subtype.ext rfl⟩
  let eZ : Multiplicative ℤ ≃* ellipticSubgroup := MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  have hlo : Collision.IsLeftOrderable ellipticSubgroup := by
    have hloZ : Collision.IsLeftOrderable (Multiplicative ℤ) :=
      ⟨inferInstance, ⟨fun a b c hbc ↦ by
        change a.toAdd + b.toAdd < a.toAdd + c.toAdd
        have hlt : b.toAdd < c.toAdd := hbc
        omega⟩⟩
    exact hloZ.of_injective eZ.symm.toMonoidHom eZ.symm.injective
  have hdiff : Collision.Diffuse ellipticSubgroup := hlo.diffuse
  have hup : UniqueProds ellipticSubgroup := Collision.Diffuse.toUniqueProds
  have hno2 : NoOrderTwo ellipticSubgroup := fun g hsq ↦ by
    have htf : IsMulTorsionFree ellipticSubgroup := Collision.Diffuse.toIsMulTorsionFree
    have hpow : g ^ (2 : ℕ) = (1 : ellipticSubgroup) ^ (2 : ℕ) := by simpa [pow_two] using hsq
    exact htf.eq_of_pow_eq_pow_of_commute (by norm_num) (Commute.one_right g) hpow
  -- Refute `IsPeakFree (sl2Pairing ellipticSubgroup)` at `p = (1, 1)`, `q = (0, 1)`.
  have hnotpf : ¬ IsPeakFree (sl2Pairing ellipticSubgroup) := by
    intro hpf
    let p : ℂ × ℂ := (1, 1)
    let q : ℂ × ℂ := (0, 1)
    let g₀ : ellipticSubgroup := ⟨ellipticGen, Subgroup.subset_closure (Set.mem_singleton _)⟩
    have hg₀_ne : g₀ ≠ 1 := fun h1 ↦ by
      have : (1 : ℤ) = 0 := ellipticGen_zpow_eq_one (by simpa [g₀] using congrArg Subtype.val h1)
      omega
    -- Every determinant modulus `‖ω(x p, y q)‖` equals `1` on `ellipticSubgroup`.
    have hnorm_all : ∀ x y : ellipticSubgroup, ‖sl2Wedge (sl2Act x.1 p) (sl2Act y.1 q)‖ = 1 := by
      intro x y
      obtain ⟨m, hm⟩ := hmem x.1 x.2
      obtain ⟨n, hn⟩ := hmem y.1 y.2
      rw [← hm, ← hn]
      have hw : sl2Wedge (sl2Act (ellipticGen ^ m) p) (sl2Act (ellipticGen ^ n) q) =
          pythZeta ^ m * pythZeta ^ (-n) := by
        simp [ellipticGen_zpow_coe, sl2Act, sl2Wedge, p, q]
      rw [hw, norm_mul, norm_zpow, norm_zpow, pythZeta_norm, one_zpow, one_zpow, mul_one]
    have hD1 : ‖sl2Wedge p q‖ = 1 := by simp [p, q, sl2Wedge]
    have hbad : IsBadTriple (sl2Pairing ellipticSubgroup) g₀ p q := by
      refine ⟨hg₀_ne, ?_, ?_, ?_, ?_⟩
      · change sl2Wedge p q ≠ 0; simp [p, q, sl2Wedge]
      · change sl2Wedge (sl2Act ellipticGen p) q ≠ sl2Wedge p (sl2Act ellipticGen q)
        simp only [ellipticGen, sl2Act, sl2Wedge, p, q, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero,
          zero_add, sub_zero]
        rw [pythZeta_inv]
        intro heq
        have him := congrArg Complex.im heq
        simp [pythZeta] at him
        norm_num at him
      · change ‖sl2Wedge (sl2Act g₀.1 p) q‖ ≤ ‖sl2Wedge p q‖
        have h := hnorm_all g₀ 1
        simp only [OneMemClass.coe_one, sl2Act_one] at h
        rw [h, hD1]
      · change ‖sl2Wedge p (sl2Act g₀.1 q)‖ ≤ ‖sl2Wedge p q‖
        have h := hnorm_all 1 g₀
        simp only [OneMemClass.coe_one, sl2Act_one] at h
        rw [h, hD1]
    have hclosed : PeakClosed (sl2Pairing ellipticSubgroup) p q {1, g₀} {1, g₀} := hpf g₀ p q hbad
    -- No configuration `(S, T)` can ever close since `‖ω‖ ≡ 1` and `g₀` is always a mate.
    have hnever : ∀ {S T : Finset ellipticSubgroup},
        PeakClosed (sl2Pairing ellipticSubgroup) p q S T → False := by
      intro S T hc
      induction hc with
      | prune x y _ _ hgt =>
        change ‖sl2Wedge p q‖ < ‖sl2Wedge (sl2Act x.1 p) (sl2Act y.1 q)‖ at hgt
        rw [hD1, hnorm_all x y] at hgt
        exact lt_irrefl _ hgt
      | branch x y _ _ _ ih =>
        exact ih g₀ hg₀_ne
          (fun t _ ↦ by
            change ‖sl2Wedge (sl2Act (g₀ * x).1 p) (sl2Act t.1 q)‖ ≤ ‖sl2Wedge p q‖
            rw [hnorm_all, hD1])
          (fun s _ ↦ by
            change ‖sl2Wedge (sl2Act s.1 p) (sl2Act (g₀ * y).1 q)‖ ≤ ‖sl2Wedge p q‖
            rw [hnorm_all, hD1])
    exact hnever hclosed
  exact ⟨hno2, hlo, hdiff, hup, hnotpf⟩

end EllipticCounterexample

end UPMech.Extras
end
