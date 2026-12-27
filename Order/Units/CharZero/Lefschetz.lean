/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Units.CharZero.Statement
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic.Ring

/-!
# Fixed-Support Lefschetz Transfer for Nontrivial Units

This module proves `Units0.Proved.lefschetz_nontrivialUnit_fixed_support`, the standard
fixed-support Lefschetz / Nullstellensatz transfer principle specialized to nontrivial unit pairs
in group rings: if fixed finite supports `S, T ⊆ G` carry a nontrivial unit pair over fields of
arbitrarily large prime characteristic, then `(S, T)` carries a nontrivial unit pair over every
algebraically closed field `K₀` of characteristic `0`.
-/

@[expose] public section

namespace Units0.Proved

open Finset MonoidAlgebra MvPolynomial Units0

universe u

/-- Variable index for the polynomial encoding of a unit pair `(u, v)` supported in `(S, T)`
together with a Rabinowitsch witness `z * u(s₁) * u(s₂) = 1`. -/
private inductive UnitVar {G : Type*} (S T : Finset G)
  | uVar (s : S)
  | vVar (t : T)
  | rabin
  deriving DecidableEq

private instance {G : Type*} (S T : Finset G) : Fintype (UnitVar S T) :=
  Fintype.ofEquiv (S ⊕ T ⊕ Unit)
    { toFun := fun
        | Sum.inl s => UnitVar.uVar s
        | Sum.inr (Sum.inl t) => UnitVar.vVar t
        | Sum.inr (Sum.inr ()) => UnitVar.rabin
      invFun := fun
        | UnitVar.uVar s => Sum.inl s
        | UnitVar.vVar t => Sum.inr (Sum.inl t)
        | UnitVar.rabin => Sum.inr (Sum.inr ())
      left_inv := by rintro (s | t | ⟨⟩) <;> rfl
      right_inv := by rintro (s | t | ⟨⟩) <;> rfl }

/-- Given an evaluation `φ : UnitVar S T → K`, build the group-ring element `u` supported in `S`. -/
private noncomputable def evalU {G K : Type*} [CommRing K] {S T : Finset G}
    (φ : UnitVar S T → K) : MonoidAlgebra K G :=
  ∑ s ∈ S.attach, MonoidAlgebra.single s.1 (φ (UnitVar.uVar s))

/-- Given an evaluation `φ : UnitVar S T → K`, build the group-ring element `v` supported in `T`. -/
private noncomputable def evalV {G K : Type*} [CommRing K] {S T : Finset G}
    (φ : UnitVar S T → K) : MonoidAlgebra K G :=
  ∑ t ∈ T.attach, MonoidAlgebra.single t.1 (φ (UnitVar.vVar t))

private lemma coeff_evalU {G K : Type*} [CommRing K] [DecidableEq G] {S T : Finset G}
    (φ : UnitVar S T → K) (g : G) :
    (evalU φ).coeff g = if hg : g ∈ S then φ (UnitVar.uVar ⟨g, hg⟩) else 0 := by
  dsimp only [evalU]
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with hg
  · rw [Finset.sum_eq_single ⟨g, hg⟩]
    · simp
    · intro b _ hne
      have : b.1 ≠ g := fun h => hne (Subtype.ext h)
      simp [this]
    · intro h; exact (h (Finset.mem_attach S ⟨g, hg⟩)).elim
  · refine Finset.sum_eq_zero fun b _ => ?_
    have : b.1 ≠ g := fun h => hg (h ▸ b.2)
    simp [this]

private lemma coeff_evalV {G K : Type*} [CommRing K] [DecidableEq G] {S T : Finset G}
    (φ : UnitVar S T → K) (g : G) :
    (evalV φ).coeff g = if hg : g ∈ T then φ (UnitVar.vVar ⟨g, hg⟩) else 0 := by
  dsimp only [evalV]
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with hg
  · rw [Finset.sum_eq_single ⟨g, hg⟩]
    · simp
    · intro b _ hne
      have : b.1 ≠ g := fun h => hne (Subtype.ext h)
      simp [this]
    · intro h; exact (h (Finset.mem_attach T ⟨g, hg⟩)).elim
  · refine Finset.sum_eq_zero fun b _ => ?_
    have : b.1 ≠ g := fun h => hg (h ▸ b.2)
    simp [this]

/-- Polynomial over `ℤ` expressing `(u * v).coeff g = δ_{g, 1}`. -/
private noncomputable def polyUV {G : Type*} [Group G] [DecidableEq G] (S T : Finset G) (g : G) :
    MvPolynomial (UnitVar S T) ℤ :=
  (∑ s ∈ S.attach, ∑ t ∈ T.attach,
    if s.1 * t.1 = g then MvPolynomial.X (UnitVar.uVar s) * MvPolynomial.X (UnitVar.vVar t) else 0)
  - (if g = 1 then 1 else 0)

/-- Polynomial over `ℤ` expressing `(v * u).coeff g = δ_{g, 1}`. -/
private noncomputable def polyVU {G : Type*} [Group G] [DecidableEq G] (S T : Finset G) (g : G) :
    MvPolynomial (UnitVar S T) ℤ :=
  (∑ t ∈ T.attach, ∑ s ∈ S.attach,
    if t.1 * s.1 = g then MvPolynomial.X (UnitVar.vVar t) * MvPolynomial.X (UnitVar.uVar s) else 0)
  - (if g = 1 then 1 else 0)

/-- Rabinowitsch polynomial `z * u(s₁) * u(s₂) - 1`. -/
private noncomputable def polyRabin {G : Type*} {S T : Finset G} (s₁ s₂ : S) :
    MvPolynomial (UnitVar S T) ℤ :=
  MvPolynomial.X UnitVar.rabin * MvPolynomial.X (UnitVar.uVar s₁) *
    MvPolynomial.X (UnitVar.uVar s₂) - 1

private lemma eval_polyUV {G K : Type*} [Group G] [DecidableEq G] [CommRing K]
    {S T : Finset G} (φ : UnitVar S T → K) (g : G) :
    MvPolynomial.aeval φ (polyUV S T g) = (evalU φ * evalV φ - 1).coeff g := by
  dsimp only [polyUV, evalU, evalV]
  rw [map_sub, map_sum]
  simp only [map_sum, apply_ite (MvPolynomial.aeval φ), map_mul, map_zero, map_one,
    MvPolynomial.aeval_X]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single]
  rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single,
    MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  congr 1
  by_cases hg : g = 1
  · subst hg; simp
  · simp [hg, Ne.symm hg]

private lemma eval_polyVU {G K : Type*} [Group G] [DecidableEq G] [CommRing K]
    {S T : Finset G} (φ : UnitVar S T → K) (g : G) :
    MvPolynomial.aeval φ (polyVU S T g) = (evalV φ * evalU φ - 1).coeff g := by
  dsimp only [polyVU, evalU, evalV]
  rw [map_sub, map_sum]
  simp only [map_sum, apply_ite (MvPolynomial.aeval φ), map_mul, map_zero, map_one,
    MvPolynomial.aeval_X]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single]
  rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single,
    MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  congr 1
  by_cases hg : g = 1
  · subst hg; simp
  · simp [hg, Ne.symm hg]

/-- If `1` lies in the ideal generated by `F ⊆ ℤ[X]` after extending scalars to a
characteristic-`0` field `K₀`, then some nonzero natural number `D > 0` lies in the ideal
generated by `F` in `ℤ[X]`. -/
private lemma exists_pos_nat_mem_ideal_of_one_mem_map {σ : Type*} {K₀ : Type*}
    [Field K₀] [CharZero K₀] (F : Set (MvPolynomial σ ℤ))
    (h1 : (1 : MvPolynomial σ K₀) ∈
      Ideal.span (MvPolynomial.map (Int.castRingHom K₀) '' F)) :
    ∃ D : ℕ, 0 < D ∧ (D : MvPolynomial σ ℤ) ∈ Ideal.span F := by
  classical
  -- Express `1` as a finite `K₀[X]`-linear combination of elements of `F`.
  rw [Ideal.span, Submodule.mem_span_set] at h1
  obtain ⟨c, hc_supp_set, hc_sum0⟩ := h1
  have hc_supp : ∀ x ∈ c.support, x ∈ MvPolynomial.map (Int.castRingHom K₀) '' F := fun x hx =>
    hc_supp_set hx
  have hc_sum : ∑ x ∈ c.support, c x * x = 1 := by
    simpa [Finsupp.sum, smul_eq_mul] using hc_sum0
  -- Step 1: Project `K₀ →ₗ[ℚ] ℚ` with `π(1) = 1` to descend `1 ∈ Ideal.span F` to `ℚ[X]`.
  let : Algebra ℚ K₀ := Rat.castHom K₀ |>.toAlgebra
  have h1ne : (1 : K₀) ≠ 0 := one_ne_zero
  obtain ⟨π, hπ1⟩ : ∃ π : K₀ →ₗ[ℚ] ℚ, π 1 = 1 := by
    let b := Module.Basis.ofVectorSpace ℚ K₀
    have hne : b.repr (1 : K₀) ≠ 0 := by
      intro h0
      exact h1ne (b.repr.injective (by simp [h0]))
    obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hval : b.repr 1 i₀ ≠ 0 := Finsupp.mem_support_iff.mp hi₀
    let coord : K₀ →ₗ[ℚ] ℚ := (Finsupp.lapply i₀).comp b.repr.toLinearMap
    refine ⟨(b.repr 1 i₀)⁻¹ • coord, ?_⟩
    simp [coord, inv_mul_cancel₀ hval]
  -- Extend `π : K₀ →ₗ[ℚ] ℚ` coefficientwise to `MvPolynomial σ K₀ → MvPolynomial σ ℚ`.
  let πP : MvPolynomial σ K₀ → MvPolynomial σ ℚ := fun p =>
    ∑ m ∈ p.support, MvPolynomial.monomial m (π (p.coeff m))
  have hcoeff_πP : ∀ (r : MvPolynomial σ K₀) (m : σ →₀ ℕ), (πP r).coeff m = π (r.coeff m) := by
    intro r m
    dsimp only [πP]
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ r.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hne; simp [hne]
      · intro h; exact (h hm).elim
    · rw [Finset.sum_eq_zero]
      · have h0 : r.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using hm
        rw [h0, map_zero]
      · intro b hb
        have : b ≠ m := fun h => hm (h ▸ hb)
        simp [this]
  have hπP_add : ∀ p q, πP (p + q) = πP p + πP q := by
    intro p q
    ext m
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hcoeff_πP, hcoeff_πP, hcoeff_πP,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
  have hπP_zero : πP 0 = 0 := by simp [πP]
  have hπP_sum : ∀ (s : Finset (MvPolynomial σ K₀)) (f : MvPolynomial σ K₀ → MvPolynomial σ K₀),
      πP (∑ i ∈ s, f i) = ∑ i ∈ s, πP (f i) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp [hπP_zero]
    | cons a s ha ih => rw [Finset.sum_cons, hπP_add, ih, Finset.sum_cons]
  have hπP_one : πP 1 = 1 := by
    ext m
    rw [hcoeff_πP, MvPolynomial.coeff_one, MvPolynomial.coeff_one]
    by_cases hm : 0 = m
    · rw [ite_eq_left hm, ite_eq_left hm, hπ1]
    · rw [ite_eq_right hm, ite_eq_right hm, map_zero]
  have hπP_mul_int : ∀ (p : MvPolynomial σ K₀) (f : MvPolynomial σ ℤ),
      πP (p * MvPolynomial.map (Int.castRingHom K₀) f) =
      πP p * MvPolynomial.map (Int.castRingHom ℚ) f := by
    intro p f
    ext m
    rw [hcoeff_πP, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun xy _ => ?_
    rw [hcoeff_πP, MvPolynomial.coeff_map, MvPolynomial.coeff_map,
      Int.coe_castRingHom, Int.coe_castRingHom]
    dsimp only
    have hcast : ((f.coeff xy.2 : ℤ) : K₀) = algebraMap ℚ K₀ ((f.coeff xy.2 : ℤ) : ℚ) := by
      simp [RingHom.algebraMap_toAlgebra]
    rw [mul_comm (p.coeff xy.1), hcast, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  -- Pick a preimage `f_x ∈ F` for each `x ∈ c.support`.
  have hpre : ∀ x : { x // x ∈ c.support },
      ∃ f ∈ F, MvPolynomial.map (Int.castRingHom K₀) f = x.1 := fun x => hc_supp x.1 x.2
  choose fElem hfElem_mem hfElem_eq using hpre
  -- Apply `πP` to `hc_sum : ∑ x ∈ c.support, c x * x = 1`.
  have hrat_sum : ∑ x ∈ c.support.attach,
      πP (c x.1) * MvPolynomial.map (Int.castRingHom ℚ) (fElem x) = 1 := by
    rw [← hπP_one, ← hc_sum, hπP_sum c.support (fun x => c x * x), ← Finset.sum_attach c.support]
    refine Finset.sum_congr rfl fun x _ => ?_
    calc πP (c x.1) * MvPolynomial.map (Int.castRingHom ℚ) (fElem x)
        = πP (c x.1 * MvPolynomial.map (Int.castRingHom K₀) (fElem x)) :=
          (hπP_mul_int (c x.1) (fElem x)).symm
      _ = πP (c x.1 * x.1) := by rw [hfElem_eq x]
  -- Step 2: Clear all rational denominators in `πP (c x)` for `x ∈ c.support`.
  let denomOfPoly (q : MvPolynomial σ ℚ) : ℕ :=
    ∏ m ∈ q.support, (q.coeff m).den
  have hdenom_pos : ∀ q, 0 < denomOfPoly q := fun q =>
    Finset.prod_pos fun m _ => (q.coeff m).pos
  let D : ℕ := ∏ x ∈ c.support, denomOfPoly (πP (c x))
  have hD_pos : 0 < D := Finset.prod_pos fun x _ => hdenom_pos (πP (c x))
  have hclear : ∀ x : { x // x ∈ c.support },
      ∃ g : MvPolynomial σ ℤ,
        MvPolynomial.map (Int.castRingHom ℚ) g = (D : MvPolynomial σ ℚ) * πP (c x.1) := by
    intro x
    let q := πP (c x.1)
    have hdvd : ∀ m ∈ q.support, ((q.coeff m).den : ℕ) ∣ D := fun m hm =>
      dvd_trans (Finset.dvd_prod_of_mem (fun m => (q.coeff m).den) hm)
        (Finset.dvd_prod_of_mem (fun y => denomOfPoly (πP (c y))) x.2)
    refine ⟨∑ m ∈ q.support, MvPolynomial.monomial m
        ((q.coeff m).num * ((D / (q.coeff m).den : ℕ) : ℤ)), ?_⟩
    ext m
    rw [MvPolynomial.coeff_map, show (D : MvPolynomial σ ℚ) = MvPolynomial.C (D : ℚ) by simp,
      MvPolynomial.coeff_C_mul]
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ q.support
    · rw [Finset.sum_eq_single m]
      · simp only [↓reduceIte, Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
        have hmul : (q.coeff m).den * (D / (q.coeff m).den) = D :=
          Nat.mul_div_cancel' (hdvd m hm)
        have hden_ne : ((q.coeff m).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q.coeff m).den_nz
        calc ((q.coeff m).num : ℚ) * ((D / (q.coeff m).den : ℕ) : ℚ)
            = (((q.coeff m).num : ℚ) / ((q.coeff m).den : ℚ)) *
                (((q.coeff m).den : ℚ) * ((D / (q.coeff m).den : ℕ) : ℚ)) := by
              field_simp
          _ = q.coeff m * (D : ℚ) := by
              rw [Rat.num_div_den, ← Nat.cast_mul, hmul]
          _ = (D : ℚ) * q.coeff m := mul_comm _ _
      · intro b _ hne; simp [hne]
      · intro h; exact (h hm).elim
    · rw [Finset.sum_eq_zero]
      · have h0 : q.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using hm
        rw [h0, mul_zero, map_zero]
      · intro b hb
        have : b ≠ m := fun h => hm (h ▸ hb)
        simp [this]
  choose g hg using hclear
  -- Assemble `D = ∑ x ∈ c.support.attach, g x * fElem x` in `ℤ[X]`.
  have hD_eq :
      (D : MvPolynomial σ ℤ) =
      ∑ x ∈ c.support.attach, g x * fElem x := by
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [map_natCast, map_sum]
    have hterm :
        ∑ x ∈ c.support.attach,
          MvPolynomial.map (Int.castRingHom ℚ) (g x * fElem x) =
        (D : MvPolynomial σ ℚ) *
          ∑ x ∈ c.support.attach,
            πP (c x.1) * MvPolynomial.map (Int.castRingHom ℚ) (fElem x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_mul, hg x, mul_assoc]
    rw [hterm, hrat_sum, mul_one]
  refine ⟨D, hD_pos, ?_⟩
  rw [hD_eq]
  refine Ideal.sum_mem _ fun x _ => ?_
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (hfElem_mem x))

/-! ### Headline theorem 8: Fixed-support Lefschetz transfer -/

/-- **Fixed-support Lefschetz bridge for nontrivial units** (standard Nullstellensatz transfer). -/
theorem lefschetz_nontrivialUnit_fixed_support
    {G : Type*} [Group G] (S T : Finset G)
    (K₀ : Type*) [Field K₀] [CharZero K₀] [IsAlgClosed K₀]
    (h : ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p.Prime ∧
      ∃ (K : Type u) (_ : Field K) (_ : CharP K p)
        (u v : MonoidAlgebra K G),
        u * v = 1 ∧ v * u = 1 ∧ 2 ≤ u.coeff.support.card ∧
        u.coeff.support ⊆ S ∧ v.coeff.support ⊆ T) :
    ∃ (u v : MonoidAlgebra K₀ G),
      u * v = 1 ∧ v * u = 1 ∧ 2 ≤ u.coeff.support.card ∧
      u.coeff.support ⊆ S ∧ v.coeff.support ⊆ T := by
  classical
  -- Step 1: By pigeonhole on the finite set of distinct pairs `(s₁, s₂) ∈ S × S`, some single
  -- distinct pair `(s₁, s₂)` lies in `supp(u)` for arbitrarily large primes `p`.
  let pairs : Finset (S × S) := (Finset.univ : Finset (S × S)).filter (fun q => q.1 ≠ q.2)
  have hpigeon : ∃ q ∈ pairs, ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p.Prime ∧
      ∃ (K : Type u) (_ : Field K) (_ : CharP K p)
        (u v : MonoidAlgebra K G),
        u * v = 1 ∧ v * u = 1 ∧
        u.coeff q.1.1 ≠ 0 ∧ u.coeff q.2.1 ≠ 0 ∧
        u.coeff.support ⊆ S ∧ v.coeff.support ⊆ T := by
    by_contra hnone
    push Not at hnone
    choose bound hbound using hnone
    let M : ℕ := (pairs.attach.sup fun q => bound q.1 q.2) + 1
    obtain ⟨p, hpM, hpPrime, K, hField, hCharP, u, v, huv, hvu, hcard, hS, hT⟩ := h M
    obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < u.coeff.support.card)
    let q : S × S := (⟨a₁, hS ha₁⟩, ⟨a₂, hS ha₂⟩)
    have hq_mem : q ∈ pairs := by
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, q]
      intro heq
      exact hne (congrArg Subtype.val heq)
    have hle : bound q hq_mem ≤ M := by
      have h1 : bound q hq_mem ≤ pairs.attach.sup (fun r => bound r.1 r.2) :=
        Finset.le_sup (f := fun r : { r // r ∈ pairs } => bound r.1 r.2)
          (Finset.mem_attach pairs ⟨q, hq_mem⟩)
      omega
    exact hbound q hq_mem p (le_trans hle hpM) hpPrime K hField hCharP u v huv hvu
      (Finsupp.mem_support_iff.mp ha₁) (Finsupp.mem_support_iff.mp ha₂) hS hT
  obtain ⟨⟨s₁, s₂⟩, hq_mem, hinf⟩ := hpigeon
  have hs_ne : s₁.1 ≠ s₂.1 := by
    have := (Finset.mem_filter.mp hq_mem).2
    exact fun h => this (Subtype.ext h)
  -- Step 2: Form the polynomial system `F ⊆ ℤ[UnitVar S T]`.
  let G_uv : Finset G := (S.product T).image (fun p => p.1 * p.2) ∪ {1}
  let G_vu : Finset G := (T.product S).image (fun p => p.1 * p.2) ∪ {1}
  let F : Set (MvPolynomial (UnitVar S T) ℤ) :=
    (polyUV S T '' (G_uv : Set G)) ∪ (polyVU S T '' (G_vu : Set G)) ∪ {polyRabin s₁ s₂}
  -- Step 3: Show the ideal `I = span(F_K₀)` in `K₀[UnitVar S T]` is proper.
  let I : Ideal (MvPolynomial (UnitVar S T) K₀) :=
    Ideal.span (MvPolynomial.map (Int.castRingHom K₀) '' F)
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial (UnitVar S T) K₀) ∈ I := htop ▸ Submodule.mem_top
    obtain ⟨D, hD_pos, hD_mem⟩ := exists_pos_nat_mem_ideal_of_one_mem_map F h1
    obtain ⟨p, hpD, hpPrime, K, hField, hCharP, u, v, huv, hvu, hu1, hu2, hS, hT⟩ := hinf (D + 1)
    let : Field K := hField
    let : CharP K p := hCharP
    let φ : UnitVar S T → K := fun
      | UnitVar.uVar s => u.coeff s.1
      | UnitVar.vVar t => v.coeff t.1
      | UnitVar.rabin => (u.coeff s₁.1 * u.coeff s₂.1)⁻¹
    have hevalU : evalU φ = u := by
      apply MonoidAlgebra.coeff_injective
      ext g
      rw [coeff_evalU]
      split_ifs with hg
      · rfl
      · by_contra hnz
        exact hg (hS (Finsupp.mem_support_iff.mpr (Ne.symm hnz)))
    have hevalV : evalV φ = v := by
      apply MonoidAlgebra.coeff_injective
      ext g
      rw [coeff_evalV]
      split_ifs with hg
      · rfl
      · by_contra hnz
        exact hg (hT (Finsupp.mem_support_iff.mpr (Ne.symm hnz)))
    have hvanish : ∀ f ∈ F, MvPolynomial.aeval φ f = 0 := by
      intro f hf
      rcases hf with (⟨g, _, rfl⟩ | ⟨g, _, rfl⟩) | rfl
      · rw [eval_polyUV, hevalU, hevalV, huv, sub_self, MonoidAlgebra.coeff_zero,
          Finsupp.zero_apply]
      · rw [eval_polyVU, hevalV, hevalU, hvu, sub_self, MonoidAlgebra.coeff_zero,
          Finsupp.zero_apply]
      · dsimp only [polyRabin, φ]
        rw [map_sub, map_mul, map_mul, map_one, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
          MvPolynomial.aeval_X, mul_assoc, inv_mul_cancel₀ (mul_ne_zero hu1 hu2), sub_self]
    -- Since `D ∈ Ideal.span F`, evaluating at `φ` gives `(D : K) = 0`, contradicting `p > D`.
    have hD_zero : MvPolynomial.aeval φ (D : MvPolynomial (UnitVar S T) ℤ) = 0 := by
      have hle : Ideal.span F ≤ RingHom.ker (MvPolynomial.aeval φ).toRingHom :=
        Ideal.span_le.mpr fun f hf => hvanish f hf
      exact hle hD_mem
    simp only [map_natCast] at hD_zero
    have hdvd : p ∣ D := (CharP.cast_eq_zero_iff K p D).mp hD_zero
    have hle : p ≤ D := Nat.le_of_dvd hD_pos hdvd
    omega
  -- Step 4: By Hilbert's Nullstellensatz in Mathlib, `zeroLocus K₀ I` is nonempty!
  have hnonempty : (MvPolynomial.zeroLocus K₀ I).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hrad : I.radical = ⊤ := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K₀) I, hempty,
        MvPolynomial.vanishingIdeal_empty]
    have h1rad : (1 : MvPolynomial (UnitVar S T) K₀) ∈ I.radical := hrad ▸ Submodule.mem_top
    obtain ⟨n, hn⟩ := h1rad
    rw [one_pow] at hn
    exact hI_ne_top (Ideal.eq_top_of_isUnit_mem I hn isUnit_one)
  obtain ⟨φ, hφ⟩ := hnonempty
  -- Step 5: Read off the nontrivial unit pair `(evalU φ, evalV φ)` in `K₀[G]`.
  have hφF : ∀ f ∈ F, MvPolynomial.aeval φ f = 0 := by
    intro f hf
    have hmem : MvPolynomial.map (Int.castRingHom K₀) f ∈ I :=
      Ideal.subset_span ⟨f, hf, rfl⟩
    have h0 := hφ (MvPolynomial.map (Int.castRingHom K₀) f) hmem
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] at h0
    have hhom : (algebraMap K₀ K₀).comp (Int.castRingHom K₀) = algebraMap ℤ K₀ :=
      Subsingleton.elim _ _
    rw [hhom] at h0
    simpa [MvPolynomial.aeval_def] using h0
  refine ⟨evalU φ, evalV φ, ?_, ?_, ?_, ?_, ?_⟩
  · apply MonoidAlgebra.coeff_injective
    ext g
    by_cases hg : g ∈ G_uv
    · have h0 := hφF (polyUV S T g) (Or.inl (Or.inl ⟨g, hg, rfl⟩))
      rw [eval_polyUV, MonoidAlgebra.coeff_sub] at h0
      exact sub_eq_zero.mp h0
    · have hg1 : g ≠ 1 := fun h => hg (Finset.mem_union_right _ (by simp [h]))
      rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply,
        ite_eq_right (Ne.symm hg1)]
      dsimp only [evalU, evalV]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single]
      rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right]
      intro hst
      apply hg
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(s.1, t.1), Finset.mem_product.mpr ⟨s.2, t.2⟩, hst⟩)
  · apply MonoidAlgebra.coeff_injective
    ext g
    by_cases hg : g ∈ G_vu
    · have h0 := hφF (polyVU S T g) (Or.inl (Or.inr ⟨g, hg, rfl⟩))
      rw [eval_polyVU, MonoidAlgebra.coeff_sub] at h0
      exact sub_eq_zero.mp h0
    · have hg1 : g ≠ 1 := fun h => hg (Finset.mem_union_right _ (by simp [h]))
      rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply,
        ite_eq_right (Ne.symm hg1)]
      dsimp only [evalU, evalV]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single]
      rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right]
      intro hts
      apply hg
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(t.1, s.1), Finset.mem_product.mpr ⟨t.2, s.2⟩, hts⟩)
  · have hrab := hφF (polyRabin s₁ s₂) (Or.inr rfl)
    dsimp only [polyRabin] at hrab
    rw [map_sub, map_mul, map_mul, map_one, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X, sub_eq_zero] at hrab
    have h1 : φ (UnitVar.uVar s₁) ≠ 0 := by
      intro h0; rw [h0, mul_zero, zero_mul] at hrab; exact zero_ne_one hrab
    have h2 : φ (UnitVar.uVar s₂) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hrab; exact zero_ne_one hrab
    have hm1 : s₁.1 ∈ (evalU φ).coeff.support := by
      rw [Finsupp.mem_support_iff, coeff_evalU, dite_eq_left s₁.2]; exact h1
    have hm2 : s₂.1 ∈ (evalU φ).coeff.support := by
      rw [Finsupp.mem_support_iff, coeff_evalU, dite_eq_left s₂.2]; exact h2
    exact Finset.one_lt_card.mpr ⟨s₁.1, hm1, s₂.1, hm2, hs_ne⟩
  · intro g hg
    by_contra hnot
    have h0 : (evalU φ).coeff g = 0 := by rw [coeff_evalU, dite_eq_right hnot]
    exact Finsupp.mem_support_iff.mp hg h0
  · intro g hg
    by_contra hnot
    have h0 : (evalV φ).coeff g = 0 := by rw [coeff_evalV, dite_eq_right hnot]
    exact Finsupp.mem_support_iff.mp hg h0

end Units0.Proved
