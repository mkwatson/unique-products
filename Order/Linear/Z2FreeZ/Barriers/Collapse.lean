/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Linear.Z2FreeZ.CoprodWord
public import Order.Linear.Z2FreeZ.RankOne
public import Order.Linear.Z2FreeZ.Barriers.Statement

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Universal Nielsen-shifted quasi-transvection collapse and `D = 81` witness (Theorems 1–2)

Proves:
* **Theorem 1 (`nielsen_shifted_transvection_trace_product_obstruction`)**: any homomorphism
  `φ : ℤ² * ℤ →* SL₃(ℚ)` mapping a Nielsen-shifted power `(inr r * inl u₀)^m` (`r, m ≠ 0`) to a
  rank-1 transvection `I + v ⊗ ψ` (`ψ ⬝ᵥ v = 0`) whose trace-product invariant
  `P = (ψ ⬝ᵥ D v)(ψ ⬝ᵥ D⁻¹ v)` for some nontrivial `D = φ (inl u)` lies in
  `{0, ±1, ±2, ±3}` fails to be injective.
* **Theorem 2 (`cubic81_irred_nielsen_shift_collapse`)**: for the norm-1 unit group of
  `ℚ(2 cos(2π/9))` (`D = 81`) and `cubicB81`, `(sl3MapMatrix ℚ cubicB81).charpoly = X³ + X - 1`
  is irreducible over `ℚ`, `cubicB81 * cubicA81 = I - 4 E₁₀`, and `cubic81IrredHom` is not
  injective.
-/

@[expose] public section

namespace Z2Z2.Collapse

open Matrix Polynomial Z2Z Z2Z.CoprodWord Z2Z.RankOne

/-! ### Injective Nielsen and scaling endomorphisms of `Z2FreeZ` -/

/-- Scaling the `ℤ` factor of `Z2FreeZ = ℤ² * ℤ` by `k : ℤ` (`inl u ↦ inl u`, `inr n ↦ inr (k * n)`). -/
private def coprodScaleInr (k : ℤ) : Z2FreeZ →* Z2FreeZ :=
  Monoid.Coprod.lift Monoid.Coprod.inl
    (Monoid.Coprod.inr.comp
      { toFun := fun n => Multiplicative.ofAdd (k * Multiplicative.toAdd n)
        map_one' := by simp
        map_mul' := fun a b => by
          change Multiplicative.ofAdd (k * (Multiplicative.toAdd a + Multiplicative.toAdd b)) =
            Multiplicative.ofAdd (k * Multiplicative.toAdd a) *
              Multiplicative.ofAdd (k * Multiplicative.toAdd b)
          rw [mul_add, ofAdd_add] })

private lemma coprodScaleInr_inl (k : ℤ) (u : Multiplicative (ℤ × ℤ)) :
    coprodScaleInr k (Monoid.Coprod.inl u) = Monoid.Coprod.inl u := by
  simp [coprodScaleInr]

private lemma coprodScaleInr_inr (k : ℤ) (n : ℤ) :
    coprodScaleInr k (Monoid.Coprod.inr (Multiplicative.ofAdd n)) =
      Monoid.Coprod.inr (Multiplicative.ofAdd (k * n)) := by
  simp [coprodScaleInr]

private lemma coprodScaleInr_injective {k : ℤ} (hk : k ≠ 0) :
    Function.Injective (coprodScaleInr k) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  by_contra hx1
  let w := Z2Z.CoprodWord.toWord x
  have hne : w.toList ≠ [] := by
    intro hnil
    apply hx1
    exact (toWord_eq_empty_iff (x := x)).mp (Monoid.CoprodI.Word.ext hnil)
  let mapLetter : (Σ b : Bool, BoolFamily (Multiplicative (ℤ × ℤ)) (Multiplicative ℤ) b) →
      (Σ b : Bool, BoolFamily (Multiplicative (ℤ × ℤ)) (Multiplicative ℤ) b)
    | ⟨true, g⟩ => ⟨true, g⟩
    | ⟨false, h⟩ => ⟨false, Multiplicative.ofAdd (k * Multiplicative.toAdd h)⟩
  let l' := w.toList.map mapLetter
  have hne' : l' ≠ [] := by simp [l', hne]
  have hne1' : ∀ y ∈ l', y.2 ≠ 1 := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
    have hz1 := w.ne_one z hz
    rcases z with ⟨b, m⟩
    cases b with
    | true => exact hz1
    | false =>
      intro h1
      have hmul0 : k * Multiplicative.toAdd m = 0 := congrArg Multiplicative.toAdd h1
      have hm0 : Multiplicative.toAdd m = 0 := (mul_eq_zero.mp hmul0).resolve_left hk
      exact hz1 (by
        change m = Multiplicative.ofAdd 0
        rw [← hm0]; rfl)
  have hchain' : l'.IsChain (fun a b => a.1 ≠ b.1) := by
    have hfst : ∀ z, (mapLetter z).1 = z.1 := by
      rintro ⟨b, m⟩; cases b <;> rfl
    have hmap_chain : ∀ ls : List (Σ b : Bool, BoolFamily (Multiplicative (ℤ × ℤ)) (Multiplicative ℤ) b),
        ls.IsChain (fun a b => a.1 ≠ b.1) →
        (ls.map mapLetter).IsChain (fun a b => a.1 ≠ b.1) := by
      intro ls
      induction ls with
      | nil => intro _; simp
      | cons a tl ih =>
        cases tl with
        | nil => intro _; simp
        | cons b rest =>
          intro h
          cases h with
          | cons_cons hab hrest =>
            exact List.IsChain.cons_cons (by rw [hfst, hfst]; exact hab) (ih hrest)
    exact hmap_chain w.toList w.chain_ne
  have hprod_ne : (l'.map fun y => match y with
      | ⟨true, g⟩ => Monoid.Coprod.inl g
      | ⟨false, h⟩ => Monoid.Coprod.inr h).prod ≠ 1 := by
    have h := prod_ne_one_of_alternating (G := Multiplicative (ℤ × ℤ)) (H := Multiplicative ℤ)
      l' hne' hne1' hchain'
    convert h using 2
    congr 1
    funext ⟨b, m⟩; cases b <;> rfl
  have hprod_eq : (l'.map fun y => match y with
      | ⟨true, g⟩ => Monoid.Coprod.inl g
      | ⟨false, h⟩ => Monoid.Coprod.inr h).prod = coprodScaleInr k x := by
    have hx_eq : x = (w.toList.map fun z => match z with
        | ⟨true, g⟩ => Monoid.Coprod.inl g
        | ⟨false, h⟩ => Monoid.Coprod.inr h).prod := by
      have hof := ofWord_toWord x
      rw [← hof]
      apply (coprodEquivCoprodI _ _).injective
      simp only [ofWord, Monoid.CoprodI.Word.prod, map_list_prod, List.map_map]
      congr 1
      apply List.map_congr_left
      rintro ⟨b, m⟩ _
      cases b <;> simp
    conv_rhs => rw [hx_eq]
    rw [map_list_prod, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨b, m⟩ _
    cases b with
    | true => simp [mapLetter, coprodScaleInr]
    | false => simp [mapLetter, coprodScaleInr]
  exact hprod_ne (hprod_eq.trans hx)

/-- Nielsen shift automorphism of `Z2FreeZ`: `inl u ↦ inl u`, `inr 1 ↦ inr 1 * inl u₀`. -/
private def coprodNielsenShift (u₀ : Multiplicative (ℤ × ℤ)) : Z2FreeZ →* Z2FreeZ :=
  Monoid.Coprod.lift Monoid.Coprod.inl
    { toFun := fun n => (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ)) *
          Monoid.Coprod.inl u₀) ^ Multiplicative.toAdd n
      map_one' := by simp
      map_mul' := fun a b => _root_.zpow_add _ _ _ }

private lemma coprodNielsenShift_inl (u₀ u : Multiplicative (ℤ × ℤ)) :
    coprodNielsenShift u₀ (Monoid.Coprod.inl u) = Monoid.Coprod.inl u := by
  simp [coprodNielsenShift]

private lemma coprodNielsenShift_inr (u₀ : Multiplicative (ℤ × ℤ)) (n : ℤ) :
    coprodNielsenShift u₀ (Monoid.Coprod.inr (Multiplicative.ofAdd n)) =
      (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ)) * Monoid.Coprod.inl u₀) ^ n := by
  simp [coprodNielsenShift]

private lemma coprodNielsenShift_injective (u₀ : Multiplicative (ℤ × ℤ)) :
    Function.Injective (coprodNielsenShift u₀) := by
  have hcomp : (coprodNielsenShift u₀⁻¹).comp (coprodNielsenShift u₀) = MonoidHom.id Z2FreeZ := by
    apply Monoid.Coprod.hom_ext
    · apply MonoidHom.ext; intro u; simp [coprodNielsenShift]
    · apply MonoidHom.ext; intro n
      change coprodNielsenShift u₀⁻¹
          ((Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ)) * Monoid.Coprod.inl u₀) ^
            Multiplicative.toAdd n) = Monoid.Coprod.inr n
      rw [map_zpow, map_mul, coprodNielsenShift_inr, coprodNielsenShift_inl, zpow_one,
        mul_assoc, ← MonoidHom.map_mul, inv_mul_cancel, MonoidHom.map_one, mul_one]
      have hpow : ∀ k : ℤ,
          (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ)) : Z2FreeZ) ^ k =
            Monoid.Coprod.inr (Multiplicative.ofAdd k) := by
        intro k
        rw [← map_zpow]
        congr 1
        change (Multiplicative.ofAdd (1 : ℤ)) ^ k = Multiplicative.ofAdd k
        rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
      exact hpow (Multiplicative.toAdd n)
  exact Function.LeftInverse.injective (fun x => by
    have := congrArg (fun f : Z2FreeZ →* Z2FreeZ => f x) hcomp
    simpa using this)

/-! ### Alternating `(X, Y)` words in `Z2FreeZ` -/

/-- Any nonempty product of blocks `inr a * (inl u * inr b * inl u⁻¹)` with `u ≠ 1` and
`a, b ≠ 0` is nontrivial in `Z2FreeZ`. -/
private lemma xyPairs_prod_ne_one (u : Multiplicative (ℤ × ℤ)) (hu : u ≠ 1)
    (pairs : List (ℤ × ℤ)) (hne : pairs ≠ [])
    (hnz : ∀ p ∈ pairs, p.1 ≠ 0 ∧ p.2 ≠ 0) :
    (pairs.map fun p =>
      Monoid.Coprod.inr (Multiplicative.ofAdd p.1) *
      (Monoid.Coprod.inl u * Monoid.Coprod.inr (Multiplicative.ofAdd p.2) *
        Monoid.Coprod.inl u⁻¹)).prod ≠ 1 := by
  let block : ℤ × ℤ → List (Σ b : Bool, BoolFamily (Multiplicative (ℤ × ℤ)) (Multiplicative ℤ) b) :=
    fun p => [⟨false, Multiplicative.ofAdd p.1⟩, ⟨true, u⟩,
              ⟨false, Multiplicative.ofAdd p.2⟩, ⟨true, u⁻¹⟩]
  let l := pairs.flatMap block
  have hl_ne : l ≠ [] := by
    cases pairs with
    | nil => exact (hne rfl).elim
    | cons p ps => simp [l, block]
  have hl_ne1 : ∀ x ∈ l, x.2 ≠ 1 := by
    intro x hx
    rcases List.mem_flatMap.mp hx with ⟨p, hp, hxp⟩
    obtain ⟨ha, hb⟩ := hnz p hp
    simp only [block, List.mem_cons, List.not_mem_nil, or_false] at hxp
    rcases hxp with rfl | rfl | rfl | rfl
    · exact fun h => ha (congrArg Multiplicative.toAdd h)
    · exact hu
    · exact fun h => hb (congrArg Multiplicative.toAdd h)
    · exact inv_ne_one.mpr hu
  have hl_chain : l.IsChain (fun a b => a.1 ≠ b.1) := by
    have haux : ∀ ps : List (ℤ × ℤ),
        (ps.flatMap block).IsChain (fun a b => a.1 ≠ b.1) := by
      intro ps
      induction ps with
      | nil => simp
      | cons p ps ih =>
        cases ps with
        | nil => simp [block]
        | cons q qs =>
          simp only [List.flatMap_cons, block, List.cons_append, List.nil_append] at ih ⊢
          refine List.IsChain.cons_cons (by simp)
            (List.IsChain.cons_cons (by simp)
              (List.IsChain.cons_cons (by simp)
                (List.IsChain.cons_cons (by simp) ih)))
    exact haux pairs
  have hprod_eq : ∀ ps : List (ℤ × ℤ),
      ((ps.flatMap block).map fun x => match x with
        | ⟨true, g⟩ => Monoid.Coprod.inl g
        | ⟨false, h⟩ => Monoid.Coprod.inr h).prod =
      (ps.map fun p =>
        Monoid.Coprod.inr (Multiplicative.ofAdd p.1) *
        (Monoid.Coprod.inl u * Monoid.Coprod.inr (Multiplicative.ofAdd p.2) *
          Monoid.Coprod.inl u⁻¹)).prod := by
    intro ps
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
        List.prod_cons]
      rw [ih]
      simp only [block, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        mul_assoc]
  rw [← hprod_eq pairs]
  have h := prod_ne_one_of_alternating (G := Multiplicative (ℤ × ℤ)) (H := Multiplicative ℤ)
    l hl_ne hl_ne1 hl_chain
  convert h using 2
  congr 1
  funext ⟨b, m⟩; cases b <;> rfl

/-! ### 5-dimensional transvection-pair algebra identities for `P ∈ {0, 1, 2, 3}` -/

private lemma transvection_rel_zero {R : Type*} [Ring R] {E F : R}
    (hE2 : E * E = 0) (hF2 : F * F = 0) (hEFE : E * F * E = 0) (hFEF : F * E * F = 0) :
    (1 + E) * (1 + F) * (1 - E) * (1 - F) *
      (1 - E) * (1 + F) * (1 + E) * (1 - F) = 1 := by
  have hC : (1 + E) * (1 + F) * (1 - E) * (1 - F) = 1 + E * F - F * E := by
    have h1 : (1 + E) * (1 + F) = 1 + E + F + E * F := by noncomm_ring
    have h2 : (1 - E) * (1 - F) = 1 - E - F + E * F := by noncomm_ring
    calc (1 + E) * (1 + F) * (1 - E) * (1 - F)
        = ((1 + E) * (1 + F)) * ((1 - E) * (1 - F)) := by simp only [mul_assoc]
      _ = (1 + E + F + E * F) * (1 - E - F + E * F) := by rw [h1, h2]
      _ = 1 + E * F - F * E - E * E - F * F + E * (E * F) + F * (E * F)
          - (E * F) * E - (E * F) * F + (E * F) * (E * F) := by noncomm_ring
      _ = 1 + E * F - F * E := by
          have hEEF : E * (E * F) = 0 := by rw [← mul_assoc, hE2, zero_mul]
          have hEFF : (E * F) * F = 0 := by rw [mul_assoc, hF2, mul_zero]
          have hEFEF : (E * F) * (E * F) = 0 := by rw [← mul_assoc, hEFE, zero_mul]
          rw [hE2, hF2, hEEF, ← mul_assoc F E F, hFEF, hEFE, hEFF, hEFEF]; abel
  have hCinv : (1 + F) * (1 + E) * (1 - F) = (1 - E * F + F * E) * (1 + E) := by
    have h1 : (1 + F) * (1 + E) = 1 + F + E + F * E := by noncomm_ring
    calc (1 + F) * (1 + E) * (1 - F)
        = (1 + F + E + F * E) * (1 - F) := by rw [h1]
      _ = 1 + E - E * F + F * E - F * F - (F * E) * F := by noncomm_ring
      _ = 1 + E - E * F + F * E := by rw [hF2, hFEF]; abel
      _ = (1 - E * F + F * E) * (1 + E) := by
          have hFEE : (F * E) * E = 0 := by rw [mul_assoc, hE2, mul_zero]
          calc 1 + E - E * F + F * E
              = 1 + E - E * F + F * E - (E * F) * E + (F * E) * E := by
                rw [hEFE, hFEE]; abel
            _ = (1 - E * F + F * E) * (1 + E) := by noncomm_ring
  have hcomm : (1 + E * F - F * E) * (1 - E) = (1 - E) * (1 + E * F - F * E) := by
    have hEEF : E * (E * F) = 0 := by rw [← mul_assoc, hE2, zero_mul]
    have hFEE : (F * E) * E = 0 := by rw [mul_assoc, hE2, mul_zero]
    calc (1 + E * F - F * E) * (1 - E)
        = 1 - E + E * F - F * E - (E * F) * E + (F * E) * E := by noncomm_ring
      _ = 1 - E + E * F - F * E := by rw [hEFE, hFEE]; abel
      _ = 1 - E + E * F - F * E - E * (E * F) + E * (F * E) := by
          rw [hEEF, ← mul_assoc, hEFE]; abel
      _ = (1 - E) * (1 + E * F - F * E) := by noncomm_ring
  have hCCinv : (1 + E * F - F * E) * (1 - E * F + F * E) = 1 := by
    have hEFEF : (E * F) * (E * F) = 0 := by rw [← mul_assoc, hEFE, zero_mul]
    have hFEFE : (F * E) * (F * E) = 0 := by rw [← mul_assoc, hFEF, zero_mul]
    have hEFFE : (E * F) * (F * E) = 0 := by
      calc (E * F) * (F * E) = E * (F * F) * E := by simp only [mul_assoc]
        _ = 0 := by rw [hF2, mul_zero, zero_mul]
    have hFEEF : (F * E) * (E * F) = 0 := by
      calc (F * E) * (E * F) = F * (E * E) * F := by simp only [mul_assoc]
        _ = 0 := by rw [hE2, mul_zero, zero_mul]
    calc (1 + E * F - F * E) * (1 - E * F + F * E)
        = 1 - (E * F) * (E * F) + (E * F) * (F * E) + (F * E) * (E * F) -
            (F * E) * (F * E) := by noncomm_ring
      _ = 1 := by rw [hEFEF, hEFFE, hFEEF, hFEFE]; abel
  have hEinv : (1 - E) * (1 + E) = 1 := by
    calc (1 - E) * (1 + E) = 1 - E * E := by noncomm_ring
      _ = 1 := by rw [hE2, sub_zero]
  calc (1 + E) * (1 + F) * (1 - E) * (1 - F) * (1 - E) * (1 + F) * (1 + E) * (1 - F)
      = ((1 + E) * (1 + F) * (1 - E) * (1 - F)) * (1 - E) *
          ((1 + F) * (1 + E) * (1 - F)) := by simp only [mul_assoc]
    _ = (1 + E * F - F * E) * (1 - E) * ((1 - E * F + F * E) * (1 + E)) := by rw [hC, hCinv]
    _ = (1 - E) * ((1 + E * F - F * E) * (1 - E * F + F * E)) * (1 + E) := by
        rw [hcomm]; simp only [mul_assoc]
    _ = (1 - E) * (1 + E) := by rw [hCCinv, mul_one]
    _ = 1 := hEinv

private lemma transvection_rel_one {R : Type*} [Ring R] {E F : R}
    (hE2 : E * E = 0) (hF2 : F * F = 0) (hEFE : E * F * E = E) (hFEF : F * E * F = F) :
    (1 + E) * (1 - F) * (1 + E) * (1 + F) * (1 - E) * (1 + F) = 1 := by
  have hbraid : (1 + E) * (1 - F) * (1 + E) = (1 - F) * (1 + E) * (1 - F) := by
    have hL : (1 + E) * (1 - F) * (1 + E) = 1 + E - F - E * F - F * E := by
      calc (1 + E) * (1 - F) * (1 + E)
          = 1 + 2 * E - F - E * F - F * E + E * E - E * F * E := by noncomm_ring
        _ = 1 + E - F - E * F - F * E := by rw [hE2, hEFE]; noncomm_ring
    have hR : (1 - F) * (1 + E) * (1 - F) = 1 + E - F - E * F - F * E := by
      calc (1 - F) * (1 + E) * (1 - F)
          = 1 + E - 2 * F - E * F - F * E + F * F + F * E * F := by noncomm_ring
        _ = 1 + E - F - E * F - F * E := by rw [hF2, hFEF]; noncomm_ring
    rw [hL, hR]
  have hEinv : (1 + E) * (1 - E) = 1 := by
    calc (1 + E) * (1 - E) = 1 - E * E := by noncomm_ring
      _ = 1 := by rw [hE2, sub_zero]
  have hFinv : (1 - F) * (1 + F) = 1 := by
    calc (1 - F) * (1 + F) = 1 - F * F := by noncomm_ring
      _ = 1 := by rw [hF2, sub_zero]
  calc (1 + E) * (1 - F) * (1 + E) * (1 + F) * (1 - E) * (1 + F)
      = ((1 + E) * (1 - F) * (1 + E)) * (1 + F) * (1 - E) * (1 + F) := by simp only [mul_assoc]
    _ = ((1 - F) * (1 + E) * (1 - F)) * (1 + F) * (1 - E) * (1 + F) := by rw [hbraid]
    _ = (1 - F) * (1 + E) * ((1 - F) * (1 + F)) * (1 - E) * (1 + F) := by simp only [mul_assoc]
    _ = (1 - F) * ((1 + E) * (1 - E)) * (1 + F) := by rw [hFinv, mul_one]; simp only [mul_assoc]
    _ = (1 - F) * (1 + F) := by rw [hEinv, mul_one]
    _ = 1 := hFinv

private lemma transvection_rel_two {R : Type*} [Ring R] {E F : R}
    (hE2 : E * E = 0) (hF2 : F * F = 0) (hEFE : E * F * E = 2 * E) (hFEF : F * E * F = 2 * F) :
    ((1 + E) * (1 - F)) ^ 4 = 1 := by
  have hsq : ((1 + E) * (1 - F)) ^ 2 = 1 - E * F - F * E := by
    have h1 : (1 + E) * (1 - F) = 1 + E - F - E * F := by noncomm_ring
    have hEEF : E * (E * F) = 0 := by rw [← mul_assoc, hE2, zero_mul]
    have hEFF : (E * F) * F = 0 := by rw [mul_assoc, hF2, mul_zero]
    have hEFEF : (E * F) * (E * F) = 2 * (E * F) := by
      calc (E * F) * (E * F) = (E * F * E) * F := by simp only [mul_assoc]
        _ = (2 * E) * F := by rw [hEFE]
        _ = 2 * (E * F) := by noncomm_ring
    rw [sq, h1]
    calc (1 + E - F - E * F) * (1 + E - F - E * F)
        = 1 + 2 * E - 2 * F - 3 * (E * F) - F * E + E * E + F * F - E * (E * F)
          + F * E * F - E * F * E + (E * F) * F + (E * F) * (E * F) := by noncomm_ring
      _ = 1 - E * F - F * E := by
          rw [hE2, hF2, hEEF, hFEF, hEFE, hEFF, hEFEF]; noncomm_ring
  have hEFEF : (E * F) * (E * F) = 2 * (E * F) := by
    calc (E * F) * (E * F) = (E * F * E) * F := by simp only [mul_assoc]
      _ = (2 * E) * F := by rw [hEFE]
      _ = 2 * (E * F) := by noncomm_ring
  have hFEFE : (F * E) * (F * E) = 2 * (F * E) := by
    calc (F * E) * (F * E) = (F * E * F) * E := by simp only [mul_assoc]
      _ = (2 * F) * E := by rw [hFEF]
      _ = 2 * (F * E) := by noncomm_ring
  have hEFFE : (E * F) * (F * E) = 0 := by
    calc (E * F) * (F * E) = E * (F * F) * E := by simp only [mul_assoc]
      _ = 0 := by rw [hF2, mul_zero, zero_mul]
  have hFEEF : (F * E) * (E * F) = 0 := by
    calc (F * E) * (E * F) = F * (E * E) * F := by simp only [mul_assoc]
      _ = 0 := by rw [hE2, mul_zero, zero_mul]
  have h4 : ((1 + E) * (1 - F)) ^ 4 = (((1 + E) * (1 - F)) ^ 2) ^ 2 := by
    rw [← pow_mul]
  rw [h4, hsq, sq]
  calc (1 - E * F - F * E) * (1 - E * F - F * E)
      = 1 - 2 * (E * F) - 2 * (F * E) + (E * F) * (E * F) + (E * F) * (F * E) +
          (F * E) * (E * F) + (F * E) * (F * E) := by noncomm_ring
    _ = 1 := by rw [hEFEF, hEFFE, hFEEF, hFEFE]; noncomm_ring

private lemma transvection_rel_three {R : Type*} [Ring R] {E F : R}
    (hE2 : E * E = 0) (hF2 : F * F = 0) (hEFE : E * F * E = 3 * E) (hFEF : F * E * F = 3 * F) :
    ((1 + E) * (1 - F)) ^ 3 = 1 := by
  have h1 : (1 + E) * (1 - F) = 1 + E - F - E * F := by noncomm_ring
  have hEEF : E * (E * F) = 0 := by rw [← mul_assoc, hE2, zero_mul]
  have hEFF : (E * F) * F = 0 := by rw [mul_assoc, hF2, mul_zero]
  have hFEE : (F * E) * E = 0 := by rw [mul_assoc, hE2, mul_zero]
  have hFEEF : (F * E) * (E * F) = 0 := by
    calc (F * E) * (E * F) = F * (E * E) * F := by simp only [mul_assoc]
      _ = 0 := by rw [hE2, mul_zero, zero_mul]
  have hEFEF : (E * F) * (E * F) = 3 * (E * F) := by
    calc (E * F) * (E * F) = (E * F * E) * F := by simp only [mul_assoc]
      _ = (3 * E) * F := by rw [hEFE]
      _ = 3 * (E * F) := by noncomm_ring
  have hsq : ((1 + E) * (1 - F)) ^ 2 = 1 - E + F - F * E := by
    rw [sq, h1]
    calc (1 + E - F - E * F) * (1 + E - F - E * F)
        = 1 + 2 * E - 2 * F - 3 * (E * F) - F * E + E * E + F * F - E * (E * F)
          + F * E * F - E * F * E + (E * F) * F + (E * F) * (E * F) := by noncomm_ring
      _ = 1 - E + F - F * E := by
          rw [hE2, hF2, hEEF, hFEF, hEFE, hEFF, hEFEF]; noncomm_ring
  rw [pow_succ, hsq, h1]
  calc (1 - E + F - F * E) * (1 + E - F - E * F)
      = 1 - E * E + E * (E * F) - F * F - F * (E * F) - (F * E) * E +
          (F * E) * F + (F * E) * (E * F) := by noncomm_ring
    _ = 1 := by
        rw [hE2, hF2, hEEF, hFEE, hFEEF, ← mul_assoc F E F, hFEF]
        noncomm_ring

/-! ### Rank-1 matrix algebra for `E = v ⊗ ψ` and `F = D E D⁻¹` -/

private lemma vecMulVec_mul_vecMulVec {R : Type*} [CommRing R] (v ψ w η : Fin 3 → R) :
    Matrix.vecMulVec v ψ * Matrix.vecMulVec w η =
      (dotProduct ψ w) • Matrix.vecMulVec v η := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct, Fin.sum_univ_three]
  ring

private lemma conj_vecMulVec (D : Matrix.SpecialLinearGroup (Fin 3) ℚ) (v ψ : Fin 3 → ℚ) :
    (D : Matrix (Fin 3) (Fin 3) ℚ) * Matrix.vecMulVec v ψ *
        ((D⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) =
      Matrix.vecMulVec ((D : Matrix (Fin 3) (Fin 3) ℚ).mulVec v)
        (((D⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ)ᵀ.mulVec ψ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Fin.sum_univ_three]
  ring

/-! ### Theorem 1: Universal Nielsen-shifted quasi-transvection trace-product collapse -/

/-- **Theorem 1 (Universal Nielsen-shifted quasi-transvection trace-product collapse)**. -/
theorem nielsen_shifted_transvection_trace_product_obstruction
    (φ : Z2FreeZ →* Matrix.SpecialLinearGroup (Fin 3) ℚ)
    (r m : ℤ) (hr : r ≠ 0) (hm : m ≠ 0)
    (u₀ : Multiplicative (ℤ × ℤ))
    (v ψ : Fin 3 → ℚ) (horth : dotProduct ψ v = 0)
    (htransv :
      (φ ((Monoid.Coprod.inr (Multiplicative.ofAdd r) * Monoid.Coprod.inl u₀) ^ m) :
        Matrix (Fin 3) (Fin 3) ℚ) = 1 + Matrix.vecMulVec v ψ)
    (u : Multiplicative (ℤ × ℤ)) (hu : u ≠ 1)
    (hP :
      dotProduct ψ ((φ (Monoid.Coprod.inl u) : Matrix (Fin 3) (Fin 3) ℚ).mulVec v) *
      dotProduct ψ ((φ (Monoid.Coprod.inl u⁻¹) : Matrix (Fin 3) (Fin 3) ℚ).mulVec v)
        ∈ ({0, 1, -1, 2, -2, 3, -3} : Set ℚ)) :
    ¬ Function.Injective φ := by
  intro hφ
  -- Step 1: Pull back `φ` along the injective endomorphism `ι : Z2FreeZ →* Z2FreeZ`
  -- sending `inl w ↦ inl w` and `inr 1 ↦ (inr r * inl u₀)^m`.
  let ι : Z2FreeZ →* Z2FreeZ :=
    (coprodScaleInr r).comp ((coprodNielsenShift u₀).comp (coprodScaleInr m))
  have hι_inj : Function.Injective ι :=
    (coprodScaleInr_injective hr).comp
      ((coprodNielsenShift_injective u₀).comp (coprodScaleInr_injective hm))
  let φ' : Z2FreeZ →* Matrix.SpecialLinearGroup (Fin 3) ℚ := φ.comp ι
  have hφ' : Function.Injective φ' := hφ.comp hι_inj
  have hφ'_inl : ∀ w, φ' (Monoid.Coprod.inl w) = φ (Monoid.Coprod.inl w) := by
    intro w; simp [φ', ι, coprodScaleInr_inl, coprodNielsenShift_inl]
  have hφ'_inr1 :
      (φ' (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ))) : Matrix (Fin 3) (Fin 3) ℚ) =
        1 + Matrix.vecMulVec v ψ := by
    have hι1 : ι (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ))) =
        (Monoid.Coprod.inr (Multiplicative.ofAdd r) * Monoid.Coprod.inl u₀) ^ m := by
      simp only [ι, MonoidHom.comp_apply, coprodScaleInr_inr, mul_one, coprodNielsenShift_inr,
        map_zpow, map_mul, coprodScaleInr_inl]
    change (φ (ι (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ)))) :
      Matrix (Fin 3) (Fin 3) ℚ) = 1 + Matrix.vecMulVec v ψ
    rw [hι1, htransv]
  -- Step 2: Set up `E = v ⊗ ψ`, `D = φ' (inl u)`, `F = D E D⁻¹`.
  set E : Matrix (Fin 3) (Fin 3) ℚ := Matrix.vecMulVec v ψ
  set D : Matrix.SpecialLinearGroup (Fin 3) ℚ := φ (Monoid.Coprod.inl u)
  set w : Fin 3 → ℚ := (D : Matrix (Fin 3) (Fin 3) ℚ).mulVec v
  set η : Fin 3 → ℚ :=
    ((D⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ)ᵀ.mulVec ψ
  set F : Matrix (Fin 3) (Fin 3) ℚ := Matrix.vecMulVec w η
  have hE2 : E * E = 0 := by
    simp [E, vecMulVec_mul_vecMulVec, horth]
  have hηw : dotProduct η w = 0 := by
    have hDD : ((D⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) *
        (D : Matrix (Fin 3) (Fin 3) ℚ) = 1 :=
      congrArg Subtype.val (inv_mul_cancel D)
    calc dotProduct η w
        = dotProduct ψ (((D⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) :
            Matrix (Fin 3) (Fin 3) ℚ).mulVec ((D : Matrix (Fin 3) (Fin 3) ℚ).mulVec v)) := by
          dsimp only [η, w]
          rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
      _ = dotProduct ψ v := by rw [Matrix.mulVec_mulVec, hDD, Matrix.one_mulVec]
      _ = 0 := horth
  have hF2 : F * F = 0 := by
    simp [F, vecMulVec_mul_vecMulVec, hηw]
  have hDinv_eq : (φ (Monoid.Coprod.inl u⁻¹) : Matrix (Fin 3) (Fin 3) ℚ) =
      ((D⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) := by
    rw [map_inv, map_inv]
  have hηv : dotProduct η v =
      dotProduct ψ ((φ (Monoid.Coprod.inl u⁻¹) : Matrix (Fin 3) (Fin 3) ℚ).mulVec v) := by
    rw [hDinv_eq]
    simp only [η, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Fin.sum_univ_three]
    ring
  set P : ℚ := dotProduct ψ w * dotProduct η v
  have hEFE : E * F * E = P • E := by
    simp only [E, F, vecMulVec_mul_vecMulVec, Matrix.smul_mul, smul_smul, P]
  have hFEF : F * E * F = P • F := by
    simp only [E, F, vecMulVec_mul_vecMulVec, Matrix.smul_mul, smul_smul, P, mul_comm]
  have hP_mem : P ∈ ({0, 1, -1, 2, -2, 3, -3} : Set ℚ) := by
    have hP_eq : P =
        dotProduct ψ w *
        dotProduct ψ ((φ (Monoid.Coprod.inl u⁻¹) : Matrix (Fin 3) (Fin 3) ℚ).mulVec v) := by
      dsimp only [P]; rw [hηv]
    rw [hP_eq]; exact hP
  -- Matrix evaluations of `X = inr 1`, `X⁻¹ = inr (-1)`, `Y = inl u * X * inl u⁻¹`, `Y⁻¹`:
  have hX : (φ' (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ))) : Matrix (Fin 3) (Fin 3) ℚ) =
      1 + E := hφ'_inr1
  have hXinv :
      (φ' (Monoid.Coprod.inr (Multiplicative.ofAdd (-1 : ℤ))) : Matrix (Fin 3) (Fin 3) ℚ) =
        1 - E := by
    have hmul : (φ' (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ))) :
          Matrix (Fin 3) (Fin 3) ℚ) *
        (φ' (Monoid.Coprod.inr (Multiplicative.ofAdd (-1 : ℤ))) :
          Matrix (Fin 3) (Fin 3) ℚ) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, ← map_mul, ← ofAdd_add]
      simp
    have h1 : (1 - E) * (1 + E) = 1 := by
      calc (1 - E) * (1 + E) = 1 - E * E := by noncomm_ring
        _ = 1 := by rw [hE2, sub_zero]
    calc (φ' (Monoid.Coprod.inr (Multiplicative.ofAdd (-1 : ℤ))) : Matrix (Fin 3) (Fin 3) ℚ)
        = (1 - E) * ((1 + E) *
            (φ' (Monoid.Coprod.inr (Multiplicative.ofAdd (-1 : ℤ))) :
              Matrix (Fin 3) (Fin 3) ℚ)) := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
      _ = 1 - E := by rw [← hX, hmul, Matrix.mul_one]
  have hY : (φ' (Monoid.Coprod.inl u) : Matrix (Fin 3) (Fin 3) ℚ) * (1 + E) *
      (φ' (Monoid.Coprod.inl u⁻¹) : Matrix (Fin 3) (Fin 3) ℚ) = 1 + F := by
    rw [hφ'_inl, hφ'_inl, hDinv_eq]
    have hDD : (D : Matrix (Fin 3) (Fin 3) ℚ) *
        ((D⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) = 1 :=
      congrArg Subtype.val (mul_inv_cancel D)
    calc (D : Matrix (Fin 3) (Fin 3) ℚ) * (1 + E) *
          ((D⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ)
        = (D : Matrix (Fin 3) (Fin 3) ℚ) *
            ((D⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) +
          (D : Matrix (Fin 3) (Fin 3) ℚ) * E *
            ((D⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) := by
          noncomm_ring
      _ = 1 + F := by rw [hDD, conj_vecMulVec]
  have hYinv : (φ' (Monoid.Coprod.inl u) : Matrix (Fin 3) (Fin 3) ℚ) * (1 - E) *
      (φ' (Monoid.Coprod.inl u⁻¹) : Matrix (Fin 3) (Fin 3) ℚ) = 1 - F := by
    rw [hφ'_inl, hφ'_inl, hDinv_eq]
    have hDD : (D : Matrix (Fin 3) (Fin 3) ℚ) *
        ((D⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) = 1 :=
      congrArg Subtype.val (mul_inv_cancel D)
    calc (D : Matrix (Fin 3) (Fin 3) ℚ) * (1 - E) *
          ((D⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ)
        = (D : Matrix (Fin 3) (Fin 3) ℚ) *
            ((D⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) -
          (D : Matrix (Fin 3) (Fin 3) ℚ) * E *
            ((D⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) := by
          noncomm_ring
      _ = 1 - F := by rw [hDD, conj_vecMulVec]
  -- Helper: evaluate each `(±1, ±1)` block under `φ'`:
  let blk : ℤ × ℤ → Z2FreeZ := fun p =>
    Monoid.Coprod.inr (Multiplicative.ofAdd p.1) *
    (Monoid.Coprod.inl u * Monoid.Coprod.inr (Multiplicative.ofAdd p.2) * Monoid.Coprod.inl u⁻¹)
  have hblk_pp : (φ' (blk (1, 1)) : Matrix (Fin 3) (Fin 3) ℚ) = (1 + E) * (1 + F) := by
    dsimp only [blk]; simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul, hX, hY]
  have hblk_pm : (φ' (blk (1, -1)) : Matrix (Fin 3) (Fin 3) ℚ) = (1 + E) * (1 - F) := by
    dsimp only [blk]; simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul, hX, hXinv, hYinv]
  have hblk_mp : (φ' (blk (-1, 1)) : Matrix (Fin 3) (Fin 3) ℚ) = (1 - E) * (1 + F) := by
    dsimp only [blk]; simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul, hX, hXinv, hY]
  have hblk_mm : (φ' (blk (-1, -1)) : Matrix (Fin 3) (Fin 3) ℚ) = (1 - E) * (1 - F) := by
    dsimp only [blk]; simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul, hXinv, hYinv]
  -- Helper: given a nonempty list of `±1` pairs whose matrix product is `1`, contradict `hφ'`.
  have hkill : ∀ (pairs : List (ℤ × ℤ)),
      pairs ≠ [] →
      (∀ p ∈ pairs, p.1 ≠ 0 ∧ p.2 ≠ 0) →
      (pairs.map fun p => (φ' (blk p) : Matrix (Fin 3) (Fin 3) ℚ)).prod = 1 →
      False := by
    intro pairs hne hnz hmat
    have hprod_eq : ∀ ps : List (ℤ × ℤ),
        ((φ' (ps.map blk).prod : Matrix.SpecialLinearGroup (Fin 3) ℚ) :
          Matrix (Fin 3) (Fin 3) ℚ) =
        (ps.map fun p => (φ' (blk p) : Matrix (Fin 3) (Fin 3) ℚ)).prod := by
      intro ps
      induction ps with
      | nil => simp
      | cons p ps ih =>
        rw [List.map_cons, List.prod_cons, map_mul, Matrix.SpecialLinearGroup.coe_mul, ih,
          List.map_cons, List.prod_cons]
    have h1 : φ' (pairs.map blk).prod = 1 := Subtype.ext ((hprod_eq pairs).trans hmat)
    exact xyPairs_prod_ne_one u hu pairs hne hnz (hφ' (h1.trans (map_one φ').symm))
  have hsmul2 : ∀ X : Matrix (Fin 3) (Fin 3) ℚ, (2 : ℚ) • X = (2 : Matrix (Fin 3) (Fin 3) ℚ) * X := by
    intro X; ext i j
    have h2 : (2 : Matrix (Fin 3) (Fin 3) ℚ) = (1 : Matrix (Fin 3) (Fin 3) ℚ) + 1 := by norm_num
    rw [h2, Matrix.add_mul, Matrix.one_mul]
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hsmul3 : ∀ X : Matrix (Fin 3) (Fin 3) ℚ, (3 : ℚ) • X = (3 : Matrix (Fin 3) (Fin 3) ℚ) * X := by
    intro X; ext i j
    have h3 : (3 : Matrix (Fin 3) (Fin 3) ℚ) =
        (1 : Matrix (Fin 3) (Fin 3) ℚ) + 1 + 1 := by norm_num
    rw [h3, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul]
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  -- Step 3: Split on the 7 values of `P ∈ {0, 1, -1, 2, -2, 3, -3}`!
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP_mem
  rcases hP_mem with h0 | h1 | hm1 | h2 | hm2 | h3 | hm3
  · -- `P = 0`: `[(1, 1), (-1, -1), (-1, 1), (1, -1)]`
    rw [h0, zero_smul] at hEFE hFEF
    refine hkill [(1, 1), (-1, -1), (-1, 1), (1, -1)] (by simp) (by decide) ?_
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      hblk_pp, hblk_mm, hblk_mp, hblk_pm]
    simpa only [Matrix.mul_assoc] using transvection_rel_zero hE2 hF2 hEFE hFEF
  · -- `P = 1`: `[(1, -1), (1, 1), (-1, 1)]`
    rw [h1, one_smul] at hEFE hFEF
    refine hkill [(1, -1), (1, 1), (-1, 1)] (by simp) (by decide) ?_
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      hblk_pm, hblk_pp, hblk_mp]
    simpa only [Matrix.mul_assoc] using transvection_rel_one hE2 hF2 hEFE hFEF
  · -- `P = -1`: apply `P = 1` to `(E, -F)`!
    have hF2' : (-F) * (-F) = 0 := by simp [hF2]
    have hEFE' : E * (-F) * E = E := by
      calc E * (-F) * E = -(E * F * E) := by noncomm_ring
        _ = E := by rw [hEFE, hm1, neg_smul, one_smul, neg_neg]
    have hFEF' : (-F) * E * (-F) = -F := by
      calc (-F) * E * (-F) = F * E * F := by noncomm_ring
        _ = -F := by rw [hFEF, hm1, neg_smul, one_smul]
    refine hkill [(1, 1), (1, -1), (-1, -1)] (by simp) (by decide) ?_
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      hblk_pp, hblk_pm, hblk_mm]
    have hrel := transvection_rel_one hE2 hF2' hEFE' hFEF'
    simp only [sub_neg_eq_add, ← sub_eq_add_neg] at hrel
    simpa only [Matrix.mul_assoc] using hrel
  · -- `P = 2`: `[(1, -1), (1, -1), (1, -1), (1, -1)]`
    have hEFE2 : E * F * E = 2 * E := by rw [hEFE, h2, hsmul2]
    have hFEF2 : F * E * F = 2 * F := by rw [hFEF, h2, hsmul2]
    refine hkill [(1, -1), (1, -1), (1, -1), (1, -1)] (by simp) (by decide) ?_
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hblk_pm]
    have hrel := transvection_rel_two hE2 hF2 hEFE2 hFEF2
    have hexp4 : ((1 + E) * (1 - F)) ^ 4 =
        ((1 + E) * (1 - F)) * (((1 + E) * (1 - F)) * (((1 + E) * (1 - F)) * ((1 + E) * (1 - F)))) := by
      noncomm_ring
    rw [← hexp4]; exact hrel
  · -- `P = -2`: apply `P = 2` to `(E, -F)`!
    have hF2' : (-F) * (-F) = 0 := by simp [hF2]
    have hEFE2 : E * (-F) * E = 2 * E := by
      calc E * (-F) * E = -(E * F * E) := by noncomm_ring
        _ = (2 : ℚ) • E := by rw [hEFE, hm2, neg_smul, neg_neg]
        _ = 2 * E := hsmul2 E
    have hFEF2 : (-F) * E * (-F) = 2 * (-F) := by
      calc (-F) * E * (-F) = F * E * F := by noncomm_ring
        _ = (2 : ℚ) • (-F) := by rw [hFEF, hm2, neg_smul, smul_neg]
        _ = 2 * (-F) := hsmul2 (-F)
    refine hkill [(1, 1), (1, 1), (1, 1), (1, 1)] (by simp) (by decide) ?_
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hblk_pp]
    have hrel := transvection_rel_two hE2 hF2' hEFE2 hFEF2
    simp only [sub_neg_eq_add] at hrel
    have hexp4 : ((1 + E) * (1 + F)) ^ 4 =
        ((1 + E) * (1 + F)) * (((1 + E) * (1 + F)) * (((1 + E) * (1 + F)) * ((1 + E) * (1 + F)))) := by
      noncomm_ring
    rw [← hexp4]; exact hrel
  · -- `P = 3`: `[(1, -1), (1, -1), (1, -1)]`
    have hEFE3 : E * F * E = 3 * E := by rw [hEFE, h3, hsmul3]
    have hFEF3 : F * E * F = 3 * F := by rw [hFEF, h3, hsmul3]
    refine hkill [(1, -1), (1, -1), (1, -1)] (by simp) (by decide) ?_
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hblk_pm]
    have hrel := transvection_rel_three hE2 hF2 hEFE3 hFEF3
    have hexp3 : ((1 + E) * (1 - F)) ^ 3 =
        ((1 + E) * (1 - F)) * (((1 + E) * (1 - F)) * ((1 + E) * (1 - F))) := by
      noncomm_ring
    rw [← hexp3]; exact hrel
  · -- `P = -3`: apply `P = 3` to `(E, -F)`!
    have hF2' : (-F) * (-F) = 0 := by simp [hF2]
    have hEFE3 : E * (-F) * E = 3 * E := by
      calc E * (-F) * E = -(E * F * E) := by noncomm_ring
        _ = (3 : ℚ) • E := by rw [hEFE, hm3, neg_smul, neg_neg]
        _ = 3 * E := hsmul3 E
    have hFEF3 : (-F) * E * (-F) = 3 * (-F) := by
      calc (-F) * E * (-F) = F * E * F := by noncomm_ring
        _ = (3 : ℚ) • (-F) := by rw [hFEF, hm3, neg_smul, smul_neg]
        _ = 3 * (-F) := hsmul3 (-F)
    refine hkill [(1, 1), (1, 1), (1, 1)] (by simp) (by decide) ?_
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hblk_pp]
    have hrel := transvection_rel_three hE2 hF2' hEFE3 hFEF3
    simp only [sub_neg_eq_add] at hrel
    have hexp3 : ((1 + E) * (1 + F)) ^ 3 =
        ((1 + E) * (1 + F)) * (((1 + E) * (1 + F)) * ((1 + E) * (1 + F))) := by
      noncomm_ring
    rw [← hexp3]; exact hrel

/-! ### Theorem 2: Concrete irreducible Nielsen-shift witness at `D = 81` -/

/-- The characteristic polynomial of `cubicB81` over `ℚ` is `X³ + X - 1`. -/
private lemma cubicB81_charpoly :
    (sl3MapMatrix ℚ cubicB81).charpoly = X ^ 3 + X - 1 := by
  rw [sl3MapMatrix_charpoly ℚ cubicB81]
  have htr : ((cubicB81 : Matrix (Fin 3) (Fin 3) ℤ).trace : ℚ) = 0 := by
    have : (cubicB81 : Matrix (Fin 3) (Fin 3) ℤ).trace = 0 := by decide
    simp [this]
  have hpm : (principalMinors cubicB81 : ℚ) = 1 := by
    have : principalMinors cubicB81 = 1 := by decide
    simp [this]
  rw [htr, hpm]
  simp

/-- `X³ + X - 1` is irreducible over `ℚ` (no rational roots by the rational root test). -/
private lemma irreducible_cubicB81_charpoly :
    Irreducible (sl3MapMatrix ℚ cubicB81).charpoly := by
  rw [cubicB81_charpoly]
  have hdeg : (X ^ 3 + X - 1 : Polynomial ℚ).natDegree = 3 := by
    compute_degree!
  have hno_root : ∀ q : ℚ, (X ^ 3 + X - 1 : Polynomial ℚ).eval q ≠ 0 := by
    intro q hq
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at hq
    have hd_pos : 0 < q.den := q.den_pos
    have hd_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hq_eq] at hq
    have hclear : (q.num : ℚ) ^ 3 + (q.num : ℚ) * (q.den : ℚ) ^ 2 = (q.den : ℚ) ^ 3 := by
      have h1 : (q.num : ℚ) ^ 3 + (q.num : ℚ) * (q.den : ℚ) ^ 2 - (q.den : ℚ) ^ 3 =
          (((q.num : ℚ) / (q.den : ℚ)) ^ 3 + (q.num : ℚ) / (q.den : ℚ) - 1) * (q.den : ℚ) ^ 3 := by
        field_simp [hd_ne]
      rw [hq, zero_mul] at h1
      linarith
    have hint : q.num ^ 3 + q.num * (q.den : ℤ) ^ 2 = (q.den : ℤ) ^ 3 := by
      exact_mod_cast hclear
    have hd_dvd : (q.den : ℤ) ∣ q.num ^ 3 := by
      refine ⟨(q.den : ℤ) ^ 2 - q.num * (q.den : ℤ), ?_⟩
      linarith
    have hd_nat_dvd : q.den ∣ q.num.natAbs ^ 3 := by
      have := Int.natAbs_dvd_natAbs.mpr hd_dvd
      simpa [Int.natAbs_pow] using this
    have hcop : Nat.Coprime q.den (q.num.natAbs ^ 3) :=
      q.reduced.symm.pow_right 3
    have hd1 : q.den = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hd_nat_dvd))
    rw [hd1] at hint
    have hint' : q.num ^ 3 + q.num = 1 := by simpa using hint
    have hn_dvd : q.num ∣ 1 := ⟨q.num ^ 2 + 1, by linear_combination -hint'⟩
    have hn_abs : q.num.natAbs = 1 := Nat.eq_one_of_dvd_one (Int.natAbs_dvd_natAbs.mpr hn_dvd)
    rcases Int.natAbs_eq q.num with h | h <;> rw [hn_abs] at h <;> simp at h <;> rw [h] at hint <;>
      norm_num at hint
  -- A degree-3 polynomial over a field with no root is irreducible!
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hab
      have := congrArg Polynomial.natDegree hab
      rw [hdeg, Polynomial.natDegree_zero] at this; omega
    have hb0 : b ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hab
      have := congrArg Polynomial.natDegree hab
      rw [hdeg, Polynomial.natDegree_zero] at this; omega
    have hdeg_add : a.natDegree + b.natDegree = 3 := by
      have := congrArg Polynomial.natDegree hab
      rw [hdeg, Polynomial.natDegree_mul ha0 hb0] at this; omega
    by_cases ha_deg : a.natDegree = 0
    · left
      rw [Polynomial.isUnit_iff_degree_eq_zero]
      exact (Polynomial.degree_eq_natDegree ha0).trans (by rw [ha_deg]; rfl)
    · by_cases hb_deg : b.natDegree = 0
      · right
        rw [Polynomial.isUnit_iff_degree_eq_zero]
        exact (Polynomial.degree_eq_natDegree hb0).trans (by rw [hb_deg]; rfl)
      · exfalso
        have hlin : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
        rcases hlin with ha1 | hb1
        · obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
            ((Polynomial.degree_eq_natDegree ha0).trans (by rw [ha1]; rfl))
          apply hno_root r
          rw [hab, Polynomial.eval_mul, hr, zero_mul]
        · obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
            ((Polynomial.degree_eq_natDegree hb0).trans (by rw [hb1]; rfl))
          apply hno_root r
          rw [hab, Polynomial.eval_mul, hr, mul_zero]

/-- **Theorem 2 (Concrete irreducible Nielsen-shift witness at `D = 81`)**. -/
theorem cubic81_irred_nielsen_shift_collapse :
    Irreducible (sl3MapMatrix ℚ cubicB81).charpoly ∧
    ((cubicB81 * cubicA81 : Matrix.SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) =
      !![1, 0, 0; -4, 1, 0; 0, 0, 1] ∧
    ¬ Function.Injective cubic81IrredHom := by
  refine ⟨irreducible_cubicB81_charpoly, ?_, ?_⟩
  · decide
  · intro hinj
    let toRat : Matrix.SpecialLinearGroup (Fin 3) ℤ →* Matrix.SpecialLinearGroup (Fin 3) ℚ :=
      Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ)
    have htoRat_inj : Function.Injective toRat := by
      intro M N hMN
      apply Subtype.ext; ext i j
      have hij := congrArg (fun X : Matrix.SpecialLinearGroup (Fin 3) ℚ => X.1 i j) hMN
      change ((M.1 i j : ℤ) : ℚ) = ((N.1 i j : ℤ) : ℚ) at hij
      exact_mod_cast hij
    let φ : Z2FreeZ →* Matrix.SpecialLinearGroup (Fin 3) ℚ := toRat.comp cubic81IrredHom
    have hφ_inj : Function.Injective φ := htoRat_inj.comp hinj
    let v : Fin 3 → ℚ := ![0, -4, 0]
    let ψ : Fin 3 → ℚ := ![1, 0, 0]
    have horth : dotProduct ψ v = 0 := by
      simp [v, ψ, dotProduct, Fin.sum_univ_three]
    have htransv :
        (φ ((Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ)) *
          Monoid.Coprod.inl (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)))) ^ (1 : ℤ)) :
            Matrix (Fin 3) (Fin 3) ℚ) = 1 + Matrix.vecMulVec v ψ := by
      rw [zpow_one]
      have hba : cubic81IrredHom (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ)) *
          Monoid.Coprod.inl (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)))) = cubicB81 * cubicA81 := by
        simp [cubic81IrredHom, cubic81Z2Hom]
      have hval : ((cubicB81 * cubicA81 : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
          Matrix (Fin 3) (Fin 3) ℤ) = !![1, 0, 0; -4, 1, 0; 0, 0, 1] := by decide
      change ((toRat (cubic81IrredHom (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ)) *
        Monoid.Coprod.inl (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))))) :
          Matrix.SpecialLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) =
        1 + Matrix.vecMulVec v ψ
      rw [hba]
      ext i j
      change (((cubicB81 * cubicA81 : Matrix.SpecialLinearGroup (Fin 3) ℤ).1 i j : ℤ) : ℚ) =
        (1 + Matrix.vecMulVec v ψ) i j
      rw [hval]
      fin_cases i <;> fin_cases j <;> simp [v, ψ]
    have hP : dotProduct ψ ((φ (Monoid.Coprod.inl (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)))) :
          Matrix (Fin 3) (Fin 3) ℚ).mulVec v) *
        dotProduct ψ ((φ (Monoid.Coprod.inl (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)))⁻¹) :
          Matrix (Fin 3) (Fin 3) ℚ).mulVec v) ∈ ({0, 1, -1, 2, -2, 3, -3} : Set ℚ) := by
      have hA : (φ (Monoid.Coprod.inl (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)))) :
          Matrix (Fin 3) (Fin 3) ℚ) = sl3MapMatrix ℚ cubicA81 := by
        simp [φ, toRat, cubic81IrredHom, cubic81Z2Hom, sl3MapMatrix]
      have hAinv : (φ (Monoid.Coprod.inl (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)))⁻¹) :
          Matrix (Fin 3) (Fin 3) ℚ) = sl3MapMatrix ℚ cubicA81⁻¹ := by
        have h1 : cubic81IrredHom (Monoid.Coprod.inl (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)))⁻¹) =
            cubicA81⁻¹ := by
          rw [map_inv, map_inv]
          simp [cubic81IrredHom, cubic81Z2Hom]
        change (toRat (cubic81IrredHom (Monoid.Coprod.inl
          (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)))⁻¹)) : Matrix (Fin 3) (Fin 3) ℚ) =
          sl3MapMatrix ℚ cubicA81⁻¹
        rw [h1]; rfl
      have hAinv_val : ((cubicA81⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
          Matrix (Fin 3) (Fin 3) ℤ) = !![0, 0, 1; 1, 0, 3; 0, 1, 0] := by
        have hmul : cubicA81 * ⟨!![0, 0, 1; 1, 0, 3; 0, 1, 0], by
            rw [Matrix.det_fin_three]; simp⟩ = 1 := by
          apply Subtype.ext; decide
        have heq := eq_inv_of_mul_eq_one_right hmul
        exact congrArg Subtype.val heq.symm
      have hdot2 : dotProduct ψ ((φ (Monoid.Coprod.inl
            (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)))⁻¹) :
          Matrix (Fin 3) (Fin 3) ℚ).mulVec v) = 0 := by
        rw [hAinv]
        simp only [sl3MapMatrix, hAinv_val, dotProduct, Matrix.mulVec, Matrix.map_apply,
          Int.coe_castRingHom, Fin.sum_univ_three, v, ψ]
        norm_num
      rw [hdot2, mul_zero]
      simp
    exact nielsen_shifted_transvection_trace_product_obstruction φ 1 1 (by decide) (by decide)
      (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) v ψ horth htransv
      (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) (by decide) hP hφ_inj

end Z2Z2.Collapse
