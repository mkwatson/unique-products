module

public import Collision
public import Order.Flagship2.RotationCeiling
public import Order.UnitGen.Statement

import Mathlib.Tactic.FinCases

/-!
# Affine permutation models and extension closure of diffuseness / left-orderability

This file provides shared algebraic infrastructure for the explicit linear models
`UnitGen.NonSolvable.G` and `UnitGen.Irred4D.G`:

* `UnitGen.congr2AffineSubgroup n`: subgroup of `Equiv.Perm (Fin n → ℤ)` consisting of affine
  permutations `x ↦ M *ᵥ x + t` with `M ∈ GL_n(ℤ)` and `M ≡ I (mod 2)`.
* `UnitGen.linHom` and `UnitGen.mod2TransHom`: linear-part and mod-2 translation homomorphisms
  on `congr2AffineSubgroup n`, identifying pure translations of even parity with `evenTrans`.
* `UnitGen.isLeftOrderable_multiplicative_fin_int`: left-orderability of
  `Multiplicative (Fin n → ℤ)` for every `n : ℕ`.
* `UnitGen.diffuse_of_hom`: closure of `Collision.Diffuse` under group extensions.
-/

@[expose] public section

namespace UnitGen

open Finset Matrix

/-! ### Left-orderability of `Multiplicative (Fin n → ℤ)` and extension closure of `Diffuse` -/

/-- `Multiplicative (Fin n → ℤ)` is left-orderable for every rank `n : ℕ`. -/
theorem isLeftOrderable_multiplicative_fin_int :
    ∀ n : ℕ, Collision.IsLeftOrderable (Multiplicative (Fin n → ℤ))
  | 0 => by
    let _ : LinearOrder (Multiplicative (Fin 0 → ℤ)) :=
      { le := fun _ _ ↦ True
        lt := fun _ _ ↦ False
        le_refl := fun _ ↦ trivial
        le_trans := fun _ _ _ _ _ ↦ trivial
        le_antisymm := fun a b _ _ ↦ Multiplicative.toAdd.injective (Subsingleton.elim _ _)
        le_total := fun _ _ ↦ .inl trivial
        lt_iff_le_not_ge := fun _ _ ↦ by simp
        toDecidableLE := fun _ _ ↦ isTrue trivial }
    exact ⟨inferInstance, ⟨fun _ _ _ h ↦ h.elim⟩⟩
  | n + 1 => by
    let proj : Multiplicative (Fin (n + 1) → ℤ) →* Multiplicative ℤ :=
      { toFun := fun x ↦ Multiplicative.ofAdd (Multiplicative.toAdd x 0)
        map_one' := rfl
        map_mul' := fun _ _ ↦ by simp [toAdd_mul, ofAdd_add] }
    let kerEmbed : proj.ker →* Multiplicative (Fin n → ℤ) :=
      { toFun := fun x ↦ Multiplicative.ofAdd (fun i ↦ Multiplicative.toAdd x.1 i.succ)
        map_one' := rfl
        map_mul' := fun _ _ ↦ by
          apply Multiplicative.toAdd.injective
          funext i
          simp [toAdd_mul] }
    have hkerInj : Function.Injective kerEmbed := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      apply Subtype.ext
      apply Multiplicative.toAdd.injective
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · have hx0 : Multiplicative.toAdd x 0 = 0 := Multiplicative.ofAdd.injective hx
        have hy0 : Multiplicative.toAdd y 0 = 0 := Multiplicative.ofAdd.injective hy
        exact hx0.trans hy0.symm
      · exact congrFun (Multiplicative.ofAdd.injective hxy) j
    exact Flagship2.isLeftOrderable_of_hom proj
      (Collision.IsLeftOrderable.of_injective kerEmbed hkerInj
        (isLeftOrderable_multiplicative_fin_int n))
      Flagship2.isLeftOrderable_multiplicative_int

/-- Diffuseness is closed under group extensions: if `q : H →* Q` has diffuse kernel `q.ker`
and diffuse codomain `Q`, then `H` is diffuse. -/
theorem diffuse_of_hom {H Q : Type*} [Group H] [Group Q]
    (q : H →* Q) [hK : Collision.Diffuse q.ker] [hQ : Collision.Diffuse Q] :
    Collision.Diffuse H := by
  classical
  refine ⟨fun A hA ↦ ?_⟩
  obtain ⟨q₀, hq₀_ext⟩ := hQ.exists_isExtremal (hA.image q)
  obtain ⟨a₁, ha₁, hqa₁⟩ := Finset.mem_image.mp hq₀_ext.mem
  let fiber : Finset H := A.filter fun a ↦ q a = q₀
  have hfiber_ne : fiber.Nonempty := ⟨a₁, Finset.mem_filter.mpr ⟨ha₁, hqa₁⟩⟩
  let toKer (a : H) (ha : q a = q₀) : q.ker :=
    ⟨a * a₁⁻¹, by change q (a * a₁⁻¹) = 1; rw [map_mul, map_inv, ha, hqa₁, mul_inv_cancel]⟩
  let B : Finset q.ker :=
    fiber.attach.image fun a ↦
      toKer a.1 (Finset.mem_filter.mp (show a.1 ∈ A.filter (fun x ↦ q x = q₀) from a.2)).2
  have hB_ne : B.Nonempty :=
    ⟨toKer a₁ hqa₁, Finset.mem_image.mpr ⟨⟨a₁, Finset.mem_filter.mpr ⟨ha₁, hqa₁⟩⟩,
      Finset.mem_attach _ _, rfl⟩⟩
  obtain ⟨k₀, hk₀_ext⟩ := hK.exists_isExtremal hB_ne
  obtain ⟨⟨a₀, ha₀_f⟩, _, hk₀_eq⟩ := Finset.mem_image.mp hk₀_ext.mem
  obtain ⟨ha₀_A, hqa₀⟩ := Finset.mem_filter.mp ha₀_f
  refine ⟨a₀, Collision.isExtremal_iff.mpr ⟨ha₀_A, fun g hg1 hg2 ↦ ?_⟩⟩
  have hqg1 : q g * q₀ ∈ A.image q := by
    rw [← hqa₀, ← map_mul]
    exact Finset.mem_image_of_mem q hg1
  have hqg2 : (q g)⁻¹ * q₀ ∈ A.image q := by
    rw [← hqa₀, ← map_inv, ← map_mul]
    exact Finset.mem_image_of_mem q hg2
  have hqg_eq1 : q g = 1 := hq₀_ext.eq_one_of_mul_mem hqg1 hqg2
  let gK : q.ker := ⟨g, hqg_eq1⟩
  have hmul1 : gK * k₀ ∈ B := by
    refine Finset.mem_image.mpr ⟨⟨g * a₀, Finset.mem_filter.mpr ⟨hg1, by
      rw [map_mul, hqg_eq1, one_mul, hqa₀]⟩⟩, Finset.mem_attach _ _, ?_⟩
    apply Subtype.ext
    rw [← hk₀_eq]
    change (g * a₀) * a₁⁻¹ = g * (a₀ * a₁⁻¹)
    rw [mul_assoc]
  have hmul2 : gK⁻¹ * k₀ ∈ B := by
    refine Finset.mem_image.mpr ⟨⟨g⁻¹ * a₀, Finset.mem_filter.mpr ⟨hg2, by
      rw [map_mul, map_inv, hqg_eq1, inv_one, one_mul, hqa₀]⟩⟩, Finset.mem_attach _ _, ?_⟩
    apply Subtype.ext
    rw [← hk₀_eq]
    change (g⁻¹ * a₀) * a₁⁻¹ = g⁻¹ * (a₀ * a₁⁻¹)
    rw [mul_assoc]
  exact congrArg Subtype.val (hk₀_ext.eq_one_of_mul_mem hmul1 hmul2)

/-! ### Congruence-mod-2 affine permutation subgroup -/

/-- Extract the candidate linear matrix of a permutation `g : Equiv.Perm (Fin n → ℤ)` from its
action on standard basis vectors. -/
def permLinPart {n : ℕ} (g : Equiv.Perm (Fin n → ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ g (Pi.single j 1) i - g 0 i

/-- Predicate asserting that `g` is an invertible affine map `x ↦ M *ᵥ x + g 0` with
`M ≡ I (mod 2)`. -/
def IsCongr2Affine {n : ℕ} (g : Equiv.Perm (Fin n → ℤ)) : Prop :=
  (∀ x, g x = permLinPart g *ᵥ x + g 0) ∧
  (∃ M' : Matrix (Fin n) (Fin n) ℤ, permLinPart g * M' = 1 ∧ M' * permLinPart g = 1) ∧
  (permLinPart g).map (Int.castRingHom (ZMod 2)) = 1

theorem permLinPart_eq_of_affine {n : ℕ} {g : Equiv.Perm (Fin n → ℤ)}
    {M : Matrix (Fin n) (Fin n) ℤ} {t : Fin n → ℤ} (h : ∀ x, g x = M *ᵥ x + t) :
    permLinPart g = M := by
  ext i j
  have h0 : g 0 = t := by simpa using h 0
  have hj := h (Pi.single j 1)
  simp only [permLinPart, Matrix.of_apply, hj, h0, Pi.add_apply, add_sub_cancel_right]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The subgroup of `Equiv.Perm (Fin n → ℤ)` consisting of `GL_n(ℤ)`-affine permutations whose
linear part is congruent to the identity matrix modulo `2`. -/
def congr2AffineSubgroup (n : ℕ) : Subgroup (Equiv.Perm (Fin n → ℤ)) where
  carrier := { g | IsCongr2Affine g }
  one_mem' := by
    have hlin : permLinPart (1 : Equiv.Perm (Fin n → ℤ)) = 1 :=
      permLinPart_eq_of_affine (M := 1) (t := 0) fun x ↦ by simp
    refine ⟨fun x ↦ by simp [hlin], ⟨1, by simp [hlin]⟩, ?_⟩
    rw [hlin]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  mul_mem' {a b} ha hb := by
    have hmul : ∀ x, (a * b) x = (permLinPart a * permLinPart b) *ᵥ x +
        (permLinPart a *ᵥ b 0 + a 0) := fun x ↦ by
      change a (b x) = _
      rw [ha.1, hb.1, mulVec_add, mulVec_mulVec, add_assoc]
    have hlin : permLinPart (a * b) = permLinPart a * permLinPart b :=
      permLinPart_eq_of_affine hmul
    obtain ⟨Ma', hMa1, hMa2⟩ := ha.2.1
    obtain ⟨Mb', hMb1, hMb2⟩ := hb.2.1
    refine ⟨fun x ↦ ?_, ⟨Mb' * Ma', ?_, ?_⟩, ?_⟩
    · have h0 : (a * b) 0 = permLinPart a *ᵥ b 0 + a 0 := by simpa using hmul 0
      rw [hlin, h0]
      exact hmul x
    · rw [hlin, mul_assoc, ← mul_assoc (permLinPart b), hMb1, one_mul, hMa1]
    · rw [hlin, mul_assoc, ← mul_assoc Ma', hMa2, one_mul, hMb2]
    · rw [hlin, Matrix.map_mul, ha.2.2, hb.2.2, mul_one]
  inv_mem' {a} ha := by
    obtain ⟨M', hM1, hM2⟩ := ha.2.1
    have hinv : ∀ x, a⁻¹ x = M' *ᵥ x + -(M' *ᵥ a 0) := fun x ↦ by
      apply a.injective
      have hax : a (a⁻¹ x) = x := by
        change (a * a⁻¹) x = x
        rw [mul_inv_cancel]
        rfl
      rw [hax, ha.1, mulVec_add, mulVec_neg, mulVec_mulVec, mulVec_mulVec,
        hM1, one_mulVec, one_mulVec, add_assoc, neg_add_cancel, add_zero]
    have hlin : permLinPart a⁻¹ = M' := permLinPart_eq_of_affine hinv
    have hmod2 : M'.map (Int.castRingHom (ZMod 2)) = 1 := by
      have h1 : (permLinPart a * M').map (Int.castRingHom (ZMod 2)) =
          (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom (ZMod 2)) :=
        congrArg (Matrix.map · (Int.castRingHom (ZMod 2))) hM1
      rw [Matrix.map_mul, ha.2.2, one_mul] at h1
      rw [h1]
      ext i j
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    refine ⟨fun x ↦ ?_, ⟨permLinPart a, hlin ▸ hM2, hlin ▸ hM1⟩, hlin ▸ hmod2⟩
    have h0 : a⁻¹ 0 = -(M' *ᵥ a 0) := by simpa using hinv 0
    rw [hlin, h0]
    exact hinv x

theorem affineGlide_mem_congr2Affine {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {y : Fin n → ℤ}
    (hM : M * M = 1) (hy : M *ᵥ y = y)
    (hmod2 : M.map (Int.castRingHom (ZMod 2)) = 1) :
    affineGlide M y hM hy ∈ congr2AffineSubgroup n := by
  have hlin : permLinPart (affineGlide M y hM hy) = M :=
    permLinPart_eq_of_affine (M := M) (t := y) fun x ↦ rfl
  refine ⟨fun x ↦ by rw [hlin]; change M *ᵥ x + y = M *ᵥ x + (M *ᵥ 0 + y); simp,
    ⟨M, by rw [hlin]; exact hM, by rw [hlin]; exact hM⟩, by rwa [hlin]⟩

theorem evenTrans_mem_congr2Affine {n : ℕ} (v : Fin n → ℤ) :
    evenTrans v ∈ congr2AffineSubgroup n := by
  have hlin : permLinPart (evenTrans v) = 1 :=
    permLinPart_eq_of_affine (M := 1) (t := (2 : ℤ) • v) fun x ↦ by
      change x + (2 : ℤ) • v = 1 *ᵥ x + (2 : ℤ) • v; simp
  refine ⟨fun x ↦ by rw [hlin]; change x + (2 : ℤ) • v = 1 *ᵥ x + (0 + (2 : ℤ) • v); simp,
    ⟨1, by simp [hlin]⟩, ?_⟩
  rw [hlin]
  ext i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- Linear-part homomorphism `congr2AffineSubgroup n →* Matrix (Fin n) (Fin n) ℤ`. -/
def linHom (n : ℕ) : congr2AffineSubgroup n →* Matrix (Fin n) (Fin n) ℤ where
  toFun g := permLinPart g.1
  map_one' := permLinPart_eq_of_affine (M := 1) (t := 0) fun x ↦ by simp
  map_mul' a b := permLinPart_eq_of_affine (M := permLinPart a.1 * permLinPart b.1)
    (t := permLinPart a.1 *ᵥ b.1 0 + a.1 0) fun x ↦ by
      change a.1 (b.1 x) = (permLinPart a.1 * permLinPart b.1) *ᵥ x +
        (permLinPart a.1 *ᵥ b.1 0 + a.1 0)
      rw [a.2.1, b.2.1, mulVec_add, mulVec_mulVec, add_assoc]

/-- Mod-2 translation homomorphism `congr2AffineSubgroup n →* Multiplicative (Fin n → ZMod 2)`. -/
def mod2TransHom (n : ℕ) : congr2AffineSubgroup n →* Multiplicative (Fin n → ZMod 2) where
  toFun g := Multiplicative.ofAdd fun i ↦ (g.1 0 i : ZMod 2)
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext i
    simp
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    funext i
    simp only [toAdd_ofAdd, toAdd_mul, Pi.add_apply]
    change (((a.1 (b.1 0)) i : ℤ) : ZMod 2) = (a.1 0 i : ZMod 2) + (b.1 0 i : ZMod 2)
    rw [a.2.1, Pi.add_apply, Int.cast_add, add_comm]
    congr 1
    have hmul : ((permLinPart a.1 *ᵥ b.1 0) i : ZMod 2) =
        ((permLinPart a.1).map (Int.castRingHom (ZMod 2)) *ᵥ (fun j ↦ (b.1 0 j : ZMod 2))) i := by
      simp [Matrix.mulVec, dotProduct]
    rw [hmul, a.2.2.2, one_mulVec]

/-- Any `g ∈ congr2AffineSubgroup n` with linear part `1` and trivial mod-2 translation is an
`evenTrans v`. -/
theorem eq_evenTrans_of_lin_eq_one {n : ℕ} (g : congr2AffineSubgroup n)
    (hlin : linHom n g = 1) (hmod2 : mod2TransHom n g = 1) :
    ∃ v : Fin n → ℤ, g.1 = evenTrans v := by
  have heven : ∀ i : Fin n, ∃ k : ℤ, g.1 0 i = 2 * k := fun i ↦ by
    have h0 : (g.1 0 i : ZMod 2) = 0 := congrFun (Multiplicative.ofAdd.injective hmod2) i
    have hdvd : (2 : ℤ) ∣ g.1 0 i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0
    exact hdvd
  choose v hv using heven
  refine ⟨v, ?_⟩
  ext x i
  have hx := g.2.1 x
  change g.1 x i = (x + (2 : ℤ) • v) i
  rw [hx, show permLinPart g.1 = 1 from hlin, one_mulVec]
  simp [hv i]

theorem evenTrans_injective (n : ℕ) : Function.Injective (evenTrans (n := n)) := by
  intro u v h
  ext i
  have h0 := congrArg (fun f : Equiv.Perm (Fin n → ℤ) ↦ f 0 i) h
  change 0 + 2 * u i = 0 + 2 * v i at h0
  omega

theorem evenTrans_add {n : ℕ} (u v : Fin n → ℤ) :
    evenTrans (u + v) = evenTrans u * evenTrans v := by
  ext x i
  change x i + 2 * (u i + v i) = (x i + 2 * v i) + 2 * u i
  ring

theorem affineGlide_sq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {y : Fin n → ℤ}
    (hM : M * M = 1) (hy : M *ᵥ y = y) :
    affineGlide M y hM hy ^ 2 = evenTrans y := by
  ext x i
  rw [sq]
  change (M *ᵥ (M *ᵥ x + y) + y) i = x i + 2 * y i
  rw [mulVec_add, mulVec_mulVec, hM, one_mulVec, hy]
  simp only [Pi.add_apply]
  ring

theorem affineGlide_conj_evenTrans {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {y : Fin n → ℤ}
    (hM : M * M = 1) (hy : M *ᵥ y = y) (v : Fin n → ℤ) :
    affineGlide M y hM hy * evenTrans v * (affineGlide M y hM hy)⁻¹ =
      evenTrans (M *ᵥ v) := by
  ext x i
  change (M *ᵥ ((M *ᵥ x - y) + (2 : ℤ) • v) + y) i = (x + (2 : ℤ) • (M *ᵥ v)) i
  rw [mulVec_add, mulVec_sub, mulVec_mulVec, hM, one_mulVec, hy, mulVec_smul]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end UnitGen
