module

public import Collision
public import Order.Flagship2.RotationCeiling
public import Order.UnitGen.Statement

import Mathlib.Tactic.FinCases

/-!
# Affine permutation models and extension closure of diffuseness

Provides the congruence-mod-2 affine subgroup `congr2AffineSubgroup n ≤ Equiv.Perm (Fin n → ℤ)`
with its linear-part and mod-2 translation homomorphisms (`linHom`, `mod2TransHom`), shared
factorization and kernel-identification helpers for explicit affine models (`NonSolvable.G`,
`Irred4D.G`), left-orderability of `Multiplicative (Fin n → ℤ)`
(`isLeftOrderable_multiplicative_fin_int`), and closure of `Collision.Diffuse` under group
extensions (`diffuse_of_hom`).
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
        le_antisymm := fun _ _ _ _ ↦ Multiplicative.toAdd.injective (Subsingleton.elim _ _)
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
        map_mul' := fun _ _ ↦ Multiplicative.toAdd.injective (funext fun i ↦ by simp [toAdd_mul]) }
    have hkerInj : Function.Injective kerEmbed := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      refine Subtype.ext (Multiplicative.toAdd.injective (funext fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i))
      · exact (Multiplicative.ofAdd.injective hx).trans (Multiplicative.ofAdd.injective hy).symm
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
  have hqg_eq1 : q g = 1 := hq₀_ext.eq_one_of_mul_mem
    (by rw [← hqa₀, ← map_mul]; exact Finset.mem_image_of_mem q hg1)
    (by rw [← hqa₀, ← map_inv, ← map_mul]; exact Finset.mem_image_of_mem q hg2)
  let gK : q.ker := ⟨g, hqg_eq1⟩
  have hmul_mem : ∀ {x : H} (hx1 : q x = 1) (hxA : x * a₀ ∈ A), ⟨x, hx1⟩ * k₀ ∈ B := by
    intro x hx1 hxA
    refine Finset.mem_image.mpr ⟨⟨x * a₀, Finset.mem_filter.mpr ⟨hxA, by
      rw [map_mul, hx1, one_mul, hqa₀]⟩⟩, Finset.mem_attach _ _, ?_⟩
    apply Subtype.ext; rw [← hk₀_eq]
    change (x * a₀) * a₁⁻¹ = x * (a₀ * a₁⁻¹); rw [mul_assoc]
  exact congrArg Subtype.val (hk₀_ext.eq_one_of_mul_mem
    (hmul_mem hqg_eq1 hg1) (hmul_mem (by rw [map_inv, hqg_eq1, inv_one]) hg2))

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
  simp only [permLinPart, Matrix.of_apply, h (Pi.single j 1), h0, Pi.add_apply,
    add_sub_cancel_right]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private theorem map_one_zmod2 (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom (ZMod 2)) = 1 :=
  Matrix.map_one (Int.castRingHom (ZMod 2)) (map_zero _) (map_one _)

/-- The subgroup of `Equiv.Perm (Fin n → ℤ)` consisting of `GL_n(ℤ)`-affine permutations whose
linear part is congruent to the identity matrix modulo `2`. -/
def congr2AffineSubgroup (n : ℕ) : Subgroup (Equiv.Perm (Fin n → ℤ)) where
  carrier := { g | IsCongr2Affine g }
  one_mem' := by
    have hlin : permLinPart (1 : Equiv.Perm (Fin n → ℤ)) = 1 :=
      permLinPart_eq_of_affine (M := 1) (t := 0) fun x ↦ by simp
    exact ⟨fun x ↦ by simp [hlin], ⟨1, by simp [hlin]⟩, by rw [hlin]; exact map_one_zmod2 n⟩
  mul_mem' {a b} ha hb := by
    have hmul : ∀ x, (a * b) x = (permLinPart a * permLinPart b) *ᵥ x +
        (permLinPart a *ᵥ b 0 + a 0) := fun x ↦ by
      change a (b x) = _; rw [ha.1, hb.1, mulVec_add, mulVec_mulVec, add_assoc]
    have hlin : permLinPart (a * b) = permLinPart a * permLinPart b :=
      permLinPart_eq_of_affine hmul
    obtain ⟨Ma', hMa1, hMa2⟩ := ha.2.1; obtain ⟨Mb', hMb1, hMb2⟩ := hb.2.1
    refine ⟨fun x ↦ ?_, ⟨Mb' * Ma', ?_, ?_⟩, ?_⟩
    · have h0 : (a * b) 0 = permLinPart a *ᵥ b 0 + a 0 := by simpa using hmul 0
      rw [hlin, h0]; exact hmul x
    · rw [hlin, mul_assoc, ← mul_assoc (permLinPart b), hMb1, one_mul, hMa1]
    · rw [hlin, mul_assoc, ← mul_assoc Ma', hMa2, one_mul, hMb2]
    · rw [hlin, Matrix.map_mul, ha.2.2, hb.2.2, mul_one]
  inv_mem' {a} ha := by
    obtain ⟨M', hM1, hM2⟩ := ha.2.1
    have hinv : ∀ x, a⁻¹ x = M' *ᵥ x + -(M' *ᵥ a 0) := fun x ↦ a.injective <| by
      have hax : a (a⁻¹ x) = x := by change (a * a⁻¹) x = x; rw [mul_inv_cancel]; rfl
      rw [hax, ha.1, mulVec_add, mulVec_neg, mulVec_mulVec, mulVec_mulVec,
        hM1, one_mulVec, one_mulVec, add_assoc, neg_add_cancel, add_zero]
    have hlin : permLinPart a⁻¹ = M' := permLinPart_eq_of_affine hinv
    have hmod2 : M'.map (Int.castRingHom (ZMod 2)) = 1 := by
      have h1 := congrArg (Matrix.map · (Int.castRingHom (ZMod 2))) hM1
      rw [Matrix.map_mul, ha.2.2, one_mul, map_one_zmod2] at h1; exact h1
    refine ⟨fun x ↦ ?_, ⟨permLinPart a, hlin ▸ hM2, hlin ▸ hM1⟩, hlin ▸ hmod2⟩
    have h0 : a⁻¹ 0 = -(M' *ᵥ a 0) := by simpa using hinv 0
    rw [hlin, h0]; exact hinv x

theorem affineGlide_mem_congr2Affine {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {y : Fin n → ℤ}
    (hM : M * M = 1) (hy : M *ᵥ y = y)
    (hmod2 : M.map (Int.castRingHom (ZMod 2)) = 1) :
    affineGlide M y hM hy ∈ congr2AffineSubgroup n := by
  have hlin : permLinPart (affineGlide M y hM hy) = M :=
    permLinPart_eq_of_affine (M := M) (t := y) fun _ ↦ rfl
  exact ⟨fun _ ↦ by rw [hlin]; change M *ᵥ _ + y = M *ᵥ _ + (M *ᵥ 0 + y); simp,
    ⟨M, by rw [hlin]; exact hM, by rw [hlin]; exact hM⟩, by rwa [hlin]⟩

theorem evenTrans_mem_congr2Affine {n : ℕ} (v : Fin n → ℤ) :
    evenTrans v ∈ congr2AffineSubgroup n := by
  have hlin : permLinPart (evenTrans v) = 1 :=
    permLinPart_eq_of_affine (M := 1) (t := (2 : ℤ) • v) fun x ↦ by
      change x + (2 : ℤ) • v = 1 *ᵥ x + (2 : ℤ) • v; simp
  exact ⟨fun _ ↦ by rw [hlin]; change _ + (2 : ℤ) • v = 1 *ᵥ _ + (0 + (2 : ℤ) • v); simp,
    ⟨1, by simp [hlin]⟩, hlin ▸ map_one_zmod2 n⟩

/-- Linear-part homomorphism `congr2AffineSubgroup n →* Matrix (Fin n) (Fin n) ℤ`. -/
def linHom (n : ℕ) : congr2AffineSubgroup n →* Matrix (Fin n) (Fin n) ℤ where
  toFun g := permLinPart g.1
  map_one' := permLinPart_eq_of_affine (M := 1) (t := 0) fun x ↦ by simp
  map_mul' a b := permLinPart_eq_of_affine (M := permLinPart a.1 * permLinPart b.1)
    (t := permLinPart a.1 *ᵥ b.1 0 + a.1 0) fun x ↦ by
      change a.1 (b.1 x) = _; rw [a.2.1, b.2.1, mulVec_add, mulVec_mulVec, add_assoc]

/-- Mod-2 translation homomorphism `congr2AffineSubgroup n →* Multiplicative (Fin n → ZMod 2)`. -/
def mod2TransHom (n : ℕ) : congr2AffineSubgroup n →* Multiplicative (Fin n → ZMod 2) where
  toFun g := Multiplicative.ofAdd fun i ↦ (g.1 0 i : ZMod 2)
  map_one' := Multiplicative.toAdd.injective (funext fun _ ↦ by simp)
  map_mul' a b := Multiplicative.toAdd.injective (funext fun i ↦ by
    simp only [toAdd_ofAdd, toAdd_mul, Pi.add_apply]
    change (((a.1 (b.1 0)) i : ℤ) : ZMod 2) = (a.1 0 i : ZMod 2) + (b.1 0 i : ZMod 2)
    rw [a.2.1, Pi.add_apply, Int.cast_add, add_comm]
    congr 1
    have hmul : ((permLinPart a.1 *ᵥ b.1 0) i : ZMod 2) =
        ((permLinPart a.1).map (Int.castRingHom (ZMod 2)) *ᵥ (fun j ↦ (b.1 0 j : ZMod 2))) i := by
      simp [Matrix.mulVec, dotProduct]
    rw [hmul, a.2.2.2, one_mulVec])

/-- Any `g ∈ congr2AffineSubgroup n` with linear part `1` and trivial mod-2 translation is an
`evenTrans v`. -/
theorem eq_evenTrans_of_lin_eq_one {n : ℕ} (g : congr2AffineSubgroup n)
    (hlin : linHom n g = 1) (hmod2 : mod2TransHom n g = 1) :
    ∃ v : Fin n → ℤ, g.1 = evenTrans v := by
  have heven : ∀ i : Fin n, ∃ k : ℤ, g.1 0 i = 2 * k := fun i ↦
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (congrFun (Multiplicative.ofAdd.injective hmod2) i)
  choose v hv using heven
  refine ⟨v, ?_⟩
  ext x i
  change g.1 x i = (x + (2 : ℤ) • v) i
  rw [g.2.1 x, show permLinPart g.1 = 1 from hlin, one_mulVec]; simp [hv i]

theorem evenTrans_injective (n : ℕ) : Function.Injective (evenTrans (n := n)) := fun u v h ↦ by
  ext i
  have h0 := congrArg (fun f : Equiv.Perm (Fin n → ℤ) ↦ f 0 i) h
  change 0 + 2 * u i = 0 + 2 * v i at h0; omega

theorem evenTrans_add {n : ℕ} (u v : Fin n → ℤ) :
    evenTrans (u + v) = evenTrans u * evenTrans v := by
  ext x i; change x i + 2 * (u i + v i) = (x i + 2 * v i) + 2 * u i; ring

theorem affineGlide_sq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {y : Fin n → ℤ}
    (hM : M * M = 1) (hy : M *ᵥ y = y) :
    affineGlide M y hM hy ^ 2 = evenTrans y := by
  ext x i; rw [sq]
  change (M *ᵥ (M *ᵥ x + y) + y) i = x i + 2 * y i
  rw [mulVec_add, mulVec_mulVec, hM, one_mulVec, hy]; simp only [Pi.add_apply]; ring

theorem affineGlide_conj_evenTrans {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {y : Fin n → ℤ}
    (hM : M * M = 1) (hy : M *ᵥ y = y) (v : Fin n → ℤ) :
    affineGlide M y hM hy * evenTrans v * (affineGlide M y hM hy)⁻¹ =
      evenTrans (M *ᵥ v) := by
  ext x i
  change (M *ᵥ ((M *ᵥ x - y) + (2 : ℤ) • v) + y) i = (x + (2 : ℤ) • (M *ᵥ v)) i
  rw [mulVec_add, mulVec_sub, mulVec_mulVec, hM, one_mulVec, hy, mulVec_smul]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-! ### Shared projection and kernel-identification builders for affine subgroups -/

/-- The subgroup of `congr2AffineSubgroup n` whose linear part lies in the image of a matrix
homomorphism `evalMat : Q →* Matrix (Fin n) (Fin n) ℤ`. -/
def affinePullbackSubgroup {n : ℕ} {Q : Type*} [Group Q]
    (evalMat : Q →* Matrix (Fin n) (Fin n) ℤ) : Subgroup (Equiv.Perm (Fin n → ℤ)) where
  carrier := { x | ∃ h : x ∈ congr2AffineSubgroup n, ∃ w : Q, evalMat w = linHom n ⟨x, h⟩ }
  one_mem' := ⟨(congr2AffineSubgroup n).one_mem, 1, by rw [map_one]; exact (linHom n).map_one.symm⟩
  mul_mem' := by
    rintro a b ⟨ha, wa, hwa⟩ ⟨hb, wb, hwb⟩
    exact ⟨(congr2AffineSubgroup n).mul_mem ha hb, wa * wb, by
      rw [map_mul, hwa, hwb]; exact ((linHom n).map_mul ⟨a, ha⟩ ⟨b, hb⟩).symm⟩
  inv_mem' := by
    rintro a ⟨ha, wa, hwa⟩
    refine ⟨(congr2AffineSubgroup n).inv_mem ha, wa⁻¹, ?_⟩
    have h1 : evalMat wa⁻¹ * evalMat wa = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have h2 : linHom n ⟨a, ha⟩ * linHom n ⟨a⁻¹, (congr2AffineSubgroup n).inv_mem ha⟩ = 1 := by
      rw [← map_mul]
      exact (congrArg (linHom n) (Subtype.ext (mul_inv_cancel a))).trans (linHom n).map_one
    calc evalMat wa⁻¹ = evalMat wa⁻¹ * (linHom n ⟨a, ha⟩ *
            linHom n ⟨a⁻¹, (congr2AffineSubgroup n).inv_mem ha⟩) := by rw [h2, mul_one]
      _ = (evalMat wa⁻¹ * evalMat wa) *
            linHom n ⟨a⁻¹, (congr2AffineSubgroup n).inv_mem ha⟩ := by rw [hwa, mul_assoc]
      _ = linHom n ⟨a⁻¹, (congr2AffineSubgroup n).inv_mem ha⟩ := by rw [h1, one_mul]

/-- Factor the linear-part homomorphism on an affine subgroup `G ≤ affinePullbackSubgroup evalMat`
through an injective representation `evalMat : Q →* Matrix (Fin n) (Fin n) ℤ`. -/
noncomputable def factorLinProj {n : ℕ} {Q : Type*} [Group Q]
    {G : Subgroup (Equiv.Perm (Fin n → ℤ))}
    (evalMat : Q →* Matrix (Fin n) (Fin n) ℤ) (hinj : Function.Injective evalMat)
    (hG : G ≤ affinePullbackSubgroup evalMat) : G →* Q where
  toFun g := Classical.choose (hG g.2).2
  map_one' := hinj <| by
    rw [Classical.choose_spec (hG (1 : G).2).2, map_one]; exact (linHom n).map_one
  map_mul' a b := hinj <| by
    rw [Classical.choose_spec (hG (a * b).2).2, map_mul,
      Classical.choose_spec (hG a.2).2, Classical.choose_spec (hG b.2).2]
    exact (linHom n).map_mul ⟨a.1, (hG a.2).1⟩ ⟨b.1, (hG b.2).1⟩

theorem evalMat_factorLinProj {n : ℕ} {Q : Type*} [Group Q]
    {G : Subgroup (Equiv.Perm (Fin n → ℤ))}
    (evalMat : Q →* Matrix (Fin n) (Fin n) ℤ) (hinj : Function.Injective evalMat)
    (hG : G ≤ affinePullbackSubgroup evalMat) (g : G) :
    evalMat (factorLinProj evalMat hinj hG g) = linHom n ⟨g.1, (hG g.2).1⟩ :=
  Classical.choose_spec (hG g.2).2

/-- Identify `π.ker ≃* Multiplicative (Fin n → ℤ)` when `π.ker` consists exactly of the even
translations `evenTrans v` inside `G ≤ congr2AffineSubgroup n`. -/
noncomputable def kerEquivEvenTrans {n : ℕ} {Q : Type*} [Group Q]
    {G : Subgroup (Equiv.Perm (Fin n → ℤ))} (π : G →* Q)
    (htrans : ∀ v : Fin n → ℤ, evenTrans v ∈ G)
    (hπ_trans : ∀ v : Fin n → ℤ, π ⟨evenTrans v, htrans v⟩ = 1)
    (hsurj : ∀ g : π.ker, ∃ v : Fin n → ℤ, g.1.1 = evenTrans v) :
    π.ker ≃* Multiplicative (Fin n → ℤ) := by
  let toKer : Multiplicative (Fin n → ℤ) →* π.ker :=
    { toFun := fun v ↦ ⟨⟨evenTrans (Multiplicative.toAdd v), htrans _⟩, hπ_trans _⟩
      map_one' := Subtype.ext (Subtype.ext (by ext x i; change x i + 2 * 0 = x i; ring))
      map_mul' := fun u v ↦ Subtype.ext (Subtype.ext (by
        change evenTrans (Multiplicative.toAdd (u * v)) =
          evenTrans (Multiplicative.toAdd u) * evenTrans (Multiplicative.toAdd v)
        rw [toAdd_mul, evenTrans_add])) }
  have hbij : Function.Bijective toKer :=
    ⟨fun u v huv ↦ Multiplicative.toAdd.injective
        (evenTrans_injective n (congrArg (fun x : π.ker ↦ x.1.1) huv)),
     fun g ↦ let ⟨v, hv⟩ := hsurj g; ⟨Multiplicative.ofAdd v, Subtype.ext (Subtype.ext hv.symm)⟩⟩
  exact (MulEquiv.ofBijective toKer hbij).symm

theorem conjAddEquiv_kerEquivEvenTrans_glide {n : ℕ} {Q : Type*} [Group Q]
    {G : Subgroup (Equiv.Perm (Fin n → ℤ))} (π : G →* Q)
    (htrans : ∀ v : Fin n → ℤ, evenTrans v ∈ G)
    (hπ_trans : ∀ v : Fin n → ℤ, π ⟨evenTrans v, htrans v⟩ = 1)
    (hsurj : ∀ g : π.ker, ∃ v : Fin n → ℤ, g.1.1 = evenTrans v)
    {M : Matrix (Fin n) (Fin n) ℤ} {y : Fin n → ℤ} (hM : M * M = 1) (hy : M *ᵥ y = y)
    (hg : affineGlide M y hM hy ∈ G) (v : Fin n → ℤ) :
    conjAddEquiv π (kerEquivEvenTrans π htrans hπ_trans hsurj) ⟨affineGlide M y hM hy, hg⟩ v =
      M *ᵥ v := by
  let e := kerEquivEvenTrans π htrans hπ_trans hsurj
  have hsymm : ∀ u : Fin n → ℤ, (e.symm (Multiplicative.ofAdd u) : G).1 = evenTrans u := fun _ ↦ rfl
  have hmem : (⟨⟨affineGlide M y hM hy, hg⟩ * (e.symm (Multiplicative.ofAdd v) : G) *
      ⟨affineGlide M y hM hy, hg⟩⁻¹, by
      have hv : π (e.symm (Multiplicative.ofAdd v) : G) = 1 := (e.symm _).2; simp [hv]⟩ : π.ker) =
      e.symm (Multiplicative.ofAdd (M *ᵥ v)) :=
    Subtype.ext (Subtype.ext (by
      change affineGlide M y hM hy * (e.symm (Multiplicative.ofAdd v) : G).1 *
        (affineGlide M y hM hy)⁻¹ = evenTrans (M *ᵥ v)
      rw [hsymm, affineGlide_conj_evenTrans]))
  unfold conjAddEquiv
  simp only [AddEquiv.coe_mk, Equiv.coe_fn_mk]
  change Multiplicative.toAdd (e _) = M *ᵥ v
  rw [hmem, MulEquiv.apply_symm_apply, toAdd_ofAdd]

theorem squareVec_kerEquivEvenTrans_glide {n : ℕ} {Q : Type*} [Group Q]
    {G : Subgroup (Equiv.Perm (Fin n → ℤ))} (π : G →* Q)
    (htrans : ∀ v : Fin n → ℤ, evenTrans v ∈ G)
    (hπ_trans : ∀ v : Fin n → ℤ, π ⟨evenTrans v, htrans v⟩ = 1)
    (hsurj : ∀ g : π.ker, ∃ v : Fin n → ℤ, g.1.1 = evenTrans v)
    {M : Matrix (Fin n) (Fin n) ℤ} {y : Fin n → ℤ} (hM : M * M = 1) (hy : M *ᵥ y = y)
    (hg : affineGlide M y hM hy ∈ G) (hsq : π (⟨affineGlide M y hM hy, hg⟩ ^ 2) = 1) :
    squareVec π (kerEquivEvenTrans π htrans hπ_trans hsurj) ⟨affineGlide M y hM hy, hg⟩ hsq = y := by
  let e := kerEquivEvenTrans π htrans hπ_trans hsurj
  have hmem : (⟨⟨affineGlide M y hM hy, hg⟩ ^ 2, hsq⟩ : π.ker) =
      e.symm (Multiplicative.ofAdd y) :=
    Subtype.ext (Subtype.ext (affineGlide_sq hM hy))
  unfold squareVec
  change Multiplicative.toAdd (e _) = y
  rw [hmem, MulEquiv.apply_symm_apply, toAdd_ofAdd]

end UnitGen
