module

public import Order.Amen.Statement
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Delayed subgroup closure for nilpotent groups

This file proves `nilpotent_subgroup_abelianizationRatMap_bijective`: if `N` is a nilpotent group
and `N₀ ≤ N` is any subgroup whose induced map `ℚ ⊗[ℤ] Additive (Abelianization N₀) →ₗ[ℚ]
ℚ ⊗[ℤ] Additive (Abelianization N)` is surjective, then this map is bijective. No finite-generation,
torsion-freeness, or finite-rank assumption is needed.

The proof works directly along the lower central series
`L_k = (⊤ : Subgroup N).lowerCentralSeries k`:
1. Surjectivity gives that every `x ∈ N` has a positive power congruent to an element of `N₀`
   modulo `L_1(N) = commutator N`.
2. Induction on `k` using the bi-additivity of commutators `L_k(N) × N → L_{k+1}(N) / L_{k+2}(N)`
   shows every `g ∈ L_k(N)` has a positive power congruent to an element of `L_k(N₀)` modulo
   `L_{k+1}(N)`.
3. Ascending through `N ⧸ L_j(N)` using centrality of `L_{j-1}(N) / L_j(N)` eliminates the error
   term all the way to `L_c(N) = ⊥`, proving every `g ∈ L_k(N)` has a positive power in `L_k(N₀)`.
4. Taking `k = 1` shows `(N₀ ∩ [N, N]) / [N₀, N₀]` is torsion, giving injectivity of
   `abelianizationRatMap N₀.subtype`.
5. Taking `N₀ = ⊥` and `k = 0` also yields the corollary that every nontrivial torsion-free
   nilpotent group has nontrivial rationalized abelianization.
-/

@[expose] public section

namespace AmenUP.DelayedClosure

open scoped TensorProduct commutatorElement

/-! ### Pure tensors and torsion kernel in `ℚ ⊗[ℤ] M` -/

/-- Every element of `ℚ ⊗[ℤ] M` is a single pure tensor `(1 / d : ℚ) ⊗ₜ m` with `0 < d`. -/
lemma rat_tensor_exists_pure {M : Type*} [AddCommGroup M] (x : ℚ ⊗[ℤ] M) :
    ∃ (d : ℕ) (m : M), 0 < d ∧ x = ((1 : ℚ) / (d : ℚ)) ⊗ₜ[ℤ] m := by
  induction x using TensorProduct.inductionOn with
  | tmul q m =>
    refine ⟨q.den, q.num • m, q.pos, ?_⟩
    have hq : q = q.num • ((1 : ℚ) / (q.den : ℚ)) := by
      rw [zsmul_eq_mul, one_div, ← div_eq_mul_inv, Rat.num_div_den]
    conv_lhs => rw [hq]
    rw [TensorProduct.smul_tmul]
  | add x y ihx ihy =>
    obtain ⟨d₁, m₁, hd₁, rfl⟩ := ihx
    obtain ⟨d₂, m₂, hd₂, rfl⟩ := ihy
    refine ⟨d₁ * d₂, d₂ • m₁ + d₁ • m₂, Nat.mul_pos hd₁ hd₂, ?_⟩
    rw [TensorProduct.tmul_add, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul]
    have hd1' : (d₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁.ne'
    have hd2' : (d₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd₂.ne'
    congr 1
    · congr 1; simp [nsmul_eq_mul]; field_simp
    · congr 1; simp [nsmul_eq_mul]; field_simp

/-- If `1 ⊗ₜ m = 0` in `ℚ ⊗[ℤ] M`, then `m` is torsion (`∃ k > 0, k • m = 0`). -/
lemma exists_pos_nsmul_eq_zero_of_one_tmul_eq_zero {M : Type*} [AddCommGroup M] {m : M}
    (hm : ((1 : ℚ) ⊗ₜ[ℤ] m) = 0) : ∃ k : ℕ, 0 < k ∧ k • m = 0 := by
  let S : Submonoid ℤ := nonZeroDivisors ℤ
  let mkLoc : ℚ → M → LocalizedModule S M :=
    fun q x => LocalizedModule.mk (q.num • x)
      ⟨(q.den : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast q.den_nz)⟩
  have hmk_eq : ∀ (a : ℤ) (b : ℕ) (hb : b ≠ 0) (x : M),
      mkLoc ((a : ℚ) / (b : ℚ)) x =
        LocalizedModule.mk (a • x)
          ⟨(b : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hb)⟩ := by
    intro a b hb x
    dsimp only [mkLoc]
    rw [LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    have hq : ((a : ℚ) / (b : ℚ)).num * (b : ℤ) = a * (((a : ℚ) / (b : ℚ)).den : ℤ) := by
      have h1 : (((a : ℚ) / (b : ℚ)).num : ℚ) / (((a : ℚ) / (b : ℚ)).den : ℚ) =
          (a : ℚ) / (b : ℚ) := Rat.num_div_den _
      have hb' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
      have hd' : (((a : ℚ) / (b : ℚ)).den : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr ((a : ℚ) / (b : ℚ)).den_nz
      have h2 : (((a : ℚ) / (b : ℚ)).num : ℚ) * (b : ℚ) =
          (a : ℚ) * (((a : ℚ) / (b : ℚ)).den : ℚ) := by
        field_simp at h1; linarith
      exact_mod_cast h2
    simp only [one_smul, Submonoid.smul_def, smul_smul]
    congr 1; linarith
  let B : ℚ →ₗ[ℤ] M →ₗ[ℤ] LocalizedModule S M :=
    { toFun := fun q =>
        { toFun := fun x => mkLoc q x
          map_add' := fun x y => by
            dsimp only [mkLoc]
            rw [smul_add, LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
            refine ⟨1, ?_⟩
            simp only [one_smul, Submonoid.smul_def, Submonoid.coe_mul, smul_add, smul_smul]
            congr 1 <;> (congr 1; ring)
          map_smul' := fun z x => by
            dsimp only [mkLoc, RingHom.id_apply]
            let s : S := ⟨(q.den : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast q.den_nz)⟩
            let mkS : M →+ LocalizedModule S M :=
              AddMonoidHom.mk' (fun y => LocalizedModule.mk y s) (fun y₁ y₂ => by
                rw [LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
                refine ⟨1, ?_⟩
                simp only [one_smul, Submonoid.smul_def, Submonoid.coe_mul, smul_add, smul_smul])
            rw [smul_comm q.num z x]
            exact map_zsmul mkS z (q.num • x) }
      map_add' := fun q₁ q₂ => by
        ext x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        have hsum : q₁ + q₂ =
            (((q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ) : ℤ) : ℚ) /
              ((q₁.den * q₂.den : ℕ) : ℚ)) := by
          have hd1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_nz
          have hd2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_nz
          conv_lhs => rw [← q₁.num_div_den, ← q₂.num_div_den]
          push_cast
          field_simp
        rw [hsum, hmk_eq _ _ (Nat.mul_ne_zero q₁.den_nz q₂.den_nz)]
        dsimp only [mkLoc]
        rw [LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
        refine ⟨1, ?_⟩
        simp only [one_smul, Submonoid.smul_def, Submonoid.coe_mul, Nat.cast_mul, add_smul,
          smul_add, smul_smul]
        congr 1 <;> (congr 1; ring)
      map_smul' := fun z q => by
        ext x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]
        have hmul : z • q = (((z * q.num : ℤ) : ℚ) / (q.den : ℚ)) := by
          rw [zsmul_eq_mul]
          conv_lhs => rw [← q.num_div_den]
          push_cast
          ring
        rw [hmul, hmk_eq _ _ q.den_nz]
        dsimp only [mkLoc]
        let s : S := ⟨(q.den : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast q.den_nz)⟩
        let mkS : M →+ LocalizedModule S M :=
          AddMonoidHom.mk' (fun y => LocalizedModule.mk y s) (fun y₁ y₂ => by
            rw [LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
            refine ⟨1, ?_⟩
            simp only [one_smul, Submonoid.smul_def, Submonoid.coe_mul, smul_add, smul_smul])
        rw [mul_smul]
        exact map_zsmul mkS z (q.num • x) }
  let F : (ℚ ⊗[ℤ] M) →ₗ[ℤ] LocalizedModule S M := TensorProduct.lift B
  have hF0 : F ((1 : ℚ) ⊗ₜ[ℤ] m) = 0 := by rw [hm, map_zero]
  have hmk0 : LocalizedModule.mk m (1 : S) = LocalizedModule.mk (0 : M) (1 : S) := by
    have h1 : F ((1 : ℚ) ⊗ₜ[ℤ] m) = mkLoc 1 m := rfl
    rw [h1] at hF0
    have h2 : mkLoc 1 m = LocalizedModule.mk m (1 : S) := by
      dsimp only [mkLoc]
      change LocalizedModule.mk ((1 : ℤ) • m) ⟨(1 : ℤ), _⟩ = LocalizedModule.mk m (1 : S)
      rw [one_smul]; rfl
    rw [← h2, hF0, LocalizedModule.zero_mk]
  rw [LocalizedModule.mk_eq] at hmk0
  obtain ⟨u, hu⟩ := hmk0
  have hu0 : (u : ℤ) ≠ 0 := nonZeroDivisors.ne_zero u.2
  have hum : (u : ℤ) • m = 0 := by simpa [Submonoid.smul_def] using hu
  refine ⟨(u : ℤ).natAbs, Int.natAbs_pos.mpr hu0, ?_⟩
  rcases Int.natAbs_eq (u : ℤ) with h | h
  · rw [← natCast_zsmul, ← h, hum]
  · have : -((u : ℤ) • m) = 0 := by rw [hum, neg_zero]
    rw [← neg_smul] at this
    rw [← natCast_zsmul]
    have h' : ((u : ℤ).natAbs : ℤ) = -(u : ℤ) := by omega
    rw [h']
    exact this

/-- If `k • m = 0` for some `k > 0`, then `q ⊗ₜ m = 0` in `ℚ ⊗[ℤ] M`. -/
lemma tmul_eq_zero_of_pos_nsmul_eq_zero {M : Type*} [AddCommGroup M] (q : ℚ) {m : M}
    {k : ℕ} (hk : 0 < k) (hkm : k • m = 0) : (q ⊗ₜ[ℤ] m) = 0 := by
  have hk' : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hq : q = (q / (k : ℚ)) * (k : ℚ) := by field_simp
  calc q ⊗ₜ[ℤ] m = ((k : ℤ) • (q / (k : ℚ))) ⊗ₜ[ℤ] m := by
        rw [zsmul_eq_mul, Int.cast_natCast, mul_comm, ← hq]
    _ = (q / (k : ℚ)) ⊗ₜ[ℤ] ((k : ℤ) • m) := TensorProduct.smul_tmul _ _ _
    _ = (q / (k : ℚ)) ⊗ₜ[ℤ] (k • m) := by rw [natCast_zsmul]
    _ = 0 := by rw [hkm, TensorProduct.tmul_zero]

/-! ### Commutator bi-additivity along the lower central series -/

section LowerCentral

variable {N : Type*} [Group N]

/-- Shorthand for the `k`-th lower central series subgroup of `N`. -/
abbrev lcs (N : Type*) [Group N] (k : ℕ) : Subgroup N :=
  (⊤ : Subgroup N).lowerCentralSeries k

/-- In `N ⧸ lcs N (k + 2)`, every element of `lcs N (k + 1)` is central. -/
lemma mk_lowerCentral_commute (k : ℕ) {z : N} (hz : z ∈ lcs N (k + 1)) (g : N) :
    Commute (QuotientGroup.mk (s := lcs N (k + 2)) g)
      (QuotientGroup.mk (s := lcs N (k + 2)) z) := by
  rw [commute_iff_eq]
  have hcomm : ⁅g, z⁆ ∈ lcs N (k + 2) := by
    rw [lcs, Subgroup.lowerCentralSeries_succ]
    have h1 : ⁅z, g⁆ ∈ ⁅(⊤ : Subgroup N).lowerCentralSeries (k + 1), (⊤ : Subgroup N)⁆ :=
      Subgroup.commutator_mem_commutator hz (Subgroup.mem_top g)
    have h2 : ⁅g, z⁆ = ⁅z, g⁆⁻¹ := by
      simp [commutatorElement_def, mul_assoc]
    rw [h2]
    exact Subgroup.inv_mem _ h1
  have hq : (QuotientGroup.mk (s := lcs N (k + 2)) ⁅g, z⁆) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hcomm
  rw [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
    QuotientGroup.mk_inv, QuotientGroup.mk_inv] at hq
  have h1 := congrArg (fun x => x * QuotientGroup.mk (s := lcs N (k + 2)) z *
      QuotientGroup.mk (s := lcs N (k + 2)) g) hq
  simp only [mul_assoc, inv_mul_cancel, mul_one, one_mul] at h1
  exact h1

/-- For `u ∈ lcs N k`, the map `x ↦ mk ⁅u, x⁆` is a homomorphism `N →* N ⧸ lcs N (k + 2)`. -/
def commRightHom (k : ℕ) (u : lcs N k) : N →* N ⧸ lcs N (k + 2) where
  toFun x := QuotientGroup.mk ⁅u.1, x⁆
  map_one' := by simp; rfl
  map_mul' x y := by
    have hid : ⁅u.1, x * y⁆ = ⁅u.1, x⁆ * (x * ⁅u.1, y⁆ * x⁻¹) := by
      simp [commutatorElement_def, mul_assoc]
    rw [hid, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv]
    have huy : ⁅u.1, y⁆ ∈ lcs N (k + 1) := by
      rw [lcs, Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mem_commutator u.2 (Subgroup.mem_top y)
    have hcomm := mk_lowerCentral_commute k huy x
    rw [hcomm.eq, mul_inv_cancel_right]

/-- For `u ∈ lcs N k` and `w ∈ commutator N`, `⁅u, w⁆ ∈ lcs N (k + 2)`. -/
lemma comm_mem_lowerCentral_of_mem_commutator (k : ℕ) {u : N} (hu : u ∈ lcs N k)
    {w : N} (hw : w ∈ commutator N) :
    ⁅u, w⁆ ∈ lcs N (k + 2) := by
  rw [← QuotientGroup.eq_one_iff]
  change commRightHom k ⟨u, hu⟩ w = 1
  have hcomm_im : ∀ x y : N, Commute (commRightHom k ⟨u, hu⟩ x) (commRightHom k ⟨u, hu⟩ y) := by
    intro x y
    have hy : ⁅u, y⁆ ∈ lcs N (k + 1) := by
      rw [lcs, Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mem_commutator hu (Subgroup.mem_top y)
    exact mk_lowerCentral_commute k hy ⁅u, x⁆
  rw [commutator_eq_closure] at hw
  refine Subgroup.closure_induction
    (p := fun z _ => commRightHom k ⟨u, hu⟩ z = 1) ?_ (map_one _)
    (fun a b _ _ ha hb => by rw [map_mul, ha, hb, mul_one])
    (fun a _ ha => by rw [map_inv, ha, inv_one]) hw
  rintro _ ⟨a, b, rfl⟩
  rw [map_commutatorElement]
  exact commutatorElement_eq_one_iff_commute.mpr (hcomm_im a b)

/-- For fixed `v ∈ N`, the map `u ↦ mk ⁅u, v⁆` is a homomorphism
`lcs N k →* N ⧸ lcs N (k + 2)`. -/
def commLeftHom (k : ℕ) (v : N) : lcs N k →* N ⧸ lcs N (k + 2) where
  toFun u := QuotientGroup.mk ⁅u.1, v⁆
  map_one' := by simp; rfl
  map_mul' u₁ u₂ := by
    have hid : ⁅u₁.1 * u₂.1, v⁆ = (u₁.1 * ⁅u₂.1, v⁆ * u₁.1⁻¹) * ⁅u₁.1, v⁆ := by
      simp [commutatorElement_def, mul_assoc]
    change QuotientGroup.mk ⁅u₁.1 * u₂.1, v⁆ = _
    rw [hid, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv]
    have hu2v : ⁅u₂.1, v⁆ ∈ lcs N (k + 1) := by
      rw [lcs, Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mem_commutator u₂.2 (Subgroup.mem_top v)
    have hu1v : ⁅u₁.1, v⁆ ∈ lcs N (k + 1) := by
      rw [lcs, Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mem_commutator u₁.2 (Subgroup.mem_top v)
    have hc1 := mk_lowerCentral_commute k hu2v u₁.1
    rw [hc1.eq, mul_inv_cancel_right]
    exact (mk_lowerCentral_commute k hu1v ⁅u₂.1, v⁆).eq

/-- Power-congruence step for a single commutator `⁅u, v⁆` modulo `lcs N (k + 2)`. -/
lemma comm_pow_congr (k : ℕ) {u u₀ : N} (hu : u ∈ lcs N k)
    (hu₀ : u₀ ∈ lcs N k) {v v₀ : N} {m₁ m₂ : ℕ}
    (hdu : u ^ m₁ * u₀⁻¹ ∈ lcs N (k + 1))
    (hdv : v ^ m₂ * v₀⁻¹ ∈ commutator N) :
    (QuotientGroup.mk (s := lcs N (k + 2)) ⁅u, v⁆) ^ (m₁ * m₂) =
      QuotientGroup.mk (s := lcs N (k + 2)) ⁅u₀, v₀⁆ := by
  have h1 : (QuotientGroup.mk (s := lcs N (k + 2)) ⁅u, v⁆) ^ m₁ =
      QuotientGroup.mk (s := lcs N (k + 2)) ⁅u₀, v⁆ := by
    have hpow : (commLeftHom k v ⟨u, hu⟩) ^ m₁ =
        commLeftHom k v ⟨u ^ m₁, Subgroup.pow_mem _ hu m₁⟩ := by
      rw [← map_pow]; rfl
    change (commLeftHom k v ⟨u, hu⟩) ^ m₁ = commLeftHom k v ⟨u₀, hu₀⟩
    rw [hpow]
    have hdiff : commLeftHom k v ⟨u ^ m₁ * u₀⁻¹,
        Subgroup.mul_mem _ (Subgroup.pow_mem _ hu m₁) (Subgroup.inv_mem _ hu₀)⟩ = 1 := by
      change QuotientGroup.mk ⁅u ^ m₁ * u₀⁻¹, v⁆ = 1
      rw [QuotientGroup.eq_one_iff, lcs, Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mem_commutator hdu (Subgroup.mem_top v)
    have hmul : (⟨u ^ m₁, Subgroup.pow_mem _ hu m₁⟩ : lcs N k) =
        ⟨u ^ m₁ * u₀⁻¹, Subgroup.mul_mem _ (Subgroup.pow_mem _ hu m₁) (Subgroup.inv_mem _ hu₀)⟩ *
        ⟨u₀, hu₀⟩ := by ext; simp
    rw [hmul, map_mul, hdiff, one_mul]
  rw [pow_mul, h1]
  have hpow2 : (commRightHom k ⟨u₀, hu₀⟩ v) ^ m₂ = commRightHom k ⟨u₀, hu₀⟩ (v ^ m₂) :=
    (map_pow _ _ _).symm
  change (commRightHom k ⟨u₀, hu₀⟩ v) ^ m₂ = commRightHom k ⟨u₀, hu₀⟩ v₀
  rw [hpow2]
  have hdiff2 : commRightHom k ⟨u₀, hu₀⟩ (v ^ m₂ * v₀⁻¹) = 1 := by
    change QuotientGroup.mk ⁅u₀, v ^ m₂ * v₀⁻¹⁆ = 1
    rw [QuotientGroup.eq_one_iff]
    exact comm_mem_lowerCentral_of_mem_commutator k hu₀ hdv
  have hmul2 : v ^ m₂ = (v ^ m₂ * v₀⁻¹) * v₀ := by simp
  rw [hmul2, map_mul, hdiff2, one_mul]

/-- Every element of `lcs N k` has a positive power congruent to an element of
`(lcs N₀ k).map N₀.subtype` modulo `lcs N (k + 1)`, assuming the base case `k = 0`. -/
lemma exists_pow_congr_lowerCentral (N₀ : Subgroup N)
    (hbase : ∀ x : N, ∃ m : ℕ, 0 < m ∧ ∃ x₀ : N₀, x ^ m * (x₀ : N)⁻¹ ∈ commutator N) :
    ∀ k : ℕ, ∀ g ∈ lcs N k,
      ∃ m : ℕ, 0 < m ∧ ∃ h ∈ (lcs N₀ k).map N₀.subtype,
        g ^ m * h⁻¹ ∈ lcs N (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro g _
    obtain ⟨m, hm, x₀, hx₀⟩ := hbase g
    refine ⟨m, hm, x₀.1, ⟨x₀, by simp [lcs], rfl⟩, ?_⟩
    rw [lcs, Subgroup.top_lowerCentralSeries_one]
    exact hx₀
  | succ k ih =>
    let P : Subgroup N :=
      { carrier := {g | g ∈ lcs N (k + 1) ∧
          ∃ m : ℕ, 0 < m ∧ ∃ h ∈ (lcs N₀ (k + 1)).map N₀.subtype,
            g ^ m * h⁻¹ ∈ lcs N (k + 2)}
        one_mem' := ⟨Subgroup.one_mem _, 1, Nat.one_pos, 1, Subgroup.one_mem _, by simp⟩
        mul_mem' := by
          rintro a b ⟨ha, m₁, hm₁, h₁, hh₁, hda⟩ ⟨hb, m₂, hm₂, h₂, hh₂, hdb⟩
          refine ⟨Subgroup.mul_mem _ ha hb, m₁ * m₂, Nat.mul_pos hm₁ hm₂,
            h₁ ^ m₂ * h₂ ^ m₁, Subgroup.mul_mem _ (Subgroup.pow_mem _ hh₁ _)
              (Subgroup.pow_mem _ hh₂ _), ?_⟩
          rw [← QuotientGroup.eq_one_iff]
          have hqA : QuotientGroup.mk (s := lcs N (k + 2)) a ^ m₁ = QuotientGroup.mk h₁ := by
            have := (QuotientGroup.eq_one_iff _).mpr hda
            rw [QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_inv,
              mul_inv_eq_one] at this
            exact this
          have hqB : QuotientGroup.mk (s := lcs N (k + 2)) b ^ m₂ = QuotientGroup.mk h₂ := by
            have := (QuotientGroup.eq_one_iff _).mpr hdb
            rw [QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_inv,
              mul_inv_eq_one] at this
            exact this
          have hcomm_ab : Commute (QuotientGroup.mk (s := lcs N (k + 2)) a)
              (QuotientGroup.mk (s := lcs N (k + 2)) b) :=
            mk_lowerCentral_commute k hb a
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_mul,
            hcomm_ab.mul_pow, pow_mul, hqA, mul_comm m₁ m₂, pow_mul, hqB,
            QuotientGroup.mk_inv, QuotientGroup.mk_mul, QuotientGroup.mk_pow,
            QuotientGroup.mk_pow, mul_inv_cancel]
        inv_mem' := by
          rintro a ⟨ha, m, hm, h, hh, hda⟩
          refine ⟨Subgroup.inv_mem _ ha, m, hm, h⁻¹, Subgroup.inv_mem _ hh, ?_⟩
          rw [← QuotientGroup.eq_one_iff]
          have hqA : QuotientGroup.mk (s := lcs N (k + 2)) a ^ m = QuotientGroup.mk h := by
            have := (QuotientGroup.eq_one_iff _).mpr hda
            rw [QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_inv,
              mul_inv_eq_one] at this
            exact this
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_inv,
            inv_pow, hqA, inv_inv, inv_mul_cancel] }
    have hle : lcs N (k + 1) ≤ P := by
      rw [lcs, Subgroup.lowerCentralSeries_succ, Subgroup.commutator_def]
      refine (Subgroup.closure_le _).mpr ?_
      rintro _ ⟨u, hu, v, _, rfl⟩
      obtain ⟨m₁, hm₁, u₀, hu₀, hdu⟩ := ih u hu
      obtain ⟨m₂, hm₂, v₀, hdv⟩ := hbase v
      obtain ⟨u₀', hu₀', rfl⟩ := hu₀
      have hu₀_mem : u₀'.1 ∈ lcs N k := by
        have hmon : (lcs N₀ k).map N₀.subtype ≤ lcs N k := by
          rw [lcs, lcs, Subgroup.map_lowerCentralSeries]
          exact Subgroup.lowerCentralSeries_mono k le_top
        exact hmon ⟨u₀', hu₀', rfl⟩
      have hcomm_mem : ⁅u₀'.1, v₀.1⁆ ∈ (lcs N₀ (k + 1)).map N₀.subtype := by
        refine ⟨⁅u₀', v₀⁆, ?_, rfl⟩
        rw [lcs, Subgroup.lowerCentralSeries_succ]
        exact Subgroup.commutator_mem_commutator hu₀' (Subgroup.mem_top v₀)
      have hmem_k1 : ⁅u, v⁆ ∈ lcs N (k + 1) := by
        rw [lcs, Subgroup.lowerCentralSeries_succ]
        exact Subgroup.commutator_mem_commutator hu (Subgroup.mem_top v)
      refine ⟨hmem_k1, m₁ * m₂, Nat.mul_pos hm₁ hm₂, ⁅u₀'.1, v₀.1⁆, hcomm_mem, ?_⟩
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_pow,
        QuotientGroup.mk_inv, comm_pow_congr k hu hu₀_mem hdu hdv, mul_inv_cancel]
    intro g hg
    exact (hle hg).2

/-- Ascending elimination of the error term modulo `lcs N (k + 1 + d)`. -/
lemma exists_pow_congr_lowerCentral_add (N₀ : Subgroup N)
    (hbase : ∀ x : N, ∃ m : ℕ, 0 < m ∧ ∃ x₀ : N₀, x ^ m * (x₀ : N)⁻¹ ∈ commutator N)
    (k : ℕ) {g : N} (hg : g ∈ lcs N k) :
    ∀ d : ℕ, ∃ m : ℕ, 0 < m ∧ ∃ h ∈ (lcs N₀ k).map N₀.subtype,
      g ^ m * h⁻¹ ∈ lcs N (k + 1 + d) := by
  intro d
  induction d with
  | zero =>
    simpa using exists_pow_congr_lowerCentral N₀ hbase k g hg
  | succ d ih =>
    obtain ⟨m, hm, h, hh, hdiff⟩ := ih
    let z : N := g ^ m * h⁻¹
    have hz : z ∈ lcs N (k + 1 + d) := hdiff
    obtain ⟨r, hr, h', hh', hdz⟩ := exists_pow_congr_lowerCentral N₀ hbase (k + 1 + d) z hz
    have hh'_le : h' ∈ (lcs N₀ k).map N₀.subtype :=
      Subgroup.map_mono (Subgroup.lowerCentralSeries_antitone ⊤ (by omega)) hh'
    refine ⟨m * r, Nat.mul_pos hm hr, h' * h ^ r,
      Subgroup.mul_mem _ hh'_le (Subgroup.pow_mem _ hh r), ?_⟩
    rw [show k + 1 + d + 1 = (k + d) + 2 by omega] at hdz
    rw [show k + 1 + (d + 1) = (k + d) + 2 by omega]
    rw [← QuotientGroup.eq_one_iff]
    have hcomm_zh : Commute (QuotientGroup.mk (s := lcs N ((k + d) + 2)) z)
        (QuotientGroup.mk (s := lcs N ((k + d) + 2)) h) :=
      (mk_lowerCentral_commute (k + d) (by rwa [show k + d + 1 = k + 1 + d by omega]) h).symm
    have hqz : QuotientGroup.mk (s := lcs N ((k + d) + 2)) z ^ r = QuotientGroup.mk h' := by
      have := (QuotientGroup.eq_one_iff _).mpr hdz
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_inv,
        mul_inv_eq_one] at this
      exact this
    have hgm : g ^ m = z * h := by simp [z]
    rw [QuotientGroup.mk_mul, pow_mul, hgm, QuotientGroup.mk_pow, QuotientGroup.mk_mul,
      hcomm_zh.mul_pow, hqz, QuotientGroup.mk_inv, QuotientGroup.mk_mul, QuotientGroup.mk_pow,
      mul_inv_cancel]

/-- In a nilpotent group `N`, if every element has a positive power congruent to `N₀` modulo
`commutator N`, then every `g ∈ lcs N k` has a positive power in `(lcs N₀ k).map N₀.subtype`. -/
lemma exists_pow_mem_lowerCentral [Group.IsNilpotent N] (N₀ : Subgroup N)
    (hbase : ∀ x : N, ∃ m : ℕ, 0 < m ∧ ∃ x₀ : N₀, x ^ m * (x₀ : N)⁻¹ ∈ commutator N)
    (k : ℕ) {g : N} (hg : g ∈ lcs N k) :
    ∃ m : ℕ, 0 < m ∧ g ^ m ∈ (lcs N₀ k).map N₀.subtype := by
  obtain ⟨c, hc⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp
    (inferInstance : Group.IsNilpotent N)
  obtain ⟨m, hm, h, hh, hdiff⟩ := exists_pow_congr_lowerCentral_add N₀ hbase k hg c
  have hbot : lcs N (k + 1 + c) = ⊥ :=
    bot_unique ((Subgroup.lowerCentralSeries_antitone ⊤ (by omega : c ≤ k + 1 + c)).trans hc.le)
  rw [hbot, Subgroup.mem_bot, mul_inv_eq_one] at hdiff
  exact ⟨m, hm, hdiff ▸ hh⟩

end LowerCentral

/-! ### Delayed subgroup closure and corollaries -/

private lemma abelianization_of_surjective (G : Type*) [Group G] :
    Function.Surjective (Abelianization.of (G := G)) :=
  QuotientGroup.mk_surjective

/-- Surjectivity of `abelianizationRatMap N₀.subtype` yields the base power-congruence
hypothesis. -/
lemma exists_pow_congr_commutator_of_surj {N : Type} [Group N] (N₀ : Subgroup N)
    (hsurj : Function.Surjective (abelianizationRatMap N₀.subtype)) (x : N) :
    ∃ m : ℕ, 0 < m ∧ ∃ x₀ : N₀, x ^ m * (x₀ : N)⁻¹ ∈ commutator N := by
  obtain ⟨t, ht⟩ := hsurj ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of x))
  obtain ⟨d, b, hd, rfl⟩ := rat_tensor_exists_pure t
  obtain ⟨y₀, hy₀⟩ := abelianization_of_surjective N₀ (Additive.toMul b)
  have hmap : ((1 : ℚ) / (d : ℚ)) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of y₀.1) =
      (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of x) := by
    have h1 : abelianizationRatMap N₀.subtype (((1 : ℚ) / (d : ℚ)) ⊗ₜ[ℤ] b) =
        ((1 : ℚ) / (d : ℚ)) ⊗ₜ[ℤ]
          Additive.ofMul (Abelianization.map N₀.subtype (Additive.toMul b)) :=
      rfl
    rw [h1, ← hy₀, Abelianization.map_of] at ht
    exact ht
  have hmul : ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of (x ^ d * y₀.1⁻¹))) = 0 := by
    have hd' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hsc := congrArg ((d : ℚ) • ·) hmap
    simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one_div_cancel hd', mul_one] at hsc
    have hdx : ((d : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of x)) =
        (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of (x ^ d)) := by
      have : (d : ℚ) = (d : ℤ) • (1 : ℚ) := by simp
      rw [this, TensorProduct.smul_tmul, natCast_zsmul, map_pow]
      rfl
    rw [hdx] at hsc
    have hsub : ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of (x ^ d))) -
        ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of y₀.1)) = 0 := sub_eq_zero.mpr hsc.symm
    rw [← TensorProduct.tmul_sub] at hsub
    simpa [map_mul, map_inv, sub_eq_add_neg] using hsub
  obtain ⟨k, hk, hkm⟩ := exists_pos_nsmul_eq_zero_of_one_tmul_eq_zero hmul
  refine ⟨d * k, Nat.mul_pos hd hk, y₀ ^ k, ?_⟩
  rw [← Abelianization.ker_of, MonoidHom.mem_ker]
  have h1 : (Abelianization.of (x ^ d * y₀.1⁻¹)) ^ k = 1 := by
    change Additive.toMul (k • Additive.ofMul (Abelianization.of (x ^ d * y₀.1⁻¹))) = 1
    rw [hkm]; rfl
  simp only [map_mul, map_pow, map_inv, mul_pow, inv_pow, ← pow_mul] at h1 ⊢
  try exact h1

/-- **Delayed subgroup closure.** If `N` is a nilpotent group and `N₀ ≤ N` is any subgroup whose
image spans `ℚ ⊗[ℤ] Additive (Abelianization N)`, then the induced `ℚ`-linear map on rationalized
abelianizations is bijective. -/
theorem nilpotent_subgroup_abelianizationRatMap_bijective
    {N : Type} [Group N] [Group.IsNilpotent N]
    (N₀ : Subgroup N)
    (hsurj : Function.Surjective (abelianizationRatMap N₀.subtype)) :
    Function.Bijective (abelianizationRatMap N₀.subtype) := by
  refine ⟨?_, hsurj⟩
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨d, b, hd, rfl⟩ := rat_tensor_exists_pure t
  obtain ⟨g, hg⟩ := abelianization_of_surjective N₀ (Additive.toMul b)
  have h1 : ((1 : ℚ) / (d : ℚ)) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of g.1) = 0 := by
    have hmap : abelianizationRatMap N₀.subtype (((1 : ℚ) / (d : ℚ)) ⊗ₜ[ℤ] b) =
        ((1 : ℚ) / (d : ℚ)) ⊗ₜ[ℤ]
          Additive.ofMul (Abelianization.map N₀.subtype (Additive.toMul b)) :=
      rfl
    rw [hmap, ← hg, Abelianization.map_of] at ht
    exact ht
  have hd' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have h2 : ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of g.1)) = 0 := by
    have := congrArg ((d : ℚ) • ·) h1
    simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one_div_cancel hd', smul_zero] at this
    exact this
  obtain ⟨r, hr, hrm⟩ := exists_pos_nsmul_eq_zero_of_one_tmul_eq_zero h2
  have hgr : (g.1) ^ r ∈ lcs N 1 := by
    rw [lcs, Subgroup.top_lowerCentralSeries_one, ← Abelianization.ker_of, MonoidHom.mem_ker,
      map_pow]
    change Additive.toMul (r • Additive.ofMul (Abelianization.of g.1)) = 1
    rw [hrm]; rfl
  have hbase := exists_pow_congr_commutator_of_surj N₀ hsurj
  obtain ⟨m, hm, hgm⟩ := exists_pow_mem_lowerCentral N₀ hbase 1 hgr
  obtain ⟨c, hc, hceq⟩ := hgm
  have hgrm : g ^ (r * m) ∈ commutator N₀ := by
    rw [pow_mul]
    have heq : (g ^ r) ^ m = c := Subtype.ext (by simpa [Subgroup.coe_pow] using hceq.symm)
    rw [heq]
    rw [lcs, Subgroup.top_lowerCentralSeries_one] at hc
    exact hc
  have hbm : (r * m) • b = 0 := by
    have hAb : (Additive.toMul b) ^ (r * m) = 1 := by
      rw [← hg, ← map_pow, ← MonoidHom.mem_ker, Abelianization.ker_of]
      exact hgrm
    change Additive.ofMul ((Additive.toMul b) ^ (r * m)) = 0
    rw [hAb]; rfl
  exact tmul_eq_zero_of_pos_nsmul_eq_zero _ (Nat.mul_pos hr hm) hbm

/-- Corollary: every nontrivial torsion-free nilpotent group has nontrivial rationalized
abelianization. -/
theorem nontrivial_abelianizationRat_of_nontrivial_torsionFree_nilpotent
    {N : Type} [Group N] [Group.IsNilpotent N] [IsMulTorsionFree N] [Nontrivial N] :
    Nontrivial (ℚ ⊗[ℤ] Additive (Abelianization N)) := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  have hsurj : Function.Surjective (abelianizationRatMap (⊥ : Subgroup N).subtype) :=
    fun _ => ⟨0, Subsingleton.elim _ _⟩
  have hbase := exists_pow_congr_commutator_of_surj (⊥ : Subgroup N) hsurj
  obtain ⟨x, hx⟩ := exists_ne (1 : N)
  obtain ⟨m, hm, hxm⟩ :=
    exists_pow_mem_lowerCentral (⊥ : Subgroup N) hbase 0 (g := x) (by simp [lcs])
  obtain ⟨y, _, hy⟩ := hxm
  have hy1 : (⊥ : Subgroup N).subtype y = 1 := y.2
  rw [hy1] at hy
  have hx1 : x = 1 := (pow_eq_one_iff_left hm.ne').mp hy.symm
  exact hx hx1

end AmenUP.DelayedClosure
