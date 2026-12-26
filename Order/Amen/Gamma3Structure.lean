module

public import Order.Amen.Gamma3Base
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Structural properties of `Γ₃`: finite Hirsch length, non-polycyclicity, and Noetherian subgroups

This module proves:
* `gamma3_virtuallySolvableFiniteHirsch`: `Γ₃` has an index-2 metabelian subgroup of Hirsch length 3.
* `gamma3_not_fg_second_derived` and `gamma3_not_noetherian`: `derivedSeries Gamma3 2` is not
  finitely generated, so `Γ₃` is not Noetherian (hence not virtually polycyclic).
* `gamma3_every_noetherian_subgroup_locallyIndicable`: every Noetherian (equivalently virtually
  polycyclic) subgroup of `Γ₃` is locally indicable.
-/

@[expose] public section

namespace AmenUP.Gamma3Proof

open scoped TensorProduct commutatorElement
open Matrix AmenUP.DelayedClosure

/-! ### `Γ₃` is virtually solvable of finite Hirsch length -/

/-- The index-2 orientation-preserving subgroup `H ≤ Γ̃₃` (`det = 1`, i.e., `E(k, u, v)`). -/
def evenSubgroup : Subgroup Gamma3Tilde :=
  (GeneralLinearGroup.det.comp Gamma3Tilde.subtype).ker

lemma evenMat_det (k : ℤ) (u v : ℚ) : (evenMat k u v).det = 1 := by
  simp [evenMat, Matrix.det_fin_three, zpow_neg, mul_inv_cancel₀ (zpow3_ne_zero k)]

lemma oddMat_det (k : ℤ) (u v : ℚ) : (oddMat k u v).det = -1 := by
  simp [oddMat, Matrix.det_fin_three, zpow_neg, mul_inv_cancel₀ (zpow3_ne_zero k)]

lemma mem_evenSubgroup_iff (g : Gamma3Tilde) :
    g ∈ evenSubgroup ↔ ∃ k : ℤ, ∃ u v : ℚ, g.1.1 = evenMat k u v := by
  simp only [evenSubgroup, MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype]
  constructor
  · intro hdet
    rcases isGamma3Form_of_mem g.2 with h | ⟨k, u, v, hM⟩
    · exact h
    · exfalso
      have hd : g.1.1.det = 1 := by simpa [GeneralLinearGroup.det] using congrArg Units.val hdet
      rw [hM, oddMat_det] at hd; linarith
  · rintro ⟨k, u, v, hM⟩
    apply Units.ext; change g.1.1.det = 1; rw [hM, evenMat_det]

lemma evenSubgroup_finiteIndex : evenSubgroup.FiniteIndex := by
  have hrange : ∀ g : Gamma3Tilde, (GeneralLinearGroup.det.comp Gamma3Tilde.subtype) g = 1 ∨
      (GeneralLinearGroup.det.comp Gamma3Tilde.subtype) g = -1 := by
    intro g
    rcases isGamma3Form_of_mem g.2 with ⟨k, u, v, hM⟩ | ⟨k, u, v, hM⟩
    · left; apply Units.ext; change g.1.1.det = 1; rw [hM, evenMat_det]
    · right; apply Units.ext; change g.1.1.det = -1; rw [hM, oddMat_det]
  have hfin : Finite (GeneralLinearGroup.det.comp Gamma3Tilde.subtype).range := by
    let f : Bool → ℚˣ := fun b => if b then 1 else -1
    have hsub : ((GeneralLinearGroup.det.comp Gamma3Tilde.subtype).range : Set ℚˣ) ⊆ Set.range f := by
      rintro x ⟨g, rfl⟩
      rcases hrange g with h | h
      · exact ⟨true, h.symm⟩
      · exact ⟨false, h.symm⟩
    exact ((Set.finite_range f).subset hsub).to_subtype
  have heq := QuotientGroup.quotientKerEquivRange (GeneralLinearGroup.det.comp Gamma3Tilde.subtype)
  have : Finite (Gamma3Tilde ⧸ evenSubgroup) := Finite.of_equiv _ heq.symm.toEquiv
  exact ⟨by rw [Subgroup.index_eq_card]; exact Nat.card_pos.ne'⟩

/-- Pure translations `E(0, u, v)` inside `evenSubgroup`. -/
def transSubgroup : Subgroup evenSubgroup where
  carrier := {g | ∃ u v : ℚ, g.1.1.1 = evenMat 0 u v}
  one_mem' := ⟨0, 0, evenMat_zero_zero.symm⟩
  mul_mem' := by
    rintro a b ⟨u₁, v₁, ha⟩ ⟨u₂, v₂, hb⟩
    refine ⟨u₁ + u₂, v₁ + v₂, ?_⟩
    change a.1.1.1 * b.1.1.1 = _; rw [ha, hb, evenMat_mul_evenMat]; simp
  inv_mem' := by
    rintro a ⟨u, v, ha⟩
    refine ⟨-u, -v, ?_⟩
    have hmul : a.1.1.1 * evenMat 0 (-u) (-v) = 1 := by
      rw [ha, evenMat_mul_evenMat]; simp [evenMat_zero_zero]
    have := congrArg (fun m => a⁻¹.1.1.1 * m) hmul
    simpa [← Matrix.mul_assoc] using this.symm

lemma commutator_evenSubgroup_le_trans : commutator evenSubgroup ≤ transSubgroup := by
  change ⁅(⊤ : Subgroup evenSubgroup), ⊤⁆ ≤ transSubgroup
  rw [Subgroup.commutator_def]
  refine (Subgroup.closure_le _).mpr ?_
  rintro x ⟨a, -, b, -, rfl⟩
  obtain ⟨k₁, u₁, v₁, ha⟩ := (mem_evenSubgroup_iff a.1).mp a.2
  obtain ⟨k₂, u₂, v₂, hb⟩ := (mem_evenSubgroup_iff b.1).mp b.2
  obtain ⟨k₃, u₃, v₃, hc⟩ := (mem_evenSubgroup_iff ⁅a, b⁆.1).mp ⁅a, b⁆.2
  have hinv : ∀ g : evenSubgroup, ∀ k u v, g.1.1.1 = evenMat k u v →
      g⁻¹.1.1.1 0 0 = (3 : ℚ) ^ (-k) := by
    intro g k u v hg
    obtain ⟨k', u', v', hg'⟩ := (mem_evenSubgroup_iff g⁻¹.1).mp g⁻¹.2
    have h1 : g.1.1.1 * g⁻¹.1.1.1 = 1 := by change (g.1.1 * g⁻¹.1.1).1 = 1; simp
    rw [hg, hg', evenMat_mul_evenMat] at h1
    have h0 : (3 : ℚ) ^ (k + k') = 1 := by
      simpa [evenMat] using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M 0 0) h1
    have hk : k + k' = 0 := (zpow3_eq_one_iff _).mp h0
    rw [hg']; simp [evenMat, show k' = -k by omega]
  have hmul00 : ∀ g₁ g₂ : evenSubgroup, (g₁ * g₂).1.1.1 0 0 = g₁.1.1.1 0 0 * g₂.1.1.1 0 0 := by
    intro g₁ g₂
    obtain ⟨j₁, x₁, y₁, h₁⟩ := (mem_evenSubgroup_iff g₁.1).mp g₁.2
    obtain ⟨j₂, x₂, y₂, h₂⟩ := (mem_evenSubgroup_iff g₂.1).mp g₂.2
    change (g₁.1.1.1 * g₂.1.1.1) 0 0 = _
    rw [h₁, h₂, evenMat_mul_evenMat]
    simp [evenMat, zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0)]
  have h00 : ⁅a, b⁆.1.1.1 0 0 = 1 := by
    rw [commutatorElement_def, hmul00, hmul00, hmul00, ha, hb, hinv a k₁ u₁ v₁ ha,
      hinv b k₂ u₂ v₂ hb]
    simp only [evenMat, Matrix.of_apply, Matrix.cons_val_zero, zpow_neg]
    have h1 := zpow3_ne_zero k₁
    have h2 := zpow3_ne_zero k₂
    field_simp
  have hk3 : k₃ = 0 := by
    rw [hc] at h00
    simp only [evenMat, Matrix.of_apply, Matrix.cons_val_zero] at h00
    exact (zpow3_eq_one_iff _).mp h00
  exact ⟨u₃, v₃, hk3 ▸ hc⟩

lemma transSubgroup_comm (a b : transSubgroup) : a * b = b * a := by
  obtain ⟨u₁, v₁, ha⟩ := a.2
  obtain ⟨u₂, v₂, hb⟩ := b.2
  apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Units.ext
  change a.1.1.1.1 * b.1.1.1.1 = b.1.1.1.1 * a.1.1.1.1
  rw [ha, hb, evenMat_mul_evenMat, evenMat_mul_evenMat]
  simp [add_comm]

lemma derivedSeries_evenSubgroup_two : derivedSeries evenSubgroup 2 = ⊥ := by
  rw [derivedSeries_succ, derivedSeries_one, Subgroup.commutator_eq_bot_iff_le_centralizer]
  intro a ha b hb
  have h := congrArg Subtype.val
    (transSubgroup_comm ⟨a, commutator_evenSubgroup_le_trans ha⟩
      ⟨b, commutator_evenSubgroup_le_trans hb⟩)
  exact h.symm

lemma evenSubgroup_solvable : Group.IsSolvable evenSubgroup :=
  ⟨⟨2, derivedSeries_evenSubgroup_two⟩⟩

/-- Any finitely generated commutative group has finite torsion-free rank. -/
lemma hasFiniteTorsionFreeRank_of_fg {A : Type*} [CommGroup A] [Group.FG A] :
    HasFiniteTorsionFreeRank A := by
  classical
  obtain ⟨Sset, hSset, hSfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG A)
  let S : Finset A := hSfin.toFinset
  have hS : Subgroup.closure (S : Set A) = ⊤ := by simpa [S] using hSset
  let T : Finset (ℚ ⊗[ℤ] Additive A) := S.image fun a => (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul a
  refine ⟨⟨T, Submodule.eq_top_iff'.mpr fun x => ?_⟩⟩
  induction x using TensorProduct.inductionOn with
  | tmul q a =>
    have ha : Additive.toMul a ∈ Subgroup.closure (S : Set A) := by rw [hS]; trivial
    have hmem : ((1 : ℚ) ⊗ₜ[ℤ] a) ∈ Submodule.span ℚ (T : Set (ℚ ⊗[ℤ] Additive A)) := by
      refine Subgroup.closure_induction
        (p := fun y _ => ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul y) ∈
          Submodule.span ℚ (T : Set (ℚ ⊗[ℤ] Additive A))) ?_ ?_ ?_ ?_ ha
      · intro y hy
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨y, hy, rfl⟩))
      · simp
      · intro y z _ _ hy hz
        rw [ofMul_mul, TensorProduct.tmul_add]
        exact Submodule.add_mem _ hy hz
      · intro y _ hy
        rw [ofMul_inv, TensorProduct.tmul_neg]
        exact Submodule.neg_mem _ hy
    have hq : q ⊗ₜ[ℤ] a = q • ((1 : ℚ) ⊗ₜ[ℤ] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hq]
    exact Submodule.smul_mem _ q hmem
  | add x y hx hy => exact Submodule.add_mem _ hx hy

/-- Any commutative group embedding into `(ℚ × ℚ, +)` has finite torsion-free rank. -/
lemma hasFiniteTorsionFreeRank_of_emb_rat2 {A : Type*} [CommGroup A]
    (e : Additive A →+ ℚ × ℚ) (he : Function.Injective e) :
    HasFiniteTorsionFreeRank A := by
  let f : (ℚ ⊗[ℤ] Additive A) →ₗ[ℚ] ℚ × ℚ :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun q => q • e.toIntLinearMap
        map_add' := fun q₁ q₂ => by ext a <;> simp [add_smul]
        map_smul' := fun r q => by ext a <;> simp [mul_smul] }
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨d, m, hd, rfl⟩ := rat_tensor_exists_pure x
    have hf : ((1 : ℚ) / (d : ℚ)) • e m = 0 := by simpa [f] using hx
    have hem : e m = 0 := by
      have hd' : ((1 : ℚ) / (d : ℚ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hd.ne')
      exact (smul_eq_zero.mp hf).resolve_left hd'
    have hm : m = 0 := he (hem.trans (map_zero e).symm)
    simp [hm]
  exact Module.Finite.of_injective f hfinj

/-- `Γ̃₃` is virtually solvable of finite Hirsch length. -/
theorem gamma3Tilde_virtuallySolvableFiniteHirsch :
    IsVirtuallySolvableFiniteHirsch Gamma3Tilde := by
  refine ⟨evenSubgroup, evenSubgroup_finiteIndex, evenSubgroup_solvable, ?_⟩
  intro n
  match n with
  | 0 =>
    have : Group.FG Gamma3Tilde :=
      Group.fg_of_surjective (f := gamma3EquivTilde.toMonoidHom) gamma3EquivTilde.surjective
    have : evenSubgroup.FiniteIndex := evenSubgroup_finiteIndex
    have : Group.FG evenSubgroup := Subgroup.fg_of_index_ne_zero evenSubgroup
    have : Group.FG (⊤ : Subgroup evenSubgroup) :=
      Group.fg_of_surjective (f := (Subgroup.topEquiv (G := evenSubgroup)).symm.toMonoidHom)
        (Subgroup.topEquiv (G := evenSubgroup)).symm.surjective
    have : Group.FG (derivedSeries evenSubgroup 0) := by
      rw [derivedSeries_zero]; exact inferInstance
    have : Group.FG (Abelianization (derivedSeries evenSubgroup 0)) :=
      Group.fg_of_surjective (f := Abelianization.of) QuotientGroup.mk_surjective
    exact hasFiniteTorsionFreeRank_of_fg
  | 1 =>
    let e0 : derivedSeries evenSubgroup 1 →* Multiplicative (ℚ × ℚ) :=
      { toFun := fun g => Multiplicative.ofAdd (g.1.1.1.1 0 2, g.1.1.1.1 1 2)
        map_one' := by simp
        map_mul' := by
          intro a b
          have ha' : a.1 ∈ commutator evenSubgroup := by rw [← derivedSeries_one]; exact a.2
          have hb' : b.1 ∈ commutator evenSubgroup := by rw [← derivedSeries_one]; exact b.2
          obtain ⟨u₁, v₁, hua⟩ := commutator_evenSubgroup_le_trans ha'
          obtain ⟨u₂, v₂, hub⟩ := commutator_evenSubgroup_le_trans hb'
          rw [← ofAdd_add]; congr 1
          change ((a.1.1.1.1 * b.1.1.1.1) 0 2, (a.1.1.1.1 * b.1.1.1.1) 1 2) = _
          rw [hua, hub, evenMat_mul_evenMat]; simp [evenMat] }
    let eAb : Abelianization (derivedSeries evenSubgroup 1) →* Multiplicative (ℚ × ℚ) :=
      Abelianization.lift e0
    have heAb_inj : Function.Injective eAb := by
      intro x y hxy
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
      have hab : e0 a = e0 b := hxy
      have ha' : a.1 ∈ commutator evenSubgroup := by rw [← derivedSeries_one]; exact a.2
      have hb' : b.1 ∈ commutator evenSubgroup := by rw [← derivedSeries_one]; exact b.2
      obtain ⟨u₁, v₁, hua⟩ := commutator_evenSubgroup_le_trans ha'
      obtain ⟨u₂, v₂, hub⟩ := commutator_evenSubgroup_le_trans hb'
      have hpair : (u₁, v₁) = (u₂, v₂) := by
        have h1 : (a.1.1.1.1 0 2, a.1.1.1.1 1 2) = (b.1.1.1.1 0 2, b.1.1.1.1 1 2) :=
          congrArg Multiplicative.toAdd hab
        rw [hua, hub] at h1
        simpa [evenMat] using h1
      have heq : a = b := by
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Units.ext
        rw [hua, hub, (Prod.mk.inj hpair).1, (Prod.mk.inj hpair).2]
      rw [heq]
    exact hasFiniteTorsionFreeRank_of_emb_rat2
      (AddMonoidHom.mk' (fun x => Multiplicative.toAdd (eAb (Additive.toMul x)))
        (fun x y => by rw [toMul_add, map_mul, toAdd_mul]))
      (fun x y h => Additive.toMul.injective (heAb_inj (Multiplicative.toAdd.injective h)))
  | n + 2 =>
    have hbot : derivedSeries evenSubgroup (n + 2) = ⊥ :=
      bot_unique ((derivedSeries_antitone (G := evenSubgroup) (Nat.le_add_left 2 n)).trans
        derivedSeries_evenSubgroup_two.le)
    have : Subsingleton (derivedSeries evenSubgroup (n + 2)) := by
      rw [hbot]; infer_instance
    have : Subsingleton (Abelianization (derivedSeries evenSubgroup (n + 2))) :=
      ⟨fun x y => by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
        rw [Subsingleton.elim a b]⟩
    have : Subsingleton (ℚ ⊗[ℤ] Additive (Abelianization (derivedSeries evenSubgroup (n + 2)))) :=
      ⟨fun x y => by
        obtain ⟨d₁, m₁, _, rfl⟩ := rat_tensor_exists_pure x
        obtain ⟨d₂, m₂, _, rfl⟩ := rat_tensor_exists_pure y
        rw [Subsingleton.elim m₁ 0, Subsingleton.elim m₂ 0,
          TensorProduct.tmul_zero, TensorProduct.tmul_zero]⟩
    exact ⟨⟨∅, eq_top_iff.mpr fun x _ => by rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _⟩⟩

lemma map_derivedSeries_of_surj {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (f : G₁ →* G₂) (hf : Function.Surjective f) (n : ℕ) :
    (derivedSeries G₁ n).map f = derivedSeries G₂ n := by
  induction n with
  | zero => simp [derivedSeries_zero, Subgroup.map_top_of_surjective f hf]
  | succ n ih => rw [derivedSeries_succ, derivedSeries_succ, Subgroup.map_commutator, ih]

/-- Transfer `IsVirtuallySolvableFiniteHirsch` across a group isomorphism. -/
lemma isVirtuallySolvableFiniteHirsch_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (h : IsVirtuallySolvableFiniteHirsch G₂) :
    IsVirtuallySolvableFiniteHirsch G₁ := by
  obtain ⟨H, hfin, hsolv, hrank⟩ := h
  let H₁ : Subgroup G₁ := H.comap e.toMonoidHom
  let eH : H₁ ≃* H :=
    { toFun := fun x => ⟨e x.1, x.2⟩
      invFun := fun y => ⟨e.symm y.1, by simp [H₁]⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp
      map_mul' := fun x y => by ext; simp }
  have : Group.IsSolvable H₁ :=
    Group.isSolvable_of_ker_le_range (⊥ : Subgroup H₁).subtype eH.toMonoidHom
      (by intro x hx; rw [MonoidHom.mem_ker] at hx; simp [eH.injective (hx.trans (map_one eH).symm)])
  refine ⟨H₁, inferInstance, inferInstance, ?_⟩
  intro n
  let eD : derivedSeries H₁ n ≃* derivedSeries H n :=
    (eH.subgroupMap (derivedSeries H₁ n)).trans
      (MulEquiv.subgroupCongr (map_derivedSeries_of_surj eH.toMonoidHom eH.surjective n))
  let f : (ℚ ⊗[ℤ] Additive (Abelianization (derivedSeries H n))) →ₗ[ℚ]
      (ℚ ⊗[ℤ] Additive (Abelianization (derivedSeries H₁ n))) :=
    abelianizationRatMap eD.symm.toMonoidHom
  have hfsurj : Function.Surjective f := by
    intro y
    obtain ⟨d, b, hd, rfl⟩ := rat_tensor_exists_pure y
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (Additive.toMul b)
    refine ⟨((1 : ℚ) / (d : ℚ)) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of (eD a)), ?_⟩
    change ((1 : ℚ) / (d : ℚ)) ⊗ₜ[ℤ]
      Additive.ofMul (Abelianization.map eD.symm.toMonoidHom (Abelianization.of (eD a))) = _
    rw [Abelianization.map_of]
    change ((1 : ℚ) / (d : ℚ)) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of (eD.symm (eD a))) = _
    rw [eD.symm_apply_apply]
    exact congrArg _ (Additive.toMul.injective ha)
  have : Module.Finite ℚ (ℚ ⊗[ℤ] Additive (Abelianization (derivedSeries H n))) := hrank n
  exact Module.Finite.of_surjective f hfsurj

/-- `Γ₃` is virtually solvable of finite Hirsch length (virtually metabelian of Hirsch length 3). -/
theorem gamma3_virtuallySolvableFiniteHirsch : IsVirtuallySolvableFiniteHirsch Gamma3 :=
  isVirtuallySolvableFiniteHirsch_of_mulEquiv gamma3EquivTilde
    gamma3Tilde_virtuallySolvableFiniteHirsch

/-! ### `Γ₃` is not virtually polycyclic (`derivedSeries Gamma3 2` is not finitely generated) -/

/-- Any finitely generated subgroup of pure translations in `Γ̃₃` has bounded denominators on `(0, 2)`. -/
lemma bounded_den_of_fg_trans {K : Subgroup Gamma3Tilde} [Group.FG K]
    (hK : ∀ g : K, ∃ u v : ℚ, g.1.1.1 = evenMat 0 u v) :
    ∃ D : ℕ, 0 < D ∧ ∀ g : K, ∃ z : ℤ, (D : ℚ) * g.1.1.1 0 2 = z := by
  classical
  obtain ⟨Sset, hSset, hSfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG K)
  let S : Finset K := hSfin.toFinset
  have hS : Subgroup.closure (S : Set K) = ⊤ := by simpa [S] using hSset
  let D : ℕ := ∏ g ∈ S, (g.1.1.1 0 2).den
  have hDpos : 0 < D := Finset.prod_pos fun g _ => (g.1.1.1 0 2).pos
  refine ⟨D, hDpos, fun g => ?_⟩
  have hg : g ∈ Subgroup.closure (S : Set K) := by rw [hS]; trivial
  refine Subgroup.closure_induction
    (p := fun x _ => ∃ z : ℤ, (D : ℚ) * x.1.1.1 0 2 = z) ?_ ?_ ?_ ?_ hg
  · intro x hx
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun y : K => (y.1.1.1 0 2).den) hx
    refine ⟨m * (x.1.1.1 0 2).num, ?_⟩
    rw [show D = (x.1.1.1 0 2).den * m from hm]; push_cast
    have hq := (x.1.1.1 0 2).mul_den_eq_num
    calc ((x.1.1.1 0 2).den : ℚ) * (m : ℚ) * x.1.1.1 0 2
        = (m : ℚ) * (x.1.1.1 0 2 * (x.1.1.1 0 2).den) := by ring
      _ = (m : ℚ) * (x.1.1.1 0 2).num := by rw [hq]
  · exact ⟨0, by simp⟩
  · rintro x y _ _ ⟨zx, hzx⟩ ⟨zy, hzy⟩
    obtain ⟨ux, vx, hx⟩ := hK x
    obtain ⟨uy, vy, hy⟩ := hK y
    refine ⟨zx + zy, ?_⟩
    have hmul : (x * y).1.1.1 0 2 = x.1.1.1 0 2 + y.1.1.1 0 2 := by
      change (x.1.1.1 * y.1.1.1) 0 2 = _; rw [hx, hy, evenMat_mul_evenMat]; simp [evenMat]
    rw [hmul, mul_add, hzx, hzy]; push_cast; rfl
  · rintro x _ ⟨zx, hzx⟩
    obtain ⟨ux, vx, hx⟩ := hK x
    obtain ⟨ux', vx', hx'⟩ := hK x⁻¹
    refine ⟨-zx, ?_⟩
    have h1 : x.1.1.1 * x⁻¹.1.1.1 = 1 := by change (x.1.1 * x⁻¹.1.1).1 = 1; simp
    rw [hx, hx', evenMat_mul_evenMat] at h1
    have h0 : ux + ux' = 0 := by
      simpa [evenMat] using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M 0 2) h1
    have hinv : x⁻¹.1.1.1 0 2 = -(x.1.1.1 0 2) := by rw [hx, hx']; simp [evenMat]; linarith
    rw [hinv, mul_neg, hzx]; push_cast; rfl

/-- The second derived subgroup of `Γ₃` is not finitely generated. -/
theorem gamma3_not_fg_second_derived : ¬ Group.FG (derivedSeries Gamma3 2) := by
  intro hfg
  let eD : derivedSeries Gamma3 2 ≃* derivedSeries Gamma3Tilde 2 :=
    (gamma3EquivTilde.subgroupMap (derivedSeries Gamma3 2)).trans
      (MulEquiv.subgroupCongr
        (map_derivedSeries_of_surj gamma3EquivTilde.toMonoidHom gamma3EquivTilde.surjective 2))
  have : Group.FG (derivedSeries Gamma3Tilde 2) :=
    Group.fg_of_surjective (f := eD.toMonoidHom) eD.surjective
  have hcomm_even : commutator Gamma3Tilde ≤ evenSubgroup := by
    change ⁅(⊤ : Subgroup Gamma3Tilde), ⊤⁆ ≤ evenSubgroup
    rw [Subgroup.commutator_def]
    refine (Subgroup.closure_le _).mpr ?_
    rintro x ⟨a, -, b, -, rfl⟩
    change (GeneralLinearGroup.det.comp Gamma3Tilde.subtype) ⁅a, b⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _
  have hD2_trans : ∀ g : derivedSeries Gamma3Tilde 2, ∃ u v : ℚ, g.1.1.1 = evenMat 0 u v := by
    intro g
    have hg1 : g.1 ∈ ⁅commutator Gamma3Tilde, commutator Gamma3Tilde⁆ := by
      have h2 : g.1 ∈ ⁅derivedSeries Gamma3Tilde 1, derivedSeries Gamma3Tilde 1⁆ := g.2
      rwa [derivedSeries_one] at h2
    have hle : ⁅commutator Gamma3Tilde, commutator Gamma3Tilde⁆ ≤
        (commutator evenSubgroup).map evenSubgroup.subtype := by
      change _ ≤ Subgroup.map evenSubgroup.subtype ⁅(⊤ : Subgroup evenSubgroup), ⊤⁆
      rw [Subgroup.map_commutator, Subgroup.map_top, Subgroup.range_subtype]
      exact Subgroup.commutator_mono hcomm_even hcomm_even
    obtain ⟨y, hy, hyEq⟩ := hle hg1
    obtain ⟨u, v, huv⟩ := commutator_evenSubgroup_le_trans hy
    exact ⟨u, v, by rw [← hyEq]; exact huv⟩
  obtain ⟨D, hDpos, hD⟩ := bounded_den_of_fg_trans hD2_trans
  let gr : Gamma3Tilde := ⟨rTilde, Subgroup.subset_closure (by simp)⟩
  let gs : Gamma3Tilde := ⟨sTilde, Subgroup.subset_closure (by simp)⟩
  let c : Gamma3Tilde := ⁅gr, gs⁆
  let w : Gamma3Tilde := gr * c * gr⁻¹ * c
  have hc_mem : c ∈ commutator Gamma3Tilde :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hw_mem : w ∈ commutator Gamma3Tilde :=
    Subgroup.mul_mem _ (Subgroup.Normal.conj_mem inferInstance c hc_mem gr) hc_mem
  let z : Gamma3Tilde := ⁅c, w⁆
  have hz_mem : z ∈ derivedSeries Gamma3Tilde 2 := by
    rw [derivedSeries_succ, derivedSeries_one]
    exact Subgroup.commutator_mem_commutator hc_mem hw_mem
  have hr_eq : rTildeMat = oddMat 0 1 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [rTildeMat, oddMat]
  have hrinv_eq : rTildeInvMat = oddMat 0 (-1) (-1) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [rTildeInvMat, oddMat]
  have hs_eq : sTildeMat = oddMat (-1) 2 6 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [sTildeMat, oddMat]
  have hsinv_eq : sTildeInvMat = oddMat (-1) (-2) (-6) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [sTildeInvMat, oddMat]
  have hc_mat : c.1.1 = evenMat 2 (-14) 2 := by
    rw [show c = gr * gs * gr⁻¹ * gs⁻¹ from commutatorElement_def gr gs]
    change ((rTildeMat * sTildeMat) * rTildeInvMat) * sTildeInvMat = _
    rw [hr_eq, hs_eq, hrinv_eq, hsinv_eq, oddMat_mul_oddMat, evenMat_mul_oddMat, oddMat_mul_oddMat]
    norm_num [evenMat]
  have hcinv_mat : c⁻¹.1.1 = evenMat (-2) (14 / 9) (-18) := by
    have hmul : c.1.1 * evenMat (-2) (14 / 9) (-18) = 1 := by
      rw [hc_mat, evenMat_mul_evenMat]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [evenMat]
    have := congrArg (fun m => c⁻¹.1.1 * m) hmul
    simpa [← Matrix.mul_assoc] using this.symm
  have hw_mat : w.1.1 = evenMat 0 (4 / 3) (-4) := by
    change ((rTildeMat * c.1.1) * rTildeInvMat) * c.1.1 = _
    rw [hr_eq, hrinv_eq, hc_mat, oddMat_mul_evenMat, oddMat_mul_oddMat, evenMat_mul_evenMat]
    norm_num [evenMat]
  have hwinv_mat : w⁻¹.1.1 = evenMat 0 (-4 / 3) 4 := by
    have hmul : w.1.1 * evenMat 0 (-4 / 3) 4 = 1 := by
      rw [hw_mat, evenMat_mul_evenMat]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [evenMat]
    have := congrArg (fun m => w⁻¹.1.1 * m) hmul
    simpa [← Matrix.mul_assoc] using this.symm
  have hz_mat : z.1.1 = evenMat 0 (32 / 3) (32 / 9) := by
    rw [show z = c * w * c⁻¹ * w⁻¹ from commutatorElement_def c w]
    change ((c.1.1 * w.1.1) * c⁻¹.1.1) * w⁻¹.1.1 = _
    rw [hc_mat, hw_mat, hcinv_mat, hwinv_mat, evenMat_mul_evenMat, evenMat_mul_evenMat,
      evenMat_mul_evenMat]
    norm_num [evenMat]
  have hconj : ∀ k : ℕ, ∃ v : ℚ,
      (c⁻¹ ^ k * z * c ^ k).1.1 = evenMat 0 ((32 : ℚ) / (3 : ℚ) ^ (2 * k + 1)) v := by
    intro k
    induction k with
    | zero => refine ⟨32 / 9, ?_⟩; simpa using hz_mat
    | succ k ih =>
      obtain ⟨v, hv⟩ := ih
      have hstep : c⁻¹ ^ (k + 1) * z * c ^ (k + 1) = c⁻¹ * (c⁻¹ ^ k * z * c ^ k) * c := by
        rw [pow_succ', pow_succ]; group
      rw [hstep]
      refine ⟨9 * v, ?_⟩
      change c⁻¹.1.1 * (c⁻¹ ^ k * z * c ^ k).1.1 * c.1.1 = _
      rw [hcinv_mat, hv, hc_mat, evenMat_mul_evenMat, evenMat_mul_evenMat]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [evenMat, pow_succ, mul_add] <;> ring
  obtain ⟨v', hv'⟩ := hconj (D + 2)
  have hmem' : c⁻¹ ^ (D + 2) * z * c ^ (D + 2) ∈ derivedSeries Gamma3Tilde 2 :=
    Subgroup.Normal.conj_mem inferInstance z hz_mem (c⁻¹ ^ (D + 2))
  obtain ⟨m', hm'⟩ := hD ⟨c⁻¹ ^ (D + 2) * z * c ^ (D + 2), hmem'⟩
  rw [hv'] at hm'
  simp only [evenMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at hm'
  have hpow_ne' : (3 : ℚ) ^ (2 * (D + 2) + 1) ≠ 0 := by positivity
  have hEq' : (D : ℤ) * 32 = m' * (3 : ℤ) ^ (2 * (D + 2) + 1) := by
    have hq : ((D : ℤ) * 32 : ℚ) = (m' * (3 : ℤ) ^ (2 * (D + 2) + 1) : ℚ) := by
      have hmul := congrArg (· * (3 : ℚ) ^ (2 * (D + 2) + 1)) hm'
      push_cast
      have h1 : (D : ℚ) * (32 / (3 : ℚ) ^ (2 * (D + 2) + 1)) * (3 : ℚ) ^ (2 * (D + 2) + 1) =
          (D : ℚ) * 32 := by field_simp
      rw [h1] at hmul
      exact hmul
    exact_mod_cast hq
  have hm_pos' : 0 < m' := by
    by_contra hle'; push Not at hle'
    have h1 : m' * (3 : ℤ) ^ (2 * (D + 2) + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle' (by positivity)
    have h2 : (0 : ℤ) < (D : ℤ) * 32 := by positivity
    omega
  have hle' : (3 : ℕ) ^ (2 * (D + 2) + 1) ≤ D * 32 := by
    have h1 : (3 : ℤ) ^ (2 * (D + 2) + 1) ≤ (D : ℤ) * 32 := by
      calc (3 : ℤ) ^ (2 * (D + 2) + 1) ≤ m' * (3 : ℤ) ^ (2 * (D + 2) + 1) :=
            le_mul_of_one_le_left (by positivity) hm_pos'
        _ = (D : ℤ) * 32 := hEq'.symm
    exact_mod_cast h1
  have hbig : D * 32 < 3 ^ (2 * (D + 2) + 1) := by
    have hpow_all : ∀ n : ℕ, n + 1 ≤ 3 ^ n := by
      intro n
      induction n with
      | zero => decide
      | succ n ihn =>
        calc n + 1 + 1 ≤ 3 * (n + 1) := by omega
          _ ≤ 3 * 3 ^ n := Nat.mul_le_mul_left 3 ihn
          _ = 3 ^ (n + 1) := by rw [pow_succ']
    have hpow := hpow_all D
    calc D * 32 < (D + 1) * 243 := by omega
      _ ≤ 3 ^ D * 3 ^ 5 := Nat.mul_le_mul hpow (by decide)
      _ = 3 ^ (D + 5) := by rw [← pow_add]
      _ ≤ 3 ^ (2 * (D + 2) + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Consequently `Γ₃` is not Noetherian (hence not virtually polycyclic). -/
theorem gamma3_not_noetherian : ¬ ∀ K : Subgroup Gamma3, Group.FG K :=
  fun h => gamma3_not_fg_second_derived (h (derivedSeries Gamma3 2))

/-! ### Every Noetherian subgroup of `Γ₃` is locally indicable -/

/-- Every nontrivial additive subgroup of `ℤ` has a positive generator `d` dividing all elements. -/
lemma int_addSubgroup_exists_pos_gen (A : AddSubgroup ℤ) (hA : ∃ z ∈ A, z ≠ 0) :
    ∃ d : ℤ, 0 < d ∧ d ∈ A ∧ ∀ z ∈ A, d ∣ z := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ (n : ℤ) ∈ A := by
    obtain ⟨z, hz, hz0⟩ := hA
    refine ⟨z.natAbs, Int.natAbs_pos.mpr hz0, ?_⟩
    rcases Int.natAbs_eq z with h | h
    · rwa [← h]
    · have : (z.natAbs : ℤ) = -z := by omega
      rw [this]; exact A.neg_mem hz
  let dNat : ℕ := Nat.find hex
  have hdPos : 0 < dNat := (Nat.find_spec hex).1
  have hdMem : (dNat : ℤ) ∈ A := (Nat.find_spec hex).2
  refine ⟨(dNat : ℤ), by exact_mod_cast hdPos, hdMem, fun z hz => ?_⟩
  have hrem_mem : z % (dNat : ℤ) ∈ A := by
    have hq : z % (dNat : ℤ) = z - (dNat : ℤ) * (z / (dNat : ℤ)) := by
      have := Int.emod_add_mul_ediv z (dNat : ℤ); linarith
    rw [hq]; refine A.sub_mem hz ?_
    simpa [zsmul_eq_mul, mul_comm] using A.zsmul_mem hdMem (z / (dNat : ℤ))
  have hrem_nn : 0 ≤ z % (dNat : ℤ) := Int.emod_nonneg z (by exact_mod_cast hdPos.ne')
  have hrem_lt : z % (dNat : ℤ) < (dNat : ℤ) := Int.emod_lt_of_pos z (by exact_mod_cast hdPos)
  have hrem_zero : z % (dNat : ℤ) = 0 := by
    by_contra hne
    have hpos : 0 < (z % (dNat : ℤ)).toNat := by omega
    have hlt : (z % (dNat : ℤ)).toNat < dNat := by omega
    have hmem' : (((z % (dNat : ℤ)).toNat : ℕ) : ℤ) ∈ A := by
      rwa [Int.toNat_of_nonneg hrem_nn]
    exact Nat.find_min hex hlt ⟨hpos, hmem'⟩
  exact Int.dvd_of_emod_eq_zero hrem_zero

/-- Any nontrivial finitely generated subgroup of `Multiplicative ℚ` surjects onto
`Multiplicative ℤ`. -/
lemma fg_rat_surj_int {L : Type*} [Group L] [Group.FG L]
    (φ : L →* Multiplicative ℚ) (hnt : ∃ x : L, φ x ≠ 1) :
    ∃ f : L →* Multiplicative ℤ, Function.Surjective f := by
  classical
  obtain ⟨Sset, hSset, hSfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG L)
  let S : Finset L := hSfin.toFinset
  have hS : Subgroup.closure (S : Set L) = ⊤ := by simpa [S] using hSset
  let D : ℕ := ∏ x ∈ S, (Multiplicative.toAdd (φ x)).den
  have hDpos : 0 < D := Finset.prod_pos fun x _ => (Multiplicative.toAdd (φ x)).pos
  have hint : ∀ x : L, ∃ z : ℤ, (D : ℚ) * Multiplicative.toAdd (φ x) = z := by
    intro x
    have hx : x ∈ Subgroup.closure (S : Set L) := by rw [hS]; trivial
    refine Subgroup.closure_induction
      (p := fun y _ => ∃ z : ℤ, (D : ℚ) * Multiplicative.toAdd (φ y) = z) ?_ ?_ ?_ ?_ hx
    · intro y hy
      obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun x => (Multiplicative.toAdd (φ x)).den) hy
      refine ⟨m * (Multiplicative.toAdd (φ y)).num, ?_⟩
      rw [show D = (Multiplicative.toAdd (φ y)).den * m from hm]; push_cast
      have hq := (Multiplicative.toAdd (φ y)).mul_den_eq_num
      calc ((Multiplicative.toAdd (φ y)).den : ℚ) * (m : ℚ) * Multiplicative.toAdd (φ y)
          = (m : ℚ) * (Multiplicative.toAdd (φ y) * (Multiplicative.toAdd (φ y)).den) := by ring
        _ = (m : ℚ) * (Multiplicative.toAdd (φ y)).num := by rw [hq]
    · exact ⟨0, by simp⟩
    · rintro y w _ _ ⟨zy, hzy⟩ ⟨zw, hzw⟩
      refine ⟨zy + zw, ?_⟩
      simp only [map_mul, toAdd_mul, mul_add, hzy, hzw]; push_cast; rfl
    · rintro y _ ⟨zy, hzy⟩
      refine ⟨-zy, ?_⟩
      simp only [map_inv, toAdd_inv, mul_neg, hzy]; push_cast; rfl
  choose ψ hψ using hint
  have hψ1 : ψ 1 = 0 := by
    have h : (ψ 1 : ℚ) = 0 := by rw [← hψ 1]; simp
    exact_mod_cast h
  have hψmul : ∀ x y : L, ψ (x * y) = ψ x + ψ y := fun x y => by
    have h : (ψ (x * y) : ℚ) = (ψ x : ℚ) + (ψ y : ℚ) := by
      rw [← hψ (x * y), ← hψ x, ← hψ y, map_mul, toAdd_mul, mul_add]
    exact_mod_cast h
  obtain ⟨x₀, hx₀⟩ := hnt
  have hψx₀ : ψ x₀ ≠ 0 := by
    intro h0
    have h1 := hψ x₀; rw [h0, Int.cast_zero] at h1
    have h2 : Multiplicative.toAdd (φ x₀) = 0 :=
      (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hDpos.ne')
    exact hx₀ (Multiplicative.toAdd.injective h2)
  let A : AddSubgroup ℤ :=
    { carrier := Set.range ψ
      zero_mem' := ⟨1, hψ1⟩
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, hψmul a b⟩
      neg_mem' := by
        rintro _ ⟨a, rfl⟩
        refine ⟨a⁻¹, ?_⟩
        have h := hψmul a a⁻¹; rw [mul_inv_cancel, hψ1] at h; omega }
  obtain ⟨d, hdpos, hdA, hd_dvd⟩ := int_addSubgroup_exists_pos_gen A ⟨ψ x₀, ⟨x₀, rfl⟩, hψx₀⟩
  have hdiv : ∀ x : L, d ∣ ψ x := fun x => hd_dvd (ψ x) ⟨x, rfl⟩
  let f : L →* Multiplicative ℤ :=
    { toFun := fun x => Multiplicative.ofAdd (ψ x / d)
      map_one' := by simp [hψ1]
      map_mul' := fun x y => by rw [← ofAdd_add, hψmul, Int.add_ediv_of_dvd_left (hdiv x)] }
  refine ⟨f, fun z => ?_⟩
  have hmem : d * Multiplicative.toAdd z ∈ A := by
    simpa [zsmul_eq_mul, mul_comm] using A.zsmul_mem hdA (Multiplicative.toAdd z)
  obtain ⟨x, hx⟩ := hmem
  refine ⟨x, ?_⟩
  apply Multiplicative.toAdd.injective
  change ψ x / d = Multiplicative.toAdd z
  rw [hx, Int.mul_ediv_cancel_left _ hdpos.ne']

/-- Any nontrivial finitely generated subgroup of pure translations in `Γ̃₃` surjects onto `ℤ`. -/
private lemma surj_int_of_pure_trans {K : Subgroup Gamma3Tilde} {L : Subgroup K} [Group.FG L]
    [Nontrivial L] (hLeven : ∀ x : L, ∃ u v : ℚ, x.1.1.1.1 = evenMat 0 u v) :
    ∃ f : L →* Multiplicative ℤ, Function.Surjective f := by
  let φ₀ : L →* Multiplicative ℚ :=
    { toFun := fun x => Multiplicative.ofAdd (x.1.1.1.1 0 2)
      map_one' := by simp
      map_mul' := fun x y => by
        obtain ⟨u₁, v₁, hx⟩ := hLeven x
        obtain ⟨u₂, v₂, hy⟩ := hLeven y
        rw [← ofAdd_add]; congr 1
        change (x.1.1.1.1 * y.1.1.1.1) 0 2 = _
        rw [hx, hy, evenMat_mul_evenMat]; simp [evenMat] }
  let φ₁ : L →* Multiplicative ℚ :=
    { toFun := fun x => Multiplicative.ofAdd (x.1.1.1.1 1 2)
      map_one' := by simp
      map_mul' := fun x y => by
        obtain ⟨u₁, v₁, hx⟩ := hLeven x
        obtain ⟨u₂, v₂, hy⟩ := hLeven y
        rw [← ofAdd_add]; congr 1
        change (x.1.1.1.1 * y.1.1.1.1) 1 2 = _
        rw [hx, hy, evenMat_mul_evenMat]; simp [evenMat] }
  obtain ⟨x, hx⟩ := exists_ne (1 : L)
  obtain ⟨u, v, hxu⟩ := hLeven x
  by_cases hu : u ≠ 0
  · exact fg_rat_surj_int φ₀ ⟨x, fun h => hu (by
      simpa [φ₀, hxu, evenMat] using congrArg Multiplicative.toAdd h)⟩
  · push Not at hu
    have hv : v ≠ 0 := by
      intro hv0
      apply hx; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Units.ext
      rw [hxu, hu, hv0]; exact evenMat_zero_zero
    exact fg_rat_surj_int φ₁ ⟨x, fun h => hv (by
      simpa [φ₁, hxu, evenMat] using congrArg Multiplicative.toAdd h)⟩

/-- Every Noetherian subgroup of `Γ̃₃` is locally indicable. -/
theorem gamma3Tilde_every_noetherian_subgroup_locallyIndicable :
    ∀ K : Subgroup Gamma3Tilde, (∀ L : Subgroup K, Group.FG L) → IsLocallyIndicable K := by
  intro K hNoeth
  let K₀ : Subgroup K :=
    { carrier := {g | ∃ u v : ℚ, g.1.1.1 = evenMat 0 u v}
      one_mem' := ⟨0, 0, evenMat_zero_zero.symm⟩
      mul_mem' := by
        rintro a b ⟨u₁, v₁, ha⟩ ⟨u₂, v₂, hb⟩
        refine ⟨u₁ + u₂, v₁ + v₂, ?_⟩
        change a.1.1.1 * b.1.1.1 = _; rw [ha, hb, evenMat_mul_evenMat]; simp
      inv_mem' := by
        rintro a ⟨u, v, ha⟩
        refine ⟨-u, -v, ?_⟩
        have hmul : a.1.1.1 * evenMat 0 (-u) (-v) = 1 := by
          rw [ha, evenMat_mul_evenMat]; simp [evenMat_zero_zero]
        have := congrArg (fun m => a⁻¹.1.1.1 * m) hmul
        simpa [← Matrix.mul_assoc] using this.symm }
  have hno_hyp : K₀ ≠ ⊥ → ∀ g : K, ∀ k : ℤ, ∀ u v : ℚ, g.1.1.1 = evenMat k u v → k = 0 := by
    intro hne g k u v hg
    by_contra hk
    obtain ⟨a, ha, ha1⟩ := K₀.bot_or_exists_ne_one.resolve_left hne
    obtain ⟨ua, va, hauv⟩ := ha
    have huv_ne : ua ≠ 0 ∨ va ≠ 0 := by
      by_contra h0; push Not at h0; apply ha1
      apply Subtype.ext; apply Subtype.ext; apply Units.ext
      rw [hauv, h0.1, h0.2]; exact evenMat_zero_zero
    classical
    have : Group.FG K₀ := hNoeth K₀
    obtain ⟨Sset, hSset, hSfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG K₀)
    let S : Finset K₀ := hSfin.toFinset
    have hS : Subgroup.closure (S : Set K₀) = ⊤ := by simpa [S] using hSset
    let D0 : ℕ := ∏ x ∈ S, (x.1.1.1.1 0 2).den * (x.1.1.1.1 1 2).den
    have hD0pos : 0 < D0 := Finset.prod_pos fun x _ =>
      Nat.mul_pos (x.1.1.1.1 0 2).pos (x.1.1.1.1 1 2).pos
    have hD0 : ∀ x : K₀, (∃ z : ℤ, (D0 : ℚ) * x.1.1.1.1 0 2 = z) ∧
        (∃ z : ℤ, (D0 : ℚ) * x.1.1.1.1 1 2 = z) := by
      intro x
      have hx : x ∈ Subgroup.closure (S : Set K₀) := by rw [hS]; trivial
      refine Subgroup.closure_induction
        (p := fun y _ => (∃ z : ℤ, (D0 : ℚ) * y.1.1.1.1 0 2 = z) ∧
          (∃ z : ℤ, (D0 : ℚ) * y.1.1.1.1 1 2 = z)) ?_ ?_ ?_ ?_ hx
      · intro y hy
        have hprod := Finset.dvd_prod_of_mem
          (fun x : K₀ => (x.1.1.1.1 0 2).den * (x.1.1.1.1 1 2).den) hy
        constructor
        · obtain ⟨m, hm⟩ := dvd_trans (dvd_mul_right _ _) hprod
          refine ⟨m * (y.1.1.1.1 0 2).num, ?_⟩
          rw [show D0 = (y.1.1.1.1 0 2).den * m from hm]; push_cast
          have hq := (y.1.1.1.1 0 2).mul_den_eq_num
          calc ((y.1.1.1.1 0 2).den : ℚ) * (m : ℚ) * y.1.1.1.1 0 2
              = (m : ℚ) * (y.1.1.1.1 0 2 * (y.1.1.1.1 0 2).den) := by ring
            _ = (m : ℚ) * (y.1.1.1.1 0 2).num := by rw [hq]
        · obtain ⟨m, hm⟩ := dvd_trans (dvd_mul_left _ _) hprod
          refine ⟨m * (y.1.1.1.1 1 2).num, ?_⟩
          rw [show D0 = (y.1.1.1.1 1 2).den * m from hm]; push_cast
          have hq := (y.1.1.1.1 1 2).mul_den_eq_num
          calc ((y.1.1.1.1 1 2).den : ℚ) * (m : ℚ) * y.1.1.1.1 1 2
              = (m : ℚ) * (y.1.1.1.1 1 2 * (y.1.1.1.1 1 2).den) := by ring
            _ = (m : ℚ) * (y.1.1.1.1 1 2).num := by rw [hq]
      · exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
      · rintro y w _ _ ⟨⟨zy0, hzy0⟩, ⟨zy1, hzy1⟩⟩ ⟨⟨zw0, hzw0⟩, ⟨zw1, hzw1⟩⟩
        obtain ⟨uy, vy, hy⟩ := y.2
        obtain ⟨uw, vw, hw⟩ := w.2
        have hmul0 : (y * w).1.1.1.1 0 2 = y.1.1.1.1 0 2 + w.1.1.1.1 0 2 := by
          change (y.1.1.1.1 * w.1.1.1.1) 0 2 = _; rw [hy, hw, evenMat_mul_evenMat]; simp [evenMat]
        have hmul1 : (y * w).1.1.1.1 1 2 = y.1.1.1.1 1 2 + w.1.1.1.1 1 2 := by
          change (y.1.1.1.1 * w.1.1.1.1) 1 2 = _; rw [hy, hw, evenMat_mul_evenMat]; simp [evenMat]
        exact ⟨⟨zy0 + zw0, by rw [hmul0, mul_add, hzy0, hzw0]; push_cast; rfl⟩,
          ⟨zy1 + zw1, by rw [hmul1, mul_add, hzy1, hzw1]; push_cast; rfl⟩⟩
      · rintro y _ ⟨⟨zy0, hzy0⟩, ⟨zy1, hzy1⟩⟩
        obtain ⟨uy, vy, hy⟩ := y.2
        obtain ⟨uy', vy', hy'⟩ := y⁻¹.2
        have h1 : y.1.1.1.1 * y⁻¹.1.1.1.1 = 1 := by change (y.1.1.1 * y⁻¹.1.1.1).1 = 1; simp
        rw [hy, hy', evenMat_mul_evenMat] at h1
        have h0 : uy + uy' = 0 := by
          simpa [evenMat] using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M 0 2) h1
        have h1' : vy + vy' = 0 := by
          simpa [evenMat] using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M 1 2) h1
        have hinv0 : y⁻¹.1.1.1.1 0 2 = -(y.1.1.1.1 0 2) := by rw [hy, hy']; simp [evenMat]; linarith
        have hinv1 : y⁻¹.1.1.1.1 1 2 = -(y.1.1.1.1 1 2) := by rw [hy, hy']; simp [evenMat]; linarith
        exact ⟨⟨-zy0, by rw [hinv0, mul_neg, hzy0]; push_cast; rfl⟩,
          ⟨-zy1, by rw [hinv1, mul_neg, hzy1]; push_cast; rfl⟩⟩
    have hconj : ∀ m : ℤ, (g ^ m * a * g⁻¹ ^ m).1.1.1 =
        evenMat 0 ((3 : ℚ) ^ (k * m) * ua) ((3 : ℚ) ^ (-(k * m)) * va) := by
      have h1 : ∀ h : K, ∀ j uh vh, h.1.1.1 = evenMat j uh vh →
          (h * a * h⁻¹).1.1.1 = evenMat 0 ((3 : ℚ) ^ j * ua) ((3 : ℚ) ^ (-j) * va) := by
        intro h j uh vh hh
        have hhinv : h⁻¹.1.1.1 = evenMat (-j) (-((3 : ℚ) ^ (-j) * uh)) (-((3 : ℚ) ^ j * vh)) := by
          have hm : h.1.1.1 * evenMat (-j) (-((3 : ℚ) ^ (-j) * uh)) (-((3 : ℚ) ^ j * vh)) = 1 := by
            rw [hh, evenMat_mul_inv]
          have := congrArg (fun M => h⁻¹.1.1.1 * M) hm
          simpa [← Matrix.mul_assoc] using this.symm
        change h.1.1.1 * a.1.1.1 * h⁻¹.1.1.1 = _
        rw [hh, hauv, hhinv, evenMat_conj_zero]
      have hpow : ∀ m : ℤ, ∃ u' v' : ℚ, (g ^ m).1.1.1 = evenMat (k * m) u' v' := by
        intro m
        have hnat : ∀ n : ℕ, ∃ u' v' : ℚ, (g ^ n).1.1.1 = evenMat (k * n) u' v' := by
          intro n
          induction n with
          | zero => exact ⟨0, 0, by simpa using evenMat_zero_zero.symm⟩
          | succ n ihn =>
            obtain ⟨u', v', hn⟩ := ihn
            refine ⟨u' + (3 : ℚ) ^ (k * n) * u, v' + (3 : ℚ) ^ (-(k * n)) * v, ?_⟩
            rw [pow_succ]; change (g ^ n).1.1.1 * g.1.1.1 = _
            rw [hn, hg, evenMat_mul_evenMat]; push_cast; ring_nf
        cases m with
        | ofNat n => exact hnat n
        | negSucc n =>
          obtain ⟨u', v', hn⟩ := hnat (n + 1)
          refine ⟨-((3 : ℚ) ^ (-(k * (n + 1 : ℕ))) * u'), -((3 : ℚ) ^ (k * (n + 1 : ℕ)) * v'), ?_⟩
          have hinv : (g ^ Int.negSucc n).1.1.1 = ((g ^ (n + 1))⁻¹).1.1.1 := by simp [zpow_negSucc]
          rw [hinv]
          have hm : (g ^ (n + 1)).1.1.1 *
              evenMat (-(k * (n + 1 : ℕ))) (-((3 : ℚ) ^ (-(k * (n + 1 : ℕ))) * u'))
                (-((3 : ℚ) ^ (k * (n + 1 : ℕ)) * v')) = 1 := by
            rw [hn, evenMat_mul_inv]
          have hinv_mul : ((g ^ (n + 1))⁻¹).1.1.1 * (g ^ (n + 1)).1.1.1 = 1 := by
            change (((g ^ (n + 1))⁻¹) * (g ^ (n + 1))).1.1.1 = 1
            rw [inv_mul_cancel]; rfl
          have hneg : -(k * (n + 1 : ℕ)) = k * Int.negSucc n := by simp [Int.negSucc_eq]; ring
          rw [← hneg]
          calc ((g ^ (n + 1))⁻¹).1.1.1
              = ((g ^ (n + 1))⁻¹).1.1.1 * 1 := (Matrix.mul_one _).symm
            _ = ((g ^ (n + 1))⁻¹).1.1.1 * ((g ^ (n + 1)).1.1.1 *
                  evenMat (-(k * (n + 1 : ℕ))) (-((3 : ℚ) ^ (-(k * (n + 1 : ℕ))) * u'))
                    (-((3 : ℚ) ^ (k * (n + 1 : ℕ)) * v'))) := by rw [hm]
            _ = (((g ^ (n + 1))⁻¹).1.1.1 * (g ^ (n + 1)).1.1.1) *
                  evenMat (-(k * (n + 1 : ℕ))) (-((3 : ℚ) ^ (-(k * (n + 1 : ℕ))) * u'))
                    (-((3 : ℚ) ^ (k * (n + 1 : ℕ)) * v')) := (Matrix.mul_assoc _ _ _).symm
            _ = _ := by rw [hinv_mul, Matrix.one_mul]
      intro m
      obtain ⟨u', v', hm⟩ := hpow m
      rw [inv_zpow]; exact h1 (g ^ m) (k * m) u' v' hm
    have hcontra : ∀ (q : ℚ), q ≠ 0 →
        (∀ N : ℕ, ∃ z : ℤ, (D0 : ℚ) * ((3 : ℚ) ^ (-(N : ℤ)) * q) = z) → False := by
      intro q hq hall
      obtain ⟨N, hN⟩ := exists_nat_gt ((D0 : ℚ) * |q|)
      obtain ⟨z, hz⟩ := hall N
      have h3Npos : (0 : ℚ) < (3 : ℚ) ^ (-(N : ℤ)) := zpow_pos (by norm_num) _
      have hlt_pow : ∀ n : ℕ, n < 3 ^ n := by
        intro n
        induction n with
        | zero => decide
        | succ m ihm =>
          have h3 : 3 * (m + 1) ≤ 3 * 3 ^ m := Nat.mul_le_mul_left 3 ihm
          calc m + 1 < 3 * (m + 1) := by omega
            _ ≤ 3 * 3 ^ m := h3
            _ = 3 ^ (m + 1) := by rw [pow_succ']
      have habs : |(z : ℚ)| < 1 := by
        rw [← hz, abs_mul, abs_mul, abs_of_pos (Nat.cast_pos.mpr hD0pos),
          abs_of_pos h3Npos, zpow_neg, zpow_natCast]
        have hlt : (D0 : ℚ) * |q| < (3 : ℚ) ^ N := by
          calc (D0 : ℚ) * |q| < (N : ℚ) := hN
            _ ≤ (3 : ℚ) ^ N := by exact_mod_cast (hlt_pow N).le
        have h3pos : (0 : ℚ) < (3 : ℚ) ^ N := by positivity
        calc (D0 : ℚ) * (((3 : ℚ) ^ N)⁻¹ * |q|) = ((D0 : ℚ) * |q|) / (3 : ℚ) ^ N := by ring
          _ < 1 := (div_lt_one h3pos).mpr hlt
      have hz0 : z = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast habs)
      rw [hz0, Int.cast_zero] at hz
      have hne0 : (D0 : ℚ) * ((3 : ℚ) ^ (-(N : ℤ)) * q) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr hD0pos.ne') (mul_ne_zero h3Npos.ne' hq)
      exact hne0 hz
    rcases huv_ne with hua | hva
    · refine hcontra ua hua fun N => ?_
      let m : ℤ := if 0 < k then -(N : ℤ) else (N : ℤ)
      have hkm : k * m ≤ -(N : ℤ) := by
        dsimp only [m]; split_ifs with hpos
        · nlinarith
        · have hneg : k ≤ -1 := by omega
          nlinarith
      let x : K₀ := ⟨g ^ m * a * g⁻¹ ^ m, _, _, hconj m⟩
      obtain ⟨z, hz⟩ := (hD0 x).1
      let e : ℕ := (-(N : ℤ) - k * m).toNat
      refine ⟨(3 : ℤ) ^ e * z, ?_⟩
      have he : (e : ℤ) = -(N : ℤ) - k * m := Int.toNat_of_nonneg (by omega)
      have hx02 : x.1.1.1.1 0 2 = (3 : ℚ) ^ (k * m) * ua := by
        change (g ^ m * a * g⁻¹ ^ m).1.1.1 0 2 = _; rw [hconj m]; simp [evenMat]
      rw [hx02] at hz; push_cast; rw [← hz]
      have h3 := zpow3_ne_zero (k * m)
      calc (D0 : ℚ) * ((3 : ℚ) ^ (-(N : ℤ)) * ua)
          = (3 : ℚ) ^ (e : ℤ) * ((D0 : ℚ) * ((3 : ℚ) ^ (k * m) * ua)) := by
            rw [he, zpow_sub₀ (by norm_num : (3 : ℚ) ≠ 0)]; field_simp
        _ = (3 : ℚ) ^ e * ((D0 : ℚ) * ((3 : ℚ) ^ (k * m) * ua)) := by rw [zpow_natCast]
    · refine hcontra va hva fun N => ?_
      let m : ℤ := if 0 < k then (N : ℤ) else -(N : ℤ)
      have hkm : -(k * m) ≤ -(N : ℤ) := by
        dsimp only [m]; split_ifs with hpos
        · nlinarith
        · have hneg : k ≤ -1 := by omega
          nlinarith
      let x : K₀ := ⟨g ^ m * a * g⁻¹ ^ m, _, _, hconj m⟩
      obtain ⟨z, hz⟩ := (hD0 x).2
      let e : ℕ := (-(N : ℤ) - (-(k * m))).toNat
      refine ⟨(3 : ℤ) ^ e * z, ?_⟩
      have he : (e : ℤ) = -(N : ℤ) - (-(k * m)) := Int.toNat_of_nonneg (by omega)
      have hx12 : x.1.1.1.1 1 2 = (3 : ℚ) ^ (-(k * m)) * va := by
        change (g ^ m * a * g⁻¹ ^ m).1.1.1 1 2 = _; rw [hconj m]; simp [evenMat]
      rw [hx12] at hz; push_cast; rw [← hz]
      have h3 := zpow3_ne_zero (-(k * m))
      calc (D0 : ℚ) * ((3 : ℚ) ^ (-(N : ℤ)) * va)
          = (3 : ℚ) ^ (e : ℤ) * ((D0 : ℚ) * ((3 : ℚ) ^ (-(k * m)) * va)) := by
            rw [he, zpow_sub₀ (by norm_num : (3 : ℚ) ≠ 0)]; field_simp
        _ = (3 : ℚ) ^ e * ((D0 : ℚ) * ((3 : ℚ) ^ (-(k * m)) * va)) := by rw [zpow_natCast]
  intro L _ _
  by_cases hK0 : K₀ = ⊥
  · have heven : ∀ g : K, ∃ k : ℤ, ∃ u v : ℚ, g.1.1.1 = evenMat k u v := by
      intro g
      rcases isGamma3Form_of_mem g.1.2 with ⟨k, u, v, hM⟩ | ⟨k, u, v, hM⟩
      · exact ⟨k, u, v, hM⟩
      · exfalso
        have hg2 : g ^ 2 ∈ K₀ := by
          refine ⟨u + (3 : ℚ) ^ k * v, v + (3 : ℚ) ^ (-k) * u, ?_⟩
          rw [pow_two]; change g.1.1.1 * g.1.1.1 = _; rw [hM, oddMat_mul_oddMat, sub_self]
        rw [hK0] at hg2
        have : IsMulTorsionFree Gamma3Tilde := gamma3Tilde_torsionFree
        have hg1 : g.1 = 1 :=
          (pow_eq_one_iff_left (by decide : (2 : ℕ) ≠ 0)).mp (by
            have : (g ^ 2).1 = 1 := congrArg Subtype.val hg2
            simpa using this)
        have h00 : g.1.1.1 0 0 = 1 := by rw [hg1]; simp
        rw [hM] at h00; simp [oddMat] at h00
    choose k hk using heven
    let φ : L →* Multiplicative ℚ :=
      { toFun := fun x => Multiplicative.ofAdd (k x.1 : ℚ)
        map_one' := by
          obtain ⟨u, v, h⟩ := hk 1
          have h00 : (3 : ℚ) ^ k 1 = 1 := by
            simpa [evenMat] using (congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M 0 0) h).symm
          have hk1 : k 1 = 0 := (zpow3_eq_one_iff _).mp h00
          simp [hk1]
        map_mul' := fun x y => by
          obtain ⟨u₁, v₁, h₁⟩ := hk x.1
          obtain ⟨u₂, v₂, h₂⟩ := hk y.1
          obtain ⟨u₃, v₃, h₃⟩ := hk (x * y).1
          have h00 : (3 : ℚ) ^ k (x * y).1 = (3 : ℚ) ^ (k x.1 + k y.1) := by
            have hmul : (x * y).1.1.1.1 = x.1.1.1.1 * y.1.1.1.1 := rfl
            rw [h₃, h₁, h₂, evenMat_mul_evenMat] at hmul
            simpa [evenMat] using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M 0 0) hmul
          have hkeq : k (x * y).1 = k x.1 + k y.1 := by
            have hdiv : (3 : ℚ) ^ (k (x * y).1 - (k x.1 + k y.1)) = 1 := by
              rw [zpow_sub₀ (by norm_num : (3 : ℚ) ≠ 0), h00,
                div_self (zpow3_ne_zero (k x.1 + k y.1))]
            exact sub_eq_zero.mp ((zpow3_eq_one_iff _).mp hdiv)
          rw [← ofAdd_add, hkeq]; push_cast; rfl }
    obtain ⟨x, hx⟩ := exists_ne (1 : L)
    refine fg_rat_surj_int φ ⟨x, fun h1 => hx ?_⟩
    have hkx : k x.1 = 0 := by
      have : (k x.1 : ℚ) = 0 := by simpa [φ] using congrArg Multiplicative.toAdd h1
      exact_mod_cast this
    obtain ⟨u, v, hxM⟩ := hk x.1
    rw [hkx] at hxM
    have hxK0 : x.1 ∈ K₀ := ⟨u, v, hxM⟩
    rw [hK0] at hxK0
    exact Subtype.ext hxK0
  · by_cases hodd : ∃ g₀ : K, ∃ k₀ : ℤ, ∃ u₀ v₀ : ℚ, g₀.1.1.1 = oddMat k₀ u₀ v₀
    · obtain ⟨g₀, k₀, u₀, v₀, hg₀⟩ := hodd
      have hall : ∀ g : K, (∃ u v : ℚ, g.1.1.1 = evenMat 0 u v) ∨
          (∃ u v : ℚ, g.1.1.1 = oddMat k₀ u v) := by
        intro g
        rcases isGamma3Form_of_mem g.1.2 with ⟨k, u, v, hM⟩ | ⟨k, u, v, hM⟩
        · left; exact ⟨u, v, hno_hyp hK0 g k u v hM ▸ hM⟩
        · right
          have hmul : (g * g₀).1.1.1 = evenMat (k - k₀)
              (u + (3 : ℚ) ^ k * v₀) (v + (3 : ℚ) ^ (-k) * u₀) := by
            change g.1.1.1 * g₀.1.1.1 = _; rw [hM, hg₀, oddMat_mul_oddMat]
          have hkk : k - k₀ = 0 := hno_hyp hK0 (g * g₀) (k - k₀) _ _ hmul
          exact ⟨u, v, (sub_eq_zero.mp hkk) ▸ hM⟩
      let φ : L →* Multiplicative ℚ :=
        { toFun := fun x => Multiplicative.ofAdd
            (x.1.1.1.1 0 2 + (3 : ℚ) ^ k₀ * x.1.1.1.1 1 2)
          map_one' := by simp
          map_mul' := fun x y => by
            rw [← ofAdd_add]; congr 1
            change (x.1.1.1.1 * y.1.1.1.1) 0 2 + (3 : ℚ) ^ k₀ * (x.1.1.1.1 * y.1.1.1.1) 1 2 = _
            have h3 := zpow3_ne_zero k₀
            rcases hall x.1 with ⟨u₁, v₁, hx⟩ | ⟨u₁, v₁, hx⟩ <;>
            rcases hall y.1 with ⟨u₂, v₂, hy⟩ | ⟨u₂, v₂, hy⟩
            · rw [hx, hy, evenMat_mul_evenMat]; simp [evenMat]; ring
            · rw [hx, hy, evenMat_mul_oddMat]; simp [evenMat, oddMat]; ring
            · rw [hx, hy, oddMat_mul_evenMat]
              simp only [oddMat, evenMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zpow_neg]
              field_simp; ring
            · rw [hx, hy, oddMat_mul_oddMat]
              simp only [oddMat, evenMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zpow_neg]
              field_simp; ring }
      by_cases hLodd : ∃ x : L, ∃ u v : ℚ, x.1.1.1.1 = oddMat k₀ u v
      · obtain ⟨x, u, v, hx⟩ := hLodd
        refine fg_rat_surj_int φ ⟨x, fun h1 => ?_⟩
        have h0 : u + (3 : ℚ) ^ k₀ * v = 0 := by
          have := congrArg Multiplicative.toAdd h1
          simpa [φ, hx, oddMat] using this
        have hx2 : (x ^ 2).1.1 = 1 := by
          apply Subtype.ext; apply Units.ext
          rw [pow_two]; change x.1.1.1.1 * x.1.1.1.1 = 1
          rw [hx, oddMat_mul_oddMat, sub_self, h0]
          have h0' : v + (3 : ℚ) ^ (-k₀) * u = 0 := by
            have h3 := zpow3_ne_zero k₀; rw [zpow_neg]; field_simp; linarith
          rw [h0']; exact evenMat_zero_zero
        have : IsMulTorsionFree Gamma3Tilde := gamma3Tilde_torsionFree
        have hx1 : x.1.1 = 1 :=
          (pow_eq_one_iff_left (by decide : (2 : ℕ) ≠ 0)).mp (by simpa using hx2)
        have h00 : x.1.1.1.1 0 0 = 1 := by rw [hx1]; simp
        rw [hx] at h00; simp [oddMat] at h00
      · exact surj_int_of_pure_trans fun x => (hall x.1).resolve_right (fun h => hLodd ⟨x, h⟩)
    · exact surj_int_of_pure_trans fun x => by
        rcases isGamma3Form_of_mem x.1.1.2 with ⟨k, u, v, hM⟩ | ⟨k, u, v, hM⟩
        · exact ⟨u, v, hno_hyp hK0 x.1 k u v hM ▸ hM⟩
        · exact False.elim (hodd ⟨x.1, k, u, v, hM⟩)

/-- Transfer `IsLocallyIndicable` across a group isomorphism. -/
lemma isLocallyIndicable_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (h : IsLocallyIndicable G₂) : IsLocallyIndicable G₁ := by
  intro K _ _
  let K₂ : Subgroup G₂ := K.map e.toMonoidHom
  let eK : K ≃* K₂ := e.subgroupMap K
  have : Group.FG K₂ := Group.fg_of_surjective (f := eK.toMonoidHom) eK.surjective
  have : Nontrivial K₂ := eK.injective.nontrivial
  obtain ⟨f, hf⟩ := h K₂
  exact ⟨f.comp eK.toMonoidHom, hf.comp eK.surjective⟩

/-- Transfer the property "every Noetherian subgroup is locally indicable" across a group
isomorphism. -/
lemma every_noetherian_subgroup_locallyIndicable_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂)
    (h : ∀ K : Subgroup G₂, (∀ L : Subgroup K, Group.FG L) → IsLocallyIndicable K) :
    ∀ K : Subgroup G₁, (∀ L : Subgroup K, Group.FG L) → IsLocallyIndicable K := by
  intro K hNoeth
  let K₂ : Subgroup G₂ := K.map e.toMonoidHom
  let eK : K ≃* K₂ := e.subgroupMap K
  refine isLocallyIndicable_of_mulEquiv eK (h K₂ ?_)
  intro L
  let L₁ : Subgroup K := L.comap eK.toMonoidHom
  let eL : L₁ ≃* L :=
    { toFun := fun x => ⟨eK x.1, x.2⟩
      invFun := fun y => ⟨eK.symm y.1, by change eK (eK.symm y.1) ∈ L; rw [eK.apply_symm_apply]; exact y.2⟩
      left_inv := fun x => Subtype.ext (eK.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (eK.apply_symm_apply y.1)
      map_mul' := fun x y => Subtype.ext (map_mul eK x.1 y.1) }
  have : Group.FG L₁ := hNoeth L₁
  exact Group.fg_of_surjective (f := eL.toMonoidHom) eL.surjective

/-- Every Noetherian subgroup of `Γ₃` is locally indicable. -/
theorem gamma3_every_noetherian_subgroup_locallyIndicable :
    ∀ K : Subgroup Gamma3, (∀ L : Subgroup K, Group.FG L) → IsLocallyIndicable K :=
  every_noetherian_subgroup_locallyIndicable_of_mulEquiv gamma3EquivTilde
    gamma3Tilde_every_noetherian_subgroup_locallyIndicable

end AmenUP.Gamma3Proof
