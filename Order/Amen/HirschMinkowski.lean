module

public import Order.Amen.Statement
public import Order.Amen.DelayedClosure
public import Mathlib.GroupTheory.Schreier
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Finite Hirsch series, periodic radical, Schur's theorem, and Minkowski's bound

This module provides the foundational algebraic ingredients for the finite-index nilpotent
commutator theorem:
1. `HasFiniteHirschSeries`: inductive characterization of solvable groups of finite Hirsch length,
   giving closure under subgroups and quotients.
2. `periodicRadical`: the supremum of all normal periodic subgroups, together with local finiteness
   of periodic solvable groups.
3. `schur_commutator_finite`: Schur's theorem via central transfer (`[K : Z(K)] < ∞ ⇒ [K, K]`
   finite).
4. `minkowski_finite_gl_rat_bound` and `finite_range_of_periodic_solvable_gl_rat`: Minkowski's
   `3^(r²)` bound on finite subgroups of `GL_r(ℚ)` via a `ℤ`-lattice stabilizer and `3`-adic
   valuation on `GL_m(ℤ) → GL_m(ZMod 3)`.
-/

@[expose] public section

namespace AmenUP.NilpotentCommutator

open scoped TensorProduct commutatorElement
open Subgroup AmenUP.DelayedClosure

/-! ### Small commutator helpers -/

lemma comm_eq_one_iff {G : Type*} [Group G] {a b : G} :
    ⁅a, b⁆ = 1 ↔ a * b = b * a := by
  rw [commutatorElement_def]
  constructor
  · intro h
    have h1 := congrArg (· * b * a) h
    simpa [mul_assoc] using h1
  · intro h
    rw [h]; group

lemma mem_commutator_closure {G : Type*} [Group G] {x : G} :
    x ∈ commutator G ↔ x ∈ Subgroup.closure {y : G | ∃ a b : G, ⁅a, b⁆ = y} := by
  change x ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ↔ _
  rw [Subgroup.commutator_def]
  have hset : {y : G | ∃ a ∈ (⊤ : Subgroup G), ∃ b ∈ (⊤ : Subgroup G), ⁅a, b⁆ = y} =
      {y : G | ∃ a b : G, ⁅a, b⁆ = y} := by
    ext y; simp
  rw [hset]

lemma map_commutator_le {G H : Type*} [Group G] [Group H] (f : G →* H) :
    (commutator G).map f ≤ commutator H := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' : x ∈ commutator G := hx
  rw [mem_commutator_closure] at hx'
  refine Subgroup.closure_induction (p := fun y _ => f y ∈ commutator H) ?_
    (by rw [map_one]; exact Subgroup.one_mem _)
    (fun a b _ _ ha hb => by rw [map_mul]; exact Subgroup.mul_mem _ ha hb)
    (fun a _ ha => by rw [map_inv]; exact Subgroup.inv_mem _ ha) hx'
  rintro _ ⟨a, b, rfl⟩
  rw [map_commutatorElement]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-! ### Part 1: Finite Hirsch series, subgroups, and quotients -/

/-- A commutative group homomorphism induces a `ℚ`-linear map on `ℚ ⊗[ℤ] Additive _`. -/
noncomputable def ratTensorMap {A B : Type*} [CommGroup A] [CommGroup B] (f : A →* B) :
    (ℚ ⊗[ℤ] Additive A) →ₗ[ℚ] (ℚ ⊗[ℤ] Additive B) :=
  (f.toAdditive.toIntLinearMap).baseChange ℚ

lemma ratTensorMap_surjective {A B : Type*} [CommGroup A] [CommGroup B]
    {f : A →* B} (hf : Function.Surjective f) :
    Function.Surjective (ratTensorMap f) := by
  intro y
  obtain ⟨d, b, hd, rfl⟩ := rat_tensor_exists_pure y
  obtain ⟨a, ha⟩ := hf (Additive.toMul b)
  refine ⟨((1 : ℚ) / (d : ℚ)) ⊗ₜ[ℤ] Additive.ofMul a, ?_⟩
  change ((1 : ℚ) / (d : ℚ)) ⊗ₜ[ℤ] Additive.ofMul (f a) = _
  rw [ha]; rfl

lemma ratTensorMap_injective {A B : Type*} [CommGroup A] [CommGroup B]
    {f : A →* B} (hf : Function.Injective f) :
    Function.Injective (ratTensorMap f) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨d, a, hd, rfl⟩ := rat_tensor_exists_pure x
  have h1 : ((1 : ℚ) / (d : ℚ)) ⊗ₜ[ℤ] Additive.ofMul (f (Additive.toMul a)) = 0 := hx
  have hd' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have h2 : ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (f (Additive.toMul a))) = 0 := by
    have := congrArg ((d : ℚ) • ·) h1
    simpa [TensorProduct.smul_tmul', smul_eq_mul, mul_inv_cancel₀ hd'] using this
  obtain ⟨k, hk, hka⟩ := exists_pos_nsmul_eq_zero_of_one_tmul_eq_zero h2
  have hk_mul : f ((Additive.toMul a) ^ k) = 1 := by
    rw [map_pow]
    change Additive.toMul (k • Additive.ofMul (f (Additive.toMul a))) = 1
    rw [hka]; rfl
  have ha_pow : (Additive.toMul a) ^ k = 1 := hf (hk_mul.trans (map_one f).symm)
  have ha_nsmul : k • a = 0 := by
    change Additive.ofMul ((Additive.toMul a) ^ k) = 0
    rw [ha_pow]; rfl
  exact tmul_eq_zero_of_pos_nsmul_eq_zero _ hk ha_nsmul

lemma hasFiniteTorsionFreeRank_of_surjective {A B : Type*} [CommGroup A] [CommGroup B]
    {f : A →* B} (hf : Function.Surjective f) (hA : HasFiniteTorsionFreeRank A) :
    HasFiniteTorsionFreeRank B := by
  haveI : Module.Finite ℚ (ℚ ⊗[ℤ] Additive A) := hA
  exact Module.Finite.of_surjective (ratTensorMap f) (ratTensorMap_surjective hf)

lemma hasFiniteTorsionFreeRank_of_injective {A B : Type*} [CommGroup A] [CommGroup B]
    {f : A →* B} (hf : Function.Injective f) (hB : HasFiniteTorsionFreeRank B) :
    HasFiniteTorsionFreeRank A := by
  haveI : Module.Finite ℚ (ℚ ⊗[ℤ] Additive B) := hB
  exact Module.Finite.of_injective (ratTensorMap f) (ratTensorMap_injective hf)

lemma hasFiniteTorsionFreeRank_of_extension {A B : Type*} [CommGroup A] [CommGroup B]
    (f : A →* B) (hker : HasFiniteTorsionFreeRank f.ker)
    (hrange : HasFiniteTorsionFreeRank f.range) :
    HasFiniteTorsionFreeRank A := by
  haveI : Module.Finite ℚ (ℚ ⊗[ℤ] Additive f.ker) := hker
  haveI : Module.Finite ℚ (ℚ ⊗[ℤ] Additive f.range) := hrange
  let g : (ℚ ⊗[ℤ] Additive A) →ₗ[ℚ] (ℚ ⊗[ℤ] Additive f.range) := ratTensorMap f.rangeRestrict
  let i : (ℚ ⊗[ℤ] Additive f.ker) →ₗ[ℚ] (ℚ ⊗[ℤ] Additive A) := ratTensorMap f.ker.subtype
  have hker_le : LinearMap.ker g ≤ LinearMap.range i := by
    intro x hx
    obtain ⟨d, a, hd, rfl⟩ := rat_tensor_exists_pure x
    have h1 : ((1 : ℚ) / (d : ℚ)) ⊗ₜ[ℤ] Additive.ofMul (f.rangeRestrict (Additive.toMul a)) = 0 :=
      hx
    have hd' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have h2 : ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (f.rangeRestrict (Additive.toMul a))) = 0 := by
      have := congrArg ((d : ℚ) • ·) h1
      simpa [TensorProduct.smul_tmul', smul_eq_mul, mul_inv_cancel₀ hd'] using this
    obtain ⟨k, hk, hka⟩ := exists_pos_nsmul_eq_zero_of_one_tmul_eq_zero h2
    have hfk : (Additive.toMul a) ^ k ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_pow]
      have h3 : (f.rangeRestrict (Additive.toMul a)) ^ k = 1 := by
        change Additive.toMul (k • Additive.ofMul (f.rangeRestrict (Additive.toMul a))) = 1
        rw [hka]; rfl
      exact congrArg Subtype.val h3
    refine ⟨((1 : ℚ) / ((d * k : ℕ) : ℚ)) ⊗ₜ[ℤ] Additive.ofMul ⟨(Additive.toMul a) ^ k, hfk⟩, ?_⟩
    change ((1 : ℚ) / ((d * k : ℕ) : ℚ)) ⊗ₜ[ℤ] Additive.ofMul ((Additive.toMul a) ^ k) =
      ((1 : ℚ) / (d : ℚ)) ⊗ₜ[ℤ] a
    have hpow : Additive.ofMul ((Additive.toMul a) ^ k) = (k : ℤ) • a := by
      rw [natCast_zsmul]; rfl
    rw [hpow, ← TensorProduct.smul_tmul, zsmul_eq_mul]
    congr 1
    have hk' : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    push_cast
    field_simp
  haveI : Module.Finite ℚ (LinearMap.range i) := Module.Finite.range i
  haveI : Module.Finite ℚ (LinearMap.ker g) :=
    Module.Finite.of_injective (Submodule.inclusion hker_le) (Submodule.inclusion_injective hker_le)
  haveI : Module.Finite ℚ (LinearMap.range g) :=
    Module.Finite.of_injective (LinearMap.range g).subtype Subtype.val_injective
  haveI : Module.Finite ℚ ((ℚ ⊗[ℤ] Additive A) ⧸ LinearMap.ker g) :=
    Module.Finite.equiv (LinearMap.quotKerEquivRange g).symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g)

/-- Inductive characterization of solvable groups of finite Hirsch length: admits a finite
subnormal series with abelian factors of finite torsion-free rank. -/
inductive HasFiniteHirschSeries : (P : Type) → [Group P] → Prop
  | trivial (P : Type) [Group P] [Subsingleton P] : HasFiniteHirschSeries P
  | step {P A : Type} [Group P] [CommGroup A] (f : P →* A)
      (hr : HasFiniteTorsionFreeRank A) (hker : HasFiniteHirschSeries f.ker) :
      HasFiniteHirschSeries P

lemma hasFiniteHirschSeries_of_injective {P K : Type} [Group P] [Group K]
    (h : HasFiniteHirschSeries P) (i : K →* P) (hi : Function.Injective i) :
    HasFiniteHirschSeries K := by
  induction h generalizing K with
  | trivial =>
    haveI := hi.subsingleton
    exact .trivial K
  | step f hr _ ih =>
    refine .step (f.comp i) hr
      (ih ((i.comp (f.comp i).ker.subtype).codRestrict f.ker (fun a => a.2)) ?_)
    intro a b e
    exact Subtype.ext (hi (congrArg Subtype.val e))

lemma hasFiniteHirschSeries_of_mulEquiv {P Q : Type} [Group P] [Group Q]
    (e : Q ≃* P) (h : HasFiniteHirschSeries P) : HasFiniteHirschSeries Q :=
  hasFiniteHirschSeries_of_injective h e.toMonoidHom e.injective

lemma hasFiniteHirschSeries_solvable {P : Type} [Group P] (h : HasFiniteHirschSeries P) :
    Group.IsSolvable P := by
  induction h with
  | trivial => infer_instance
  | step f _ _ ih =>
    exact Group.isSolvable_of_ker_le_range f.ker.subtype f (by simp)

lemma hasFiniteHirschSeries_of_isSolvableFiniteHirsch {P : Type} [Group P]
    (h : IsSolvableFiniteHirsch P) : HasFiniteHirschSeries P := by
  obtain ⟨hsolv, hrank⟩ := h
  obtain ⟨d, hd⟩ := hsolv.solvable
  have hstep : ∀ k : ℕ, k ≤ d → HasFiniteHirschSeries (derivedSeries P (d - k)) := by
    intro k hk
    induction k with
    | zero =>
      have hbot : derivedSeries P (d - 0) = ⊥ := by simpa using hd
      haveI : Subsingleton (derivedSeries P (d - 0)) := by rw [hbot]; infer_instance
      exact .trivial _
    | succ k ih =>
      let D := derivedSeries P (d - (k + 1))
      have hr : HasFiniteTorsionFreeRank (Abelianization D) := hrank (d - (k + 1))
      refine .step (Abelianization.of (G := D)) hr ?_
      have hker_eq : (Abelianization.of (G := D)).ker = commutator D := Abelianization.ker_of D
      have hsub : d - (k + 1) + 1 = d - k := by omega
      have hmap : (commutator D).map D.subtype = derivedSeries P (d - k) := by
        change Subgroup.map D.subtype ⁅(⊤ : Subgroup D), ⊤⁆ = derivedSeries P (d - k)
        rw [← hsub, derivedSeries_succ, Subgroup.map_commutator, Subgroup.map_top,
          Subgroup.range_subtype]
      let e : (Abelianization.of (G := D)).ker ≃* derivedSeries P (d - k) :=
        (MulEquiv.subgroupCongr hker_eq).trans
          ((Subgroup.equivMapOfInjective (commutator D) D.subtype D.subtype_injective).trans
            (MulEquiv.subgroupCongr hmap))
      exact hasFiniteHirschSeries_of_mulEquiv e (ih (by omega))
  have htop := hstep d le_rfl
  rw [Nat.sub_self, derivedSeries_zero] at htop
  exact hasFiniteHirschSeries_of_mulEquiv Subgroup.topEquiv.symm htop

lemma hasFiniteHirschSeries_quotient {P : Type} [Group P] (h : HasFiniteHirschSeries P)
    (N : Subgroup P) [N.Normal] : HasFiniteHirschSeries (P ⧸ N) := by
  induction h with
  | trivial P =>
    have : Subsingleton (P ⧸ N) :=
      ⟨fun x y => by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
        rw [Subsingleton.elim a b]⟩
    exact .trivial _
  | @step P A _ _ f hr _ ih =>
    let Q := A ⧸ (N.map f)
    let fbar : (P ⧸ N) →* Q :=
      QuotientGroup.map N (N.map f) f (Subgroup.le_comap_map f N)
    have hrQ : HasFiniteTorsionFreeRank Q :=
      hasFiniteTorsionFreeRank_of_surjective (QuotientGroup.mk'_surjective (N.map f)) hr
    refine .step fbar hrQ ?_
    let ψ : f.ker →* fbar.ker :=
      ((QuotientGroup.mk' N).comp f.ker.subtype).codRestrict fbar.ker (fun x => by
        rw [MonoidHom.mem_ker]
        change QuotientGroup.mk (s := N.map f) (f x.1) = 1
        rw [MonoidHom.mem_ker.mp x.2, QuotientGroup.mk_one])
    have hψ_surj : Function.Surjective ψ := by
      rintro ⟨q, hq⟩
      obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective q
      have hfp : f p ∈ N.map f := (QuotientGroup.eq_one_iff (f p)).mp hq
      obtain ⟨n, hn, hfn⟩ := hfp
      have hmem : p * n⁻¹ ∈ f.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hfn, mul_inv_cancel]
      refine ⟨⟨p * n⁻¹, hmem⟩, Subtype.ext ?_⟩
      change QuotientGroup.mk (s := N) (p * n⁻¹) = QuotientGroup.mk p
      rw [QuotientGroup.eq]
      simpa [mul_assoc] using hn
    let e : (f.ker ⧸ ψ.ker) ≃* fbar.ker :=
      QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj
    exact hasFiniteHirschSeries_of_mulEquiv e.symm (ih ψ.ker)

lemma hasFiniteTorsionFreeRank_abelianization_of_series {P : Type} [Group P]
    (h : HasFiniteHirschSeries P) : HasFiniteTorsionFreeRank (Abelianization P) := by
  induction h with
  | trivial P =>
    haveI : Subsingleton (Abelianization P) :=
      ⟨fun x y => by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
        rw [Subsingleton.elim a b]⟩
    haveI : Subsingleton (ℚ ⊗[ℤ] Additive (Abelianization P)) :=
      ⟨fun x y => by
        obtain ⟨d₁, m₁, _, rfl⟩ := rat_tensor_exists_pure x
        obtain ⟨d₂, m₂, _, rfl⟩ := rat_tensor_exists_pure y
        rw [Subsingleton.elim m₁ 0, Subsingleton.elim m₂ 0]; simp⟩
    exact ⟨⟨∅, eq_top_iff.mpr fun x _ => by rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _⟩⟩
  | @step P A _ _ f hr _ ih =>
    let fAb : Abelianization P →* A := Abelianization.lift f
    have hrange : HasFiniteTorsionFreeRank fAb.range :=
      hasFiniteTorsionFreeRank_of_injective fAb.range.subtype_injective hr
    let g : Abelianization f.ker →* fAb.ker :=
      (Abelianization.map f.ker.subtype).codRestrict fAb.ker (fun x => by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
        rw [MonoidHom.mem_ker]
        change fAb (Abelianization.map f.ker.subtype (Abelianization.of a)) = 1
        rw [Abelianization.map_of]
        simpa [fAb] using MonoidHom.mem_ker.mp a.2)
    have hg_surj : Function.Surjective g := by
      rintro ⟨x, hx⟩
      obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective x
      have hp : p ∈ f.ker := by
        rw [MonoidHom.mem_ker]
        have hx' : fAb (Abelianization.of p) = 1 := hx
        simpa [fAb] using hx'
      exact ⟨Abelianization.of ⟨p, hp⟩, Subtype.ext (by
        change Abelianization.map f.ker.subtype (Abelianization.of ⟨p, hp⟩) = Abelianization.of p
        rw [Abelianization.map_of]; rfl)⟩
    have hker : HasFiniteTorsionFreeRank fAb.ker :=
      hasFiniteTorsionFreeRank_of_surjective hg_surj ih
    exact hasFiniteTorsionFreeRank_of_extension fAb hker hrange

/-! ### Part 2: Periodic radical and local finiteness of periodic solvable groups -/

/-- A group is *periodic* if every element has finite positive order. -/
def IsPeriodic (G : Type*) [Group G] : Prop :=
  ∀ x : G, ∃ n : ℕ, 0 < n ∧ x ^ n = 1

/-- Every finitely generated periodic abelian group is finite. -/
lemma finite_of_fg_periodic_comm {A : Type*} [CommGroup A] [Group.FG A] (hper : IsPeriodic A) :
    Finite A := by
  classical
  obtain ⟨Sset, hSset, hSfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG A)
  let S : Finset A := hSfin.toFinset
  have hS : Subgroup.closure (S : Set A) = ⊤ := by simpa [S] using hSset
  choose ord hord_pos hord_eq using fun a : S => hper a.1
  let f : (∀ a : S, Fin (ord a)) → A := fun e => ∏ a : S, a.1 ^ (e a).val
  have hsurj : Function.Surjective f := by
    intro x
    have hx : x ∈ Subgroup.closure (S : Set A) := by rw [hS]; trivial
    refine Subgroup.closure_induction (p := fun y _ => ∃ e, f e = y) ?_ ?_ ?_ ?_ hx
    · intro y hy
      classical
      let e : ∀ a : S, Fin (ord a) := fun a =>
        if h : a = ⟨y, hy⟩ then ⟨1 % ord a, Nat.mod_lt 1 (hord_pos a)⟩ else ⟨0, hord_pos a⟩
      refine ⟨e, ?_⟩
      simp only [f]
      rw [Finset.prod_eq_single (⟨y, hy⟩ : S)]
      · simp only [e, dite_true]
        have hdiv := Nat.div_add_mod 1 (ord ⟨y, hy⟩)
        have : y ^ 1 = y ^ (ord ⟨y, hy⟩ * (1 / ord ⟨y, hy⟩) + 1 % ord ⟨y, hy⟩) := by rw [hdiv]
        rw [pow_add, pow_mul, hord_eq ⟨y, hy⟩, one_pow, one_mul] at this
        simpa using this.symm
      · intro a _ ha; simp [e, ha]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · exact ⟨fun a => ⟨0, hord_pos a⟩, by simp [f]⟩
    · rintro y z _ _ ⟨e₁, rfl⟩ ⟨e₂, rfl⟩
      refine ⟨fun a => ⟨((e₁ a).val + (e₂ a).val) % ord a, Nat.mod_lt _ (hord_pos a)⟩, ?_⟩
      simp only [f, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [← pow_add]
      have hdiv := Nat.div_add_mod ((e₁ a).val + (e₂ a).val) (ord a)
      conv_rhs => rw [← hdiv, pow_add, pow_mul, hord_eq a, one_pow, one_mul]
    · rintro y _ ⟨e, rfl⟩
      refine ⟨fun a => ⟨(ord a - (e a).val) % ord a, Nat.mod_lt _ (hord_pos a)⟩, ?_⟩
      simp only [f, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun a _ => ?_
      have hdiv := Nat.div_add_mod (ord a - (e a).val) (ord a)
      have h1 : a.1 ^ ((ord a - (e a).val) % ord a) = a.1 ^ (ord a - (e a).val) := by
        conv_rhs => rw [← hdiv, pow_add, pow_mul, hord_eq a, one_pow, one_mul]
      rw [h1]
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt (e a).isLt), hord_eq a]
  exact Finite.of_surjective f hsurj

/-- Every finitely generated periodic solvable group is finite. -/
lemma finite_of_fg_periodic_solvable {G : Type*} [Group G] [Group.FG G] [Group.IsSolvable G]
    (hper : IsPeriodic G) : Finite G := by
  obtain ⟨d, hd⟩ := Group.IsSolvable.solvable (G := G)
  induction d generalizing G with
  | zero =>
    rw [derivedSeries_zero] at hd
    haveI : Subsingleton G := ⟨fun x y => by
      have hx : x ∈ (⊥ : Subgroup G) := by rw [← hd]; trivial
      have hy : y ∈ (⊥ : Subgroup G) := by rw [← hd]; trivial
      rw [Subgroup.mem_bot.mp hx, Subgroup.mem_bot.mp hy]⟩
    infer_instance
  | succ d ih =>
    haveI : Group.FG (Abelianization G) :=
      Group.fg_of_surjective (f := Abelianization.of) QuotientGroup.mk_surjective
    have hperAb : IsPeriodic (Abelianization G) := by
      intro x
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨n, hn, hgn⟩ := hper g
      refine ⟨n, hn, ?_⟩
      change Abelianization.of g ^ n = 1
      rw [← map_pow, hgn, map_one]
    have hfinAb : Finite (Abelianization G) := finite_of_fg_periodic_comm hperAb
    haveI : Finite (G ⧸ commutator G) := hfinAb
    haveI hidx : (commutator G).FiniteIndex := ⟨by
      rw [Subgroup.index_eq_card]
      exact Nat.card_pos.ne'⟩
    haveI : Group.FG (commutator G) := Subgroup.fg_of_index_ne_zero (commutator G)
    have hperC : IsPeriodic (commutator G) := fun x => by
      obtain ⟨n, hn, hxn⟩ := hper x.1
      exact ⟨n, hn, Subtype.ext (by simpa using hxn)⟩
    have hdC : derivedSeries (commutator G) d = ⊥ := by
      have hmap : (derivedSeries (commutator G) d).map (commutator G).subtype =
          derivedSeries G (d + 1) := by
        clear ih hfinAb hidx hperC hd
        induction d with
        | zero =>
          rw [derivedSeries_zero, derivedSeries_one, Subgroup.map_top, Subgroup.range_subtype]
        | succ m ihm =>
          change (derivedSeries (commutator G) (m + 1)).map (commutator G).subtype =
            derivedSeries G ((m + 1) + 1)
          rw [derivedSeries_succ, Subgroup.map_commutator, ihm]
          conv_rhs => rw [derivedSeries_succ]
      have h1 : (derivedSeries (commutator G) d).map (commutator G).subtype = ⊥ := hmap.trans hd
      rw [Subgroup.map_eq_bot_iff, Subgroup.ker_subtype] at h1
      exact bot_unique h1
    haveI : Group.IsSolvable (commutator G) := ⟨⟨d, hdC⟩⟩
    haveI hfinC : Finite (commutator G) := ih hperC hdC
    let pair : (G ⧸ commutator G) × commutator G → G := fun p => p.1.out * p.2.1
    refine Finite.of_surjective pair fun g => ?_
    let q : G ⧸ commutator G := QuotientGroup.mk g
    have hmem : q.out⁻¹ * g ∈ commutator G := QuotientGroup.eq.mp (Quotient.out_eq q)
    exact ⟨(q, ⟨q.out⁻¹ * g, hmem⟩), by simp [pair]⟩

/-- The supremum of two normal periodic subgroups is periodic. -/
lemma isPeriodic_sup_normal {G : Type*} [Group G] {N₁ N₂ : Subgroup G} [N₁.Normal]
    (h₁ : IsPeriodic N₁) (h₂ : IsPeriodic N₂) : IsPeriodic (N₁ ⊔ N₂ : Subgroup G) := by
  rintro ⟨x, hx⟩
  rw [Subgroup.mem_sup_of_normal_left] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  obtain ⟨m, hm, hbm⟩ := h₂ ⟨b, hb⟩
  have hbm' : b ^ m = 1 := congrArg Subtype.val hbm
  have habm : (a * b) ^ m ∈ N₁ := by
    rw [← QuotientGroup.eq_one_iff]
    rw [QuotientGroup.mk_pow, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff a).mpr ha,
      one_mul, ← QuotientGroup.mk_pow, hbm', QuotientGroup.mk_one]
  obtain ⟨k, hk, hk1⟩ := h₁ ⟨(a * b) ^ m, habm⟩
  refine ⟨m * k, Nat.mul_pos hm hk, Subtype.ext ?_⟩
  have hk1' : ((a * b) ^ m) ^ k = 1 := congrArg Subtype.val hk1
  simpa [pow_mul] using hk1'

/-- The periodic radical `τ(G)`: supremum of all normal periodic subgroups of `G`. -/
def periodicRadical (G : Type*) [Group G] : Subgroup G :=
  ⨆ (N : Subgroup G) (_ : N.Normal) (_ : IsPeriodic N), N

instance periodicRadical_normal (G : Type*) [Group G] : (periodicRadical G).Normal := by
  unfold periodicRadical
  refine ⟨fun x hx g => ?_⟩
  have hle : (⨆ (N : Subgroup G) (_ : N.Normal) (_ : IsPeriodic N), N) ≤
      (periodicRadical G).comap (MulAut.conj g).toMonoidHom := by
    refine iSup_le fun N => iSup_le fun hN => iSup_le fun hper => ?_
    intro y hy
    change g * y * g⁻¹ ∈ periodicRadical G
    exact Subgroup.mem_iSup_of_mem N (Subgroup.mem_iSup_of_mem hN
      (Subgroup.mem_iSup_of_mem hper (hN.conj_mem y hy g)))
  exact hle hx

lemma periodicRadical_isPeriodic (G : Type*) [Group G] : IsPeriodic (periodicRadical G) := by
  rintro ⟨x, hx⟩
  let P : Subgroup G :=
    { carrier := {y | ∃ M : Subgroup G, M.Normal ∧ IsPeriodic M ∧ y ∈ M}
      one_mem' := ⟨⊥, inferInstance, fun ⟨z, hz⟩ => ⟨1, Nat.one_pos, Subtype.ext (by simpa using hz)⟩,
        Subgroup.one_mem _⟩
      mul_mem' := by
        rintro a b ⟨M₁, hN₁, hp₁, ha⟩ ⟨M₂, hN₂, hp₂, hb⟩
        haveI := hN₁; haveI := hN₂
        refine ⟨M₁ ⊔ M₂, inferInstance, isPeriodic_sup_normal hp₁ hp₂,
          Subgroup.mul_mem _ (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hb)⟩
      inv_mem' := by
        rintro a ⟨M, hN, hp, ha⟩
        exact ⟨M, hN, hp, M.inv_mem ha⟩ }
  have hle : periodicRadical G ≤ P :=
    iSup_le fun N => iSup_le fun hN => iSup_le fun hper => fun y hy => ⟨N, hN, hper, hy⟩
  obtain ⟨M, _, hp, hxM⟩ := hle hx
  obtain ⟨n, hn, hxn⟩ := hp ⟨x, hxM⟩
  exact ⟨n, hn, Subtype.ext (by simpa using congrArg Subtype.val hxn)⟩

lemma periodicRadical_quotient_eq_bot (G : Type*) [Group G] :
    periodicRadical (G ⧸ periodicRadical G) = ⊥ := by
  apply bot_unique
  refine iSup_le fun M => iSup_le fun hM => iSup_le fun hper => ?_
  let N : Subgroup G := M.comap (QuotientGroup.mk' (periodicRadical G))
  haveI := hM
  haveI : N.Normal := inferInstance
  have hNper : IsPeriodic N := by
    rintro ⟨x, hx⟩
    obtain ⟨m, hm, hxm⟩ := hper ⟨QuotientGroup.mk x, hx⟩
    have hxm' : x ^ m ∈ periodicRadical G := by
      rw [← QuotientGroup.eq_one_iff]
      simpa using congrArg Subtype.val hxm
    obtain ⟨k, hk, hxk⟩ := periodicRadical_isPeriodic G ⟨x ^ m, hxm'⟩
    refine ⟨m * k, Nat.mul_pos hm hk, Subtype.ext ?_⟩
    simpa [pow_mul] using congrArg Subtype.val hxk
  have hNle : N ≤ periodicRadical G :=
    le_iSup_of_le N (le_iSup_of_le inferInstance (le_iSup_of_le hNper le_rfl))
  intro q hq
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
  exact hNle hq

lemma le_periodicRadical {G : Type*} [Group G] {N : Subgroup G} [N.Normal] (hper : IsPeriodic N) :
    N ≤ periodicRadical G :=
  le_iSup_of_le N (le_iSup_of_le inferInstance (le_iSup_of_le hper le_rfl))

lemma periodicRadical_eq_bot_of_torsionFree (G : Type*) [Group G] [IsMulTorsionFree G] :
    periodicRadical G = ⊥ := by
  apply bot_unique
  intro x hx
  obtain ⟨n, hn, hxn⟩ := periodicRadical_isPeriodic G ⟨x, hx⟩
  rw [Subgroup.mem_bot]
  exact (pow_eq_one_iff_left hn.ne').mp (by simpa using congrArg Subtype.val hxn)

/-! ### Part 3: Schur's theorem via central transfer -/

/-- **Schur's theorem.** If a central subgroup `Z ≤ center K` has finite index in `K`, then
`commutator K` is finite. -/
theorem schur_commutator_finite {K : Type} [Group K] (Z : Subgroup K)
    (hZcent : Z ≤ Subgroup.center K) [Z.FiniteIndex] :
    Finite (commutator K) := by
  classical
  haveI : Z.Normal := ⟨fun z hz g => by
    have h := (Subgroup.mem_center_iff.mp (hZcent hz) g).symm
    rw [← h, mul_inv_cancel_right]
    exact hz⟩
  haveI : Finite (K ⧸ Z) := Subgroup.finite_quotient_of_finiteIndex
  letI : Fintype (K ⧸ Z) := Fintype.ofFinite (K ⧸ Z)
  let rep : (K ⧸ Z) → K := Quotient.out
  let genSet : Finset (commutator K) :=
    (Finset.univ ×ˢ Finset.univ).image fun p : (K ⧸ Z) × (K ⧸ Z) =>
      ⟨⁅rep p.1, rep p.2⁆,
        Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩
  haveI hfg_comm : Group.FG (commutator K) := by
    refine Group.fg_iff.mpr ⟨(genSet : Set (commutator K)), eq_top_iff.mpr fun x _ => ?_,
      genSet.finite_toSet⟩
    obtain ⟨x, hx⟩ := x
    rw [mem_commutator_closure] at hx
    refine Subgroup.closure_induction
      (p := fun y hy => (⟨y, mem_commutator_closure.mpr hy⟩ : commutator K) ∈
        Subgroup.closure (genSet : Set (commutator K))) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, b, rfl⟩
      let q₁ : K ⧸ Z := QuotientGroup.mk a
      let q₂ : K ⧸ Z := QuotientGroup.mk b
      have ha : (rep q₁)⁻¹ * a ∈ Z := QuotientGroup.eq.mp (Quotient.out_eq q₁)
      have hb : (rep q₂)⁻¹ * b ∈ Z := QuotientGroup.eq.mp (Quotient.out_eq q₂)
      have hza : ∀ g : K, g * ((rep q₁)⁻¹ * a) = ((rep q₁)⁻¹ * a) * g :=
        Subgroup.mem_center_iff.mp (hZcent ha)
      have hzb : ∀ g : K, g * ((rep q₂)⁻¹ * b) = ((rep q₂)⁻¹ * b) * g :=
        Subgroup.mem_center_iff.mp (hZcent hb)
      have hcomm_eq : ⁅a, b⁆ = ⁅rep q₁, rep q₂⁆ := by
        let za := (rep q₁)⁻¹ * a
        let zb := (rep q₂)⁻¹ * b
        have ha' : a = rep q₁ * za := by dsimp only [za]; group
        have hb' : b = rep q₂ * zb := by dsimp only [zb]; group
        have hza' : ∀ g, za * g = g * za := fun g => (hza g).symm
        have hzb' : ∀ g, zb * g = g * zb := fun g => (hzb g).symm
        calc ⁅a, b⁆ = ⁅rep q₁ * za, rep q₂ * zb⁆ := by rw [← ha', ← hb']
          _ = rep q₁ * za * (rep q₂ * zb) * (za⁻¹ * (rep q₁)⁻¹) * (zb⁻¹ * (rep q₂)⁻¹) := by
                rw [commutatorElement_def, mul_inv_rev, mul_inv_rev]; group
          _ = rep q₁ * (za * rep q₂) * zb * za⁻¹ * (rep q₁)⁻¹ * zb⁻¹ * (rep q₂)⁻¹ := by group
          _ = rep q₁ * (rep q₂ * za) * zb * za⁻¹ * (rep q₁)⁻¹ * zb⁻¹ * (rep q₂)⁻¹ := by rw [hza']
          _ = rep q₁ * rep q₂ * (za * zb) * za⁻¹ * (rep q₁)⁻¹ * zb⁻¹ * (rep q₂)⁻¹ := by group
          _ = rep q₁ * rep q₂ * (zb * za) * za⁻¹ * (rep q₁)⁻¹ * zb⁻¹ * (rep q₂)⁻¹ := by rw [hza']
          _ = rep q₁ * rep q₂ * zb * (rep q₁)⁻¹ * zb⁻¹ * (rep q₂)⁻¹ := by group
          _ = rep q₁ * rep q₂ * (zb * (rep q₁)⁻¹) * zb⁻¹ * (rep q₂)⁻¹ := by group
          _ = rep q₁ * rep q₂ * ((rep q₁)⁻¹ * zb) * zb⁻¹ * (rep q₂)⁻¹ := by rw [hzb']
          _ = rep q₁ * rep q₂ * (rep q₁)⁻¹ * (rep q₂)⁻¹ := by group
          _ = ⁅rep q₁, rep q₂⁆ := (commutatorElement_def _ _).symm
      have hmem : (⟨⁅rep q₁, rep q₂⁆,
          Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩ :
          commutator K) ∈ genSet :=
        Finset.mem_image.mpr ⟨(q₁, q₂), Finset.mem_univ _, rfl⟩
      exact Subgroup.subset_closure (by simpa [hcomm_eq] using hmem)
    · exact Subgroup.one_mem _
    · intro y₁ y₂ _ _ ih₁ ih₂; exact Subgroup.mul_mem _ ih₁ ih₂
    · intro y _ ih; exact Subgroup.inv_mem _ ih
  letI : CommGroup Z :=
    { Subgroup.toGroup Z with
      mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp (hZcent b.2) a.1) }
  let step : K → (K ⧸ Z) → Z := fun g q =>
    ⟨(rep (g • q))⁻¹ * (g * rep q), by
      have h1 : QuotientGroup.mk (s := Z) (rep (g • q)) = g • q := Quotient.out_eq (g • q)
      have h2 : QuotientGroup.mk (s := Z) (g * rep q) = g • q := by
        rw [QuotientGroup.mk_mul]
        change QuotientGroup.mk (s := Z) g * QuotientGroup.mk (s := Z) (rep q) = g • q
        rw [show QuotientGroup.mk (s := Z) (rep q) = q from Quotient.out_eq q]
        rfl
      exact QuotientGroup.eq.mp (h1.trans h2.symm)⟩
  let V : K →* Z :=
    { toFun := fun g => ∏ q : K ⧸ Z, step g q
      map_one' := by
        refine Finset.prod_eq_one (f := fun q : K ⧸ Z => step 1 q) fun q _ => ?_
        apply Subtype.ext
        change (rep ((1 : K) • q))⁻¹ * (1 * rep q) = 1
        simp [one_smul]
      map_mul' := fun g₁ g₂ => by
        have hreindex : (∏ q : K ⧸ Z, step g₁ (g₂ • q)) = ∏ q : K ⧸ Z, step g₁ q :=
          Fintype.prod_equiv (MulAction.toPerm g₂) (fun q => step g₁ (g₂ • q)) (fun q => step g₁ q)
            (fun _ => rfl)
        rw [← hreindex, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun q _ => Subtype.ext ?_
        change (rep ((g₁ * g₂) • q))⁻¹ * (g₁ * g₂ * rep q) =
          ((rep (g₁ • (g₂ • q)))⁻¹ * (g₁ * rep (g₂ • q))) *
          ((rep (g₂ • q))⁻¹ * (g₂ * rep q))
        rw [mul_smul]
        group }
  have hVz : ∀ z : Z, V z.1 = z ^ Fintype.card (K ⧸ Z) := by
    intro z
    have hstep : ∀ q : K ⧸ Z, step z.1 q = z := by
      intro q
      apply Subtype.ext
      have hzq : z.1 • q = q := by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        change QuotientGroup.mk (s := Z) (z.1 * x) = QuotientGroup.mk x
        rw [QuotientGroup.eq]
        have hcomm : z.1 * x = x * z.1 := (Subgroup.mem_center_iff.mp (hZcent z.2) x).symm
        rw [hcomm]; simpa [mul_assoc] using Z.inv_mem z.2
      change (rep (z.1 • q))⁻¹ * (z.1 * rep q) = z.1
      rw [hzq, ← (Subgroup.mem_center_iff.mp (hZcent z.2) (rep q))]
      group
    change (∏ q : K ⧸ Z, step z.1 q) = z ^ Fintype.card (K ⧸ Z)
    simp [hstep]
  let ZC : Subgroup (commutator K) := Z.comap (commutator K).subtype
  haveI : ZC.FiniteIndex := inferInstance
  haveI : Group.FG ZC := Subgroup.fg_of_index_ne_zero ZC
  letI : CommGroup ZC :=
    { Subgroup.toGroup ZC with
      mul_comm := fun a b =>
        Subtype.ext (Subtype.ext (Subgroup.mem_center_iff.mp (hZcent b.2) a.1.1)) }
  have hV_comm : ∀ x : commutator K, V x.1 = 1 := by
    rintro ⟨x, hx⟩
    rw [mem_commutator_closure] at hx
    refine Subgroup.closure_induction (p := fun y _ => V y = 1) ?_ (map_one V)
      (fun a b _ _ ha hb => by rw [map_mul, ha, hb, mul_one])
      (fun a _ ha => by rw [map_inv, ha, inv_one]) hx
    rintro _ ⟨a, b, rfl⟩
    rw [map_commutatorElement, comm_eq_one_iff]
    exact mul_comm _ _
  have hper_ZC : IsPeriodic ZC := by
    intro a
    refine ⟨Fintype.card (K ⧸ Z), Fintype.card_pos, ?_⟩
    have h1 : V a.1.1 = 1 := hV_comm a.1
    rw [hVz ⟨a.1.1, a.2⟩] at h1
    apply Subtype.ext; apply Subtype.ext
    simpa using congrArg Subtype.val h1
  haveI : Finite ZC := finite_of_fg_periodic_comm hper_ZC
  haveI : Finite (commutator K ⧸ ZC) := Subgroup.finite_quotient_of_finiteIndex
  let pair : (commutator K ⧸ ZC) × ZC → commutator K := fun p => p.1.out * p.2.1
  refine Finite.of_surjective pair fun g => ?_
  let q : commutator K ⧸ ZC := QuotientGroup.mk g
  have hmem : q.out⁻¹ * g ∈ ZC := QuotientGroup.eq.mp (Quotient.out_eq q)
  exact ⟨(q, ⟨q.out⁻¹ * g, hmem⟩), by simp [pair]⟩

/-! ### Part 4: Minkowski's bound on finite subgroups of `GL_r(ℚ)` -/

/-- The kernel of `GL_m(ℤ) → GL_m(ZMod 3)` is torsion-free (`3`-adic valuation check). -/
lemma gl_int_mod3_ker_torsionFree {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (hmod3 : ∀ i j, (3 : ℤ) ∣ (A - 1) i j) (hAne : A ≠ 1) {p : ℕ} (hp : Nat.Prime p) :
    A ^ p ≠ 1 := by
  intro hAp
  have hdiff_ne : A - 1 ≠ 0 := sub_ne_zero.mpr hAne
  have hex_nz : ∃ i j, (A - 1) i j ≠ 0 := by
    by_contra hall; push_neg at hall
    exact hdiff_ne (by ext i j; exact hall i j)
  obtain ⟨i₀, j₀, hnz⟩ := hex_nz
  have hbound : ∀ k : ℕ, (∀ i j, (3 : ℤ) ^ k ∣ (A - 1) i j) → k ≤ ((A - 1) i₀ j₀).natAbs := by
    intro k hk
    have hdvd : (3 : ℤ) ^ k ∣ (A - 1) i₀ j₀ := hk i₀ j₀
    have hle : (3 : ℕ) ^ k ≤ ((A - 1) i₀ j₀).natAbs := by
      have hnat : (3 : ℕ) ^ k ∣ ((A - 1) i₀ j₀).natAbs := by
        have := Int.natAbs_dvd_natAbs.mpr hdvd
        simpa using this
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr hnz) hnat
    have hk3_all : ∀ n : ℕ, n < 3 ^ n := by
      intro n
      induction n with
      | zero => decide
      | succ n ihn =>
        have h3 : 3 * (n + 1) ≤ 3 * 3 ^ n := Nat.mul_le_mul_left 3 ihn
        calc n + 1 < 3 * (n + 1) := by omega
          _ ≤ 3 * 3 ^ n := h3
          _ = 3 ^ (n + 1) := by rw [pow_succ']
    have hk3 := hk3_all k
    omega
  have hex_not : ∃ k : ℕ, ¬ (∀ i j, (3 : ℤ) ^ (k + 1) ∣ (A - 1) i j) := by
    refine ⟨((A - 1) i₀ j₀).natAbs, fun hall => ?_⟩
    have := hbound _ hall
    omega
  classical
  let k : ℕ := Nat.find hex_not
  have hk_not : ¬ (∀ i j, (3 : ℤ) ^ (k + 1) ∣ (A - 1) i j) := Nat.find_spec hex_not
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    rw [hk0'] at hk_not
    exact hk_not (by simpa using hmod3)
  have hk_dvd : ∀ i j, (3 : ℤ) ^ k ∣ (A - 1) i j := by
    have hlt : k - 1 < k := by omega
    have hmin := Nat.find_min hex_not hlt
    push_neg at hmin
    rwa [Nat.sub_add_cancel hk_pos] at hmin
  choose B hB using hk_dvd
  let BM : Matrix (Fin m) (Fin m) ℤ := Matrix.of B
  have hAB : A = 1 + (3 : ℤ) ^ k • BM := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, BM, Matrix.of_apply]
    have := hB i j
    simp only [Matrix.sub_apply] at this
    linarith
  have hB_not3 : ∃ i j, ¬ ((3 : ℤ) ∣ BM i j) := by
    by_contra hall; push_neg at hall
    apply hk_not
    intro i j
    obtain ⟨c, hc⟩ := hall i j
    refine ⟨c, ?_⟩
    rw [hB i j, show B i j = BM i j from rfl, hc, pow_succ]
    ring
  have hbinom : (1 + (3 : ℤ) ^ k • BM) ^ p =
      ∑ r ∈ Finset.range (p + 1), (p.choose r : ℤ) • (((3 : ℤ) ^ k • BM) ^ r) := by
    rw [add_comm]
    have hcomm : Commute ((3 : ℤ) ^ k • BM) (1 : Matrix (Fin m) (Fin m) ℤ) := Commute.one_right _
    rw [hcomm.add_pow]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [one_pow, mul_one, natCast_zsmul, nsmul_eq_mul, (Nat.cast_commute (p.choose r) _).symm]
  rw [hAB, hbinom] at hAp
  have hp2 : 2 ≤ p := hp.two_le
  have hsum_split :
      ∑ r ∈ Finset.range (p + 1), (p.choose r : ℤ) • (((3 : ℤ) ^ k • BM) ^ r) =
      1 + (p : ℤ) • ((3 : ℤ) ^ k • BM) +
        ∑ r ∈ Finset.Ico 2 (p + 1), (p.choose r : ℤ) • (((3 : ℤ) ^ k • BM) ^ r) := by
    have h0 : Finset.range (p + 1) = insert 0 (insert 1 (Finset.Ico 2 (p + 1))) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [h0, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp [Nat.choose_zero_right, Nat.choose_one_right, add_assoc]
  rw [hsum_split] at hAp
  have hzero : (p : ℤ) • ((3 : ℤ) ^ k • BM) +
      ∑ r ∈ Finset.Ico 2 (p + 1), (p.choose r : ℤ) • (((3 : ℤ) ^ k • BM) ^ r) = 0 := by
    have := congrArg (fun M => M - 1) hAp
    simpa [add_assoc] using this
  obtain ⟨i₁, j₁, hB1⟩ := hB_not3
  have hentry := congrArg (fun M : Matrix (Fin m) (Fin m) ℤ => M i₁ j₁) hzero
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.zero_apply,
    smul_eq_mul] at hentry
  by_cases hp3 : p = 3
  · subst hp3
    have hIco : Finset.Ico 2 (3 + 1) = {2, 3} := by decide
    rw [hIco, Finset.sum_pair (by decide)] at hentry
    have hpow2 : (((3 : ℤ) ^ k • BM) ^ 2) i₁ j₁ = (3 : ℤ) ^ (2 * k) * (BM ^ 2) i₁ j₁ := by
      rw [smul_pow, ← pow_mul, mul_comm k 2]; rfl
    have hpow3 : (((3 : ℤ) ^ k • BM) ^ 3) i₁ j₁ = (3 : ℤ) ^ (3 * k) * (BM ^ 3) i₁ j₁ := by
      rw [smul_pow, ← pow_mul, mul_comm k 3]; rfl
    rw [hpow2, hpow3] at hentry
    have hchoose2 : (Nat.choose 3 2 : ℤ) = 3 := by decide
    have hchoose3 : (Nat.choose 3 3 : ℤ) = 1 := by decide
    rw [hchoose2, hchoose3] at hentry
    have hdvd_rest : (3 : ℤ) ^ (k + 2) ∣
        (3 : ℤ) * ((3 : ℤ) ^ (2 * k) * (BM ^ 2) i₁ j₁) +
          1 * ((3 : ℤ) ^ (3 * k) * (BM ^ 3) i₁ j₁) := by
      apply dvd_add
      · have h1 : (3 : ℤ) ^ (k + 2) ∣ (3 : ℤ) ^ (2 * k + 1) := pow_dvd_pow 3 (by omega)
        have h2 : (3 : ℤ) * ((3 : ℤ) ^ (2 * k) * (BM ^ 2) i₁ j₁) =
            (3 : ℤ) ^ (2 * k + 1) * (BM ^ 2) i₁ j₁ := by rw [pow_succ']; ring
        rw [h2]; exact dvd_mul_of_dvd_left h1 _
      · have h1 : (3 : ℤ) ^ (k + 2) ∣ (3 : ℤ) ^ (3 * k) := pow_dvd_pow 3 (by omega)
        simpa using dvd_mul_of_dvd_left h1 _
    have hdvd_main : (3 : ℤ) ^ (k + 2) ∣ (3 : ℤ) ^ (k + 1) * BM i₁ j₁ := by
      have heq : (3 : ℤ) ^ (k + 1) * BM i₁ j₁ =
          -((3 : ℤ) * ((3 : ℤ) ^ (2 * k) * (BM ^ 2) i₁ j₁) +
            1 * ((3 : ℤ) ^ (3 * k) * (BM ^ 3) i₁ j₁)) := by
        rw [pow_succ']
        have h' : (3 : ℤ) * ((3 : ℤ) ^ k * BM i₁ j₁) +
            ((3 : ℤ) * ((3 : ℤ) ^ (2 * k) * (BM ^ 2) i₁ j₁) +
              1 * ((3 : ℤ) ^ (3 * k) * (BM ^ 3) i₁ j₁)) = 0 := by
          simpa [Nat.cast_ofNat] using hentry
        linarith
      rw [heq]; exact dvd_neg.mpr hdvd_rest
    apply hB1
    rw [pow_succ] at hdvd_main
    exact (mul_dvd_mul_iff_left (by positivity : (3 : ℤ) ^ (k + 1) ≠ 0)).mp hdvd_main
  · have hdvd_sum : (3 : ℤ) ^ (k + 1) ∣
        ∑ r ∈ Finset.Ico 2 (p + 1), (p.choose r : ℤ) * (((3 : ℤ) ^ k • BM) ^ r) i₁ j₁ := by
      refine Finset.dvd_sum fun r hr => ?_
      have hr2 : 2 ≤ r := (Finset.mem_Ico.mp hr).1
      have hpowr : (((3 : ℤ) ^ k • BM) ^ r) i₁ j₁ = (3 : ℤ) ^ (k * r) * (BM ^ r) i₁ j₁ := by
        rw [smul_pow, ← pow_mul]; rfl
      rw [hpowr]
      have h1 : (3 : ℤ) ^ (k + 1) ∣ (3 : ℤ) ^ (k * r) := pow_dvd_pow 3 (by nlinarith)
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h1 _) _
    have hdvd_main : (3 : ℤ) ^ (k + 1) ∣ (3 : ℤ) ^ k * ((p : ℤ) * BM i₁ j₁) := by
      have heq : (3 : ℤ) ^ k * ((p : ℤ) * BM i₁ j₁) =
          -(∑ r ∈ Finset.Ico 2 (p + 1), (p.choose r : ℤ) * (((3 : ℤ) ^ k • BM) ^ r) i₁ j₁) := by
        linarith
      rw [heq]; exact dvd_neg.mpr hdvd_sum
    rw [pow_succ] at hdvd_main
    have h3pB : (3 : ℤ) ∣ (p : ℤ) * BM i₁ j₁ :=
      (mul_dvd_mul_iff_left (by positivity : (3 : ℤ) ^ k ≠ 0)).mp hdvd_main
    have h3nat : 3 ∣ p * (BM i₁ j₁).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr h3pB
      simpa [Int.natAbs_mul] using this
    rcases Nat.prime_three.dvd_mul.mp h3nat with h3p | h3B
    · exact hp3 ((hp.dvd_iff_eq (by decide)).mp h3p)
    · exact hB1 (Int.ofNat_dvd_left.mpr h3B)

/-- Every finite subgroup of `GL_r(ℚ)` has cardinality at most `3 ^ (r * r)`. -/
theorem minkowski_finite_gl_rat_bound {r : ℕ} (F : Subgroup (Matrix.GeneralLinearGroup (Fin r) ℚ))
    [Finite F] : Nat.card F ≤ 3 ^ (r * r) := by
  classical
  letI : Fintype F := Fintype.ofFinite F
  let genSet : Finset (Fin r → ℚ) :=
    (Finset.univ ×ˢ Finset.univ).image fun p : F × Fin r => p.1.1.1.mulVec (Pi.single p.2 1)
  let Λ : Submodule ℤ (Fin r → ℚ) := Submodule.span ℤ (genSet : Set (Fin r → ℚ))
  haveI : Module.Finite ℤ Λ := Module.Finite.span_of_finite ℤ (Finset.finite_toSet genSet)
  haveI : Module.IsTorsionFree ℤ Λ := inferInstance
  haveI : Module.Free ℤ Λ := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ Λ
  have hliQ : LinearIndependent ℚ (fun i => (b i : Fin r → ℚ)) := by
    rw [linearIndependent_iff']
    intro s c hsum
    let D : ℕ := ∏ i ∈ s, (c i).den
    have hDpos : 0 < D := Finset.prod_pos fun i _ => (c i).pos
    have hDc : ∀ i ∈ s, ∃ z : ℤ, (D : ℚ) * c i = z := by
      intro i hi
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun j => (c j).den) hi
      refine ⟨q * (c i).num, ?_⟩
      rw [show D = (c i).den * q from hq]; push_cast
      have hci := (c i).mul_den_eq_num
      calc ((c i).den : ℚ) * (q : ℚ) * c i = (q : ℚ) * (c i * (c i).den) := by ring
        _ = (q : ℚ) * (c i).num := by rw [hci]
    choose cz hcz using fun i : s => hDc i.1 i.2
    let czFull : Module.Free.ChooseBasisIndex ℤ Λ → ℤ := fun i =>
      if h : i ∈ s then cz ⟨i, h⟩ else 0
    have hsumZ : ∑ i ∈ s, czFull i • (b i : Λ) = 0 := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, ZeroMemClass.coe_zero]
      have h1 : (D : ℚ) • (∑ i ∈ s, c i • (b i : Fin r → ℚ)) = 0 := by rw [hsum, smul_zero]
      rw [Finset.smul_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [czFull, dif_pos hi, smul_smul, hcz ⟨i, hi⟩, Int.cast_smul_eq_zsmul]
    have hz0 := linearIndependent_iff'.mp b.linearIndependent s czFull hsumZ
    intro i hi
    have hzi : cz ⟨i, hi⟩ = 0 := by simpa [czFull, hi] using hz0 i hi
    have hDci : (D : ℚ) * c i = 0 := by rw [hcz ⟨i, hi⟩, hzi, Int.cast_zero]
    exact (mul_eq_zero.mp hDci).resolve_left (Nat.cast_ne_zero.mpr hDpos.ne')
  letI : Fintype (Module.Free.ChooseBasisIndex ℤ Λ) := Fintype.ofFinite _
  let m : ℕ := Fintype.card (Module.Free.ChooseBasisIndex ℤ Λ)
  have hm_le : m ≤ r := by
    have h1 := hliQ.fintype_card_le_finrank
    simpa [m] using h1
  have hΛ_inv : ∀ (g : F) (v : Fin r → ℚ), v ∈ Λ → g.1.1.mulVec v ∈ Λ := by
    intro g v hv
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by
      rw [Matrix.mulVec_add]; exact Λ.add_mem hx hy) (fun a x _ hx => by
      rw [← Int.cast_smul_eq_zsmul ℚ, Matrix.mulVec_smul, Int.cast_smul_eq_zsmul ℚ]
      exact Λ.smul_mem a hx) hv
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨⟨h, i⟩, _, rfl⟩ := hx
    rw [Matrix.mulVec_mulVec]
    apply Submodule.subset_span
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨⟨g * h, i⟩, Finset.mem_univ _, rfl⟩
  let eIdx : Module.Free.ChooseBasisIndex ℤ Λ ≃ Fin m := Fintype.equivFin _
  let bFin : Module.Basis (Fin m) ℤ Λ := b.reindex eIdx
  let actEnd : F →* Module.End ℤ Λ :=
    { toFun := fun g =>
        { toFun := fun v => ⟨g.1.1.mulVec v.1, hΛ_inv g v.1 v.2⟩
          map_add' := fun x y => Subtype.ext (by simp [Matrix.mulVec_add])
          map_smul' := fun a x => Subtype.ext (by
            simp [← Int.cast_smul_eq_zsmul ℚ, Matrix.mulVec_smul]) }
      map_one' := by ext v; simp
      map_mul' := fun g₁ g₂ => by ext v; simp [Matrix.mulVec_mulVec] }
  let actHom : F →* Matrix (Fin m) (Fin m) ℤ :=
    (LinearMap.toMatrixAlgEquiv bFin).toRingHom.toMonoidHom.comp actEnd
  have hact_inj : Function.Injective actHom := by
    intro g₁ g₂ h
    have hlin : actEnd g₁ = actEnd g₂ := (LinearMap.toMatrixAlgEquiv bFin).injective h
    apply Subtype.ext; apply Units.ext
    ext i j
    have hstd : Pi.single j (1 : ℚ) ∈ Λ := by
      apply Submodule.subset_span
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨⟨1, j⟩, Finset.mem_univ _, by
        change (1 : Matrix (Fin r) (Fin r) ℚ).mulVec (Pi.single j 1) = Pi.single j 1
        rw [Matrix.one_mulVec]⟩
    have hv := congrArg (fun f : Module.End ℤ Λ => (f ⟨Pi.single j 1, hstd⟩).1 i) hlin
    simpa [actEnd, Matrix.mulVec_single] using hv
  let mod3Map : F → Matrix (Fin m) (Fin m) (ZMod 3) :=
    fun g => (actHom g).map (Int.castRingHom (ZMod 3))
  have hmod3_inj : Function.Injective mod3Map := by
    intro g₁ g₂ h
    by_contra hne
    let g := g₁ * g₂⁻¹
    have hg1 : g ≠ 1 := fun h1 => hne (mul_inv_eq_one.mp h1)
    have hg_mod3 : ∀ i j, (3 : ℤ) ∣ (actHom g - 1) i j := by
      have hcast : (actHom g).map (Int.castRingHom (ZMod 3)) = 1 := by
        have h1 : mod3Map g₁ = mod3Map g₂ := h
        have hmul : (actHom g).map (Int.castRingHom (ZMod 3)) * mod3Map g₂ = mod3Map g₂ := by
          rw [← Matrix.map_mul, ← map_mul]
          have : g * g₂ = g₁ := by simp [g]
          rw [this]; exact h1
        have hinv : mod3Map g₂ * mod3Map g₂⁻¹ = 1 := by
          rw [← Matrix.map_mul, ← map_mul, mul_inv_cancel, map_one,
            Matrix.map_one (Int.castRingHom (ZMod 3)) (map_zero _) (map_one _)]
        calc (actHom g).map (Int.castRingHom (ZMod 3))
            = (actHom g).map (Int.castRingHom (ZMod 3)) * (mod3Map g₂ * mod3Map g₂⁻¹) := by
                rw [hinv, Matrix.mul_one]
          _ = ((actHom g).map (Int.castRingHom (ZMod 3)) * mod3Map g₂) * mod3Map g₂⁻¹ := by
                rw [Matrix.mul_assoc]
          _ = 1 := by rw [hmul, hinv]
      intro i j
      have hij : ((actHom g - 1) i j : ZMod 3) = 0 := by
        have := congrArg (fun M : Matrix (Fin m) (Fin m) (ZMod 3) => M i j) hcast
        simp only [Matrix.sub_apply, Int.cast_sub]
        have h1 : ((actHom g) i j : ZMod 3) = (1 : Matrix (Fin m) (Fin m) (ZMod 3)) i j := this
        rw [h1]
        by_cases h' : i = j <;> simp [Matrix.one_apply, h']
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hij
    have hord_pos : 0 < orderOf g := orderOf_pos g
    have hord_ge2 : 2 ≤ orderOf g := by
      by_contra hlt
      have : orderOf g = 1 := by omega
      exact hg1 (orderOf_eq_one_iff.mp this)
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (show orderOf g ≠ 1 by omega)
    obtain ⟨q, hq⟩ := hpdvd
    let h' := g ^ q
    have hh'_ne : h' ≠ 1 := by
      intro h1
      have hdvd := orderOf_dvd_of_pow_eq_one h1
      have hle := Nat.le_of_dvd (by
        by_contra hq0
        have : q = 0 := by omega
        rw [this, mul_zero] at hq; omega) hdvd
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith
    have hh'_pow : h' ^ p = 1 := by
      dsimp only [h']
      rw [← pow_mul, mul_comm, ← hq, pow_orderOf_eq_one]
    have hA_ne : actHom h' ≠ 1 := fun h1 => hh'_ne (hact_inj (h1.trans (map_one actHom).symm))
    have hA_pow : actHom h' ^ p = 1 := by rw [← map_pow, hh'_pow, map_one]
    have hA_mod3 : ∀ i j, (3 : ℤ) ∣ (actHom h' - 1) i j := by
      have hcast : (actHom h').map (Int.castRingHom (ZMod 3)) = 1 := by
        have hg3 : (actHom g).map (Int.castRingHom (ZMod 3)) = 1 := by
          ext i j
          have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (hg_mod3 i j)
          simp only [Matrix.sub_apply, Int.cast_sub, sub_eq_zero] at this
          change ((actHom g) i j : ZMod 3) = (1 : Matrix (Fin m) (Fin m) (ZMod 3)) i j
          by_cases h' : i = j <;>
            simp only [Matrix.one_apply, h', ite_true, ite_false, Int.cast_one, Int.cast_zero] at this ⊢ <;>
            exact this
        change (actHom (g ^ q)).map (Int.castRingHom (ZMod 3)) = 1
        rw [map_pow, Matrix.map_pow, hg3, one_pow]
      intro i j
      have hij : ((actHom h' - 1) i j : ZMod 3) = 0 := by
        have := congrArg (fun M : Matrix (Fin m) (Fin m) (ZMod 3) => M i j) hcast
        simp only [Matrix.sub_apply, Int.cast_sub]
        have h1 : ((actHom h') i j : ZMod 3) = (1 : Matrix (Fin m) (Fin m) (ZMod 3)) i j := this
        rw [h1]; by_cases h' : i = j <;> simp [Matrix.one_apply, h']
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hij
    exact gl_int_mod3_ker_torsionFree (actHom h') hA_mod3 hA_ne hp hA_pow
  calc Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
    _ ≤ Fintype.card (Matrix (Fin m) (Fin m) (ZMod 3)) := Fintype.card_le_of_injective _ hmod3_inj
    _ = 3 ^ (m * m) := by
        change Fintype.card (Fin m → Fin m → ZMod 3) = 3 ^ (m * m)
        simp [Fintype.card_pi, ZMod.card, pow_mul]
    _ ≤ 3 ^ (r * r) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hm_le hm_le)

/-- Every periodic solvable group mapping into `GL_r(ℚ)` has finite image. -/
lemma finite_range_of_periodic_solvable_gl_rat {Q : Type*} [Group Q] [Group.IsSolvable Q]
    (hper : IsPeriodic Q) {r : ℕ} (φ : Q →* Matrix.GeneralLinearGroup (Fin r) ℚ) :
    Finite φ.range := by
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  let N : ℕ := 3 ^ (r * r) + 1
  let f := Infinite.natEmbedding φ.range
  choose pre hpre using fun i : Fin N => (f i.1).2
  let K : Subgroup Q := Subgroup.closure (Set.range pre)
  haveI : Group.FG K :=
    Group.fg_iff.mpr ⟨K.subtype ⁻¹' Set.range pre, Subgroup.closure_closure_coe_preimage,
      (Set.finite_range pre).preimage K.subtype_injective.injOn⟩
  have hperK : IsPeriodic K := fun x => by
    obtain ⟨n, hn, hxn⟩ := hper x.1
    exact ⟨n, hn, Subtype.ext (by simpa using hxn)⟩
  haveI : Finite K := finite_of_fg_periodic_solvable hperK
  let F : Subgroup (Matrix.GeneralLinearGroup (Fin r) ℚ) := K.map φ
  haveI : Finite F := Finite.of_surjective
    (fun k : K => (⟨φ k.1, ⟨k.1, k.2, rfl⟩⟩ : F))
    (fun ⟨_, ⟨k, hk, rfl⟩⟩ => ⟨⟨k, hk⟩, rfl⟩)
  have hbound : Nat.card F ≤ 3 ^ (r * r) := minkowski_finite_gl_rat_bound F
  let emb : Fin N → F := fun i =>
    ⟨(f i.1).1, ⟨pre i, Subgroup.subset_closure ⟨i, rfl⟩, hpre i⟩⟩
  have hemb_inj : Function.Injective emb := fun i j h => by
    have h1 : f i.1 = f j.1 := Subtype.ext (congrArg (fun x : F => x.1) h)
    exact Fin.ext (f.injective h1)
  have hge : N ≤ Nat.card F := by
    letI := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card]
    simpa using Fintype.card_le_of_injective emb hemb_inj
  omega

end AmenUP.NilpotentCommutator
