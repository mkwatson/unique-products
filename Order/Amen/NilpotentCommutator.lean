module

public import Order.Amen.HirschMinkowski
public import Order.Amen.SolvableLinear

/-!
# Finite-index nilpotent commutator theorem for torsion-free virtually solvable groups of finite Hirsch length

This file proves `exists_finiteIndex_nilpotent_commutator`: every torsion-free virtually solvable
group `G` of finite Hirsch length contains a normal finite-index subgroup `H ◁ G` whose commutator
subgroup `commutator H` is nilpotent.

The proof combines `Order.Amen.HirschMinkowski` (finite Hirsch series, periodic radical, Schur's theorem,
and Minkowski's `3^(r²)` bound) with `Order.Amen.SolvableLinear` (`malcev_flag`) via two factored lemmas:
* `centralizer_of_periodic_abelian_step`: given `A ◁ P` torsion-free abelian of finite rank and
  `T = π⁻¹(τ(P/A))`, the centralizer `C = C_T(A)` is a normal, torsion-free abelian, finite-rank
  subgroup of finite index in `T`.
* `nilpotent_commutator_of_malcev_flag`: given `C ◁ H₂` torsion-free abelian of finite rank with
  `H₂` solvable and `commutator (H₂ ⧸ C)` nilpotent, Malcev triangularization produces a normal
  finite-index subgroup `H ≤ H₂` with `commutator H` nilpotent.
-/

@[expose] public section

namespace AmenUP.NilpotentCommutator

open scoped TensorProduct commutatorElement
open Subgroup AmenUP.DelayedClosure AmenUP.SolvableLinear

/-- If `C ◁ G`, `G ⧸ C` is nilpotent, and `G` stabilizes a finite chain `F 0 = ⊥ ≤ … ≤ F r` with
`C ≤ F r` and `[G, F (i + 1)] ≤ F i`, then `G` is nilpotent. -/
lemma isNilpotent_of_unipotent_on_normal {G : Type*} [Group G] (C : Subgroup G) [C.Normal]
    (hQ : Group.IsNilpotent (G ⧸ C))
    (r : ℕ) (F : ℕ → Subgroup G) (hF0 : F 0 = ⊥) (hFr : C ≤ F r)
    (hstep : ∀ i : ℕ, ∀ g : G, ∀ c ∈ F (i + 1), ⁅g, c⁆ ∈ F i) :
    Group.IsNilpotent G := by
  obtain ⟨m, hm⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hQ
  have hLm : lcs G m ≤ C := by
    have hmap : (lcs G m).map (QuotientGroup.mk' C) = ⊥ := by
      rw [lcs, Subgroup.map_lowerCentralSeries,
        Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective C), hm]
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hmap
    exact hmap
  have hdesc : ∀ k : ℕ, k ≤ r → lcs G (m + k) ≤ F (r - k) := by
    intro k hk
    induction k with
    | zero => simpa using hLm.trans hFr
    | succ k ih =>
      rw [show m + (k + 1) = (m + k) + 1 by omega, lcs, Subgroup.lowerCentralSeries_succ,
        Subgroup.commutator_def]
      refine (Subgroup.closure_le _).mpr ?_
      rintro _ ⟨c, hc, g, -, rfl⟩
      have hc' : c ∈ F ((r - (k + 1)) + 1) := by
        rw [show r - (k + 1) + 1 = r - k by omega]
        exact ih (by omega) hc
      have hcomm : ⁅g, c⁆ ∈ F (r - (k + 1)) := hstep _ g c hc'
      have hinv : ⁅c, g⁆ = ⁅g, c⁆⁻¹ := by simp [commutatorElement_def, mul_assoc]
      rw [hinv]
      exact (F (r - (k + 1))).inv_mem hcomm
  refine Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨m + r, bot_unique ?_⟩
  have := hdesc r le_rfl
  rwa [Nat.sub_self, hF0] at this

/-- An injective homomorphism into a nilpotent group pulls back nilpotency. -/
lemma isNilpotent_of_injective {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Injective f) (hH : Group.IsNilpotent H) : Group.IsNilpotent G := by
  obtain ⟨c, hc⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hH
  refine Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨c, bot_unique ?_⟩
  intro x hx
  rw [Subgroup.mem_bot]
  apply hf; rw [map_one]
  have hmem : f x ∈ lcs H c := by
    have hmon : (lcs G c).map f ≤ lcs H c := by
      rw [lcs, lcs, Subgroup.map_lowerCentralSeries]
      exact Subgroup.lowerCentralSeries_mono c le_top
    exact hmon ⟨x, hx, rfl⟩
  rw [lcs, hc, Subgroup.mem_bot] at hmem
  exact hmem

/-- Any normal abelian subgroup of a group with trivial periodic radical is torsion-free. -/
lemma isMulTorsionFree_of_normal_abelian {P : Type*} [Group P] (hτ : periodicRadical P = ⊥)
    (A : Subgroup P) [A.Normal] (hA_comm : ∀ x y : A, x * y = y * x) :
    IsMulTorsionFree A := by
  refine ⟨fun {n} hn {a b} hab hpow => ?_⟩
  let Ators : Subgroup P :=
    { carrier := {x | x ∈ A ∧ ∃ m : ℕ, 0 < m ∧ x ^ m = 1}
      one_mem' := ⟨A.one_mem, 1, Nat.one_pos, by simp⟩
      mul_mem' := by
        rintro x y ⟨hx, m₁, hm₁, hx1⟩ ⟨hy, m₂, hm₂, hy1⟩
        refine ⟨A.mul_mem hx hy, m₁ * m₂, Nat.mul_pos hm₁ hm₂, ?_⟩
        have hc : Commute x y := congrArg Subtype.val (hA_comm ⟨x, hx⟩ ⟨y, hy⟩)
        rw [hc.mul_pow, pow_mul, hx1, one_pow, one_mul, mul_comm, pow_mul, hy1, one_pow]
      inv_mem' := by
        rintro x ⟨hx, m, hm, hx1⟩
        exact ⟨A.inv_mem hx, m, hm, by rw [inv_pow, hx1, inv_one]⟩ }
  haveI : Ators.Normal := ⟨fun x hx g => by
    refine ⟨Subgroup.Normal.conj_mem inferInstance x hx.1 g, ?_⟩
    obtain ⟨m, hm, hx1⟩ := hx.2
    exact ⟨m, hm, by rw [conj_pow, hx1, mul_one, mul_inv_cancel]⟩⟩
  have hAtors_per : IsPeriodic Ators := fun x => by
    obtain ⟨m, hm, hx1⟩ := x.2.2
    exact ⟨m, hm, Subtype.ext (by simpa using hx1)⟩
  have hAtors_bot : Ators = ⊥ := bot_unique ((le_periodicRadical hAtors_per).trans hτ.le)
  have hab_mem : (a * b⁻¹).1 ∈ Ators :=
    ⟨(a * b⁻¹).2, n, Nat.pos_of_ne_zero hn, by
      have h1 : (a * b⁻¹) ^ n = 1 := by
        rw [hab.inv_right.mul_pow, hpow, inv_pow, mul_inv_cancel]
      simpa using congrArg Subtype.val h1⟩
  rw [hAtors_bot, Subgroup.mem_bot] at hab_mem
  exact mul_inv_eq_one.mp (Subtype.ext hab_mem)

/-- Given `A ◁ P` torsion-free abelian of finite rank in a solvable group `P` with `τ(P) = ⊥` and
`T = π⁻¹(τ(P/A))`, the centralizer `C = C_T(A)` is a normal abelian subgroup of `P` with
`A ≤ C ≤ T` and `T ⧸ C` finite. -/
lemma centralizer_of_periodic_abelian_step {P : Type} [Group P] [Group.IsSolvable P]
    (hτ : periodicRadical P = ⊥) (A : Subgroup P) [A.Normal]
    (hA_comm : ∀ x y : A, x * y = y * x)
    (hA_rank : letI : CommGroup A := { Subgroup.toGroup A with mul_comm := hA_comm }
      HasFiniteTorsionFreeRank A) :
    let T : Subgroup P := (periodicRadical (P ⧸ A)).comap (QuotientGroup.mk' A)
    ∃ C : Subgroup P, C.Normal ∧ A ≤ C ∧ C ≤ T ∧
      Finite (T ⧸ C.subgroupOf T) ∧ (∀ x y : C, x * y = y * x) := by
  letI : CommGroup A := { Subgroup.toGroup A with mul_comm := hA_comm }
  haveI : IsMulTorsionFree A := isMulTorsionFree_of_normal_abelian hτ A hA_comm
  let T : Subgroup P := (periodicRadical (P ⧸ A)).comap (QuotientGroup.mk' A)
  haveI : T.Normal := Subgroup.Normal.comap (periodicRadical_normal (P ⧸ A)) _
  have hAT : A ≤ T := fun a ha => by
    change QuotientGroup.mk a ∈ periodicRadical (P ⧸ A)
    rw [(QuotientGroup.eq_one_iff a).mpr ha]; exact Subgroup.one_mem _
  -- Conjugation action of `P` on `ℚ ⊗[ℤ] Additive A` gives `actGL : P →* GL_{rA}(ℚ)`.
  let VQ := ℚ ⊗[ℤ] Additive A
  haveI : Module.Finite ℚ VQ := hA_rank
  let rA : ℕ := Module.finrank ℚ VQ
  let bA : Module.Basis (Fin rA) ℚ VQ := Module.finBasis ℚ VQ
  let conjLin : P →* Module.End ℚ VQ :=
    { toFun := fun p => ((MulAut.conjNormal p).toMonoidHom.toAdditive.toIntLinearMap).baseChange ℚ
      map_one' := by
        ext a
        change (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (MulAut.conjNormal (1 : P) (Additive.toMul a)) = _
        simp
      map_mul' := fun p₁ p₂ => by
        ext a
        change (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (MulAut.conjNormal (p₁ * p₂) (Additive.toMul a)) =
          (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul
            (MulAut.conjNormal p₁ (MulAut.conjNormal p₂ (Additive.toMul a)))
        congr 2; ext; simp [mul_assoc] }
  let toMat := (LinearMap.toMatrixAlgEquiv bA).toRingHom.toMonoidHom
  let actGL : P →* Matrix.GeneralLinearGroup (Fin rA) ℚ :=
    { toFun := fun p =>
        ⟨toMat (conjLin p), toMat (conjLin p⁻¹),
         by rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one],
         by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]⟩
      map_one' := by apply Units.ext; change toMat (conjLin 1) = 1; rw [map_one, map_one]
      map_mul' := fun p₁ p₂ => by
        apply Units.ext
        change toMat (conjLin (p₁ * p₂)) = toMat (conjLin p₁) * toMat (conjLin p₂)
        rw [map_mul, map_mul] }
  have hact_A : ∀ a ∈ A, actGL a = 1 := by
    intro a ha
    apply Units.ext; change toMat (conjLin a) = 1
    rw [← map_one toMat]; congr 1; ext x
    change (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (MulAut.conjNormal a (Additive.toMul x)) =
      (1 : ℚ) ⊗ₜ[ℤ] x
    congr 2
    have hc := hA_comm ⟨a, ha⟩ (Additive.toMul x)
    ext; change a * (Additive.toMul x).1 * a⁻¹ = (Additive.toMul x).1
    rw [show a * (Additive.toMul x).1 = (Additive.toMul x).1 * a from congrArg Subtype.val hc]
    group
  have hact_ker_iff : ∀ p : P, actGL p = 1 ↔ ∀ a : A, p * a.1 * p⁻¹ = a.1 := by
    intro p
    constructor
    · intro hp a
      have hlin : conjLin p = 1 := (LinearMap.toMatrixAlgEquiv bA).injective
        (by simpa [actGL, toMat] using congrArg Units.val hp)
      have htmul : ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (MulAut.conjNormal p a)) =
          ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul a) :=
        LinearMap.congr_fun hlin ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul a)
      have hsub : ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (MulAut.conjNormal p a * a⁻¹)) = 0 := by
        have h1 : ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (MulAut.conjNormal p a)) -
            ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul a) = 0 := sub_eq_zero.mpr htmul
        rw [← TensorProduct.tmul_sub] at h1
        simpa [sub_eq_add_neg] using h1
      obtain ⟨k, hk, hka⟩ := exists_pos_nsmul_eq_zero_of_one_tmul_eq_zero hsub
      have hpow : (MulAut.conjNormal p a * a⁻¹) ^ k = 1 := by
        change Additive.toMul (k • Additive.ofMul (MulAut.conjNormal p a * a⁻¹)) = 1
        rw [hka]; rfl
      have h1 : MulAut.conjNormal p a * a⁻¹ = 1 := (pow_eq_one_iff_left hk.ne').mp hpow
      exact congrArg Subtype.val (mul_inv_eq_one.mp h1)
    · intro hcent
      apply Units.ext; change toMat (conjLin p) = 1
      rw [← map_one toMat]; congr 1; ext x
      change (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (MulAut.conjNormal p (Additive.toMul x)) =
        (1 : ℚ) ⊗ₜ[ℤ] x
      congr 2; ext; exact hcent (Additive.toMul x)
  let AT : Subgroup T := A.subgroupOf T
  haveI : AT.Normal := Subgroup.Normal.comap inferInstance _
  let φT : (T ⧸ AT) →* Matrix.GeneralLinearGroup (Fin rA) ℚ :=
    QuotientGroup.lift AT (actGL.comp T.subtype) (fun a ha => hact_A a.1 ha)
  have hTA_per : IsPeriodic (T ⧸ AT) := by
    intro q
    obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨n, hn, htn⟩ := periodicRadical_isPeriodic (P ⧸ A) ⟨QuotientGroup.mk t.1, t.2⟩
    refine ⟨n, hn, ?_⟩
    change QuotientGroup.mk (t ^ n) = 1
    rw [QuotientGroup.eq_one_iff]
    change t.1 ^ n ∈ A
    rw [← QuotientGroup.eq_one_iff]
    simpa using congrArg Subtype.val htn
  haveI : Group.IsSolvable (T ⧸ AT) :=
    Group.isSolvable_of_surjective (QuotientGroup.mk'_surjective AT)
  haveI hfin_im : Finite φT.range := finite_range_of_periodic_solvable_gl_rat hTA_per φT
  let C : Subgroup P :=
    { carrier := {t | t ∈ T ∧ ∀ a : A, t * a.1 * t⁻¹ = a.1}
      one_mem' := ⟨T.one_mem, fun a => by simp⟩
      mul_mem' := by
        rintro x y ⟨hxT, hx⟩ ⟨hyT, hy⟩
        refine ⟨T.mul_mem hxT hyT, fun a => ?_⟩
        calc x * y * a.1 * (x * y)⁻¹ = x * (y * a.1 * y⁻¹) * x⁻¹ := by group
          _ = x * a.1 * x⁻¹ := by rw [hy a]
          _ = a.1 := hx a
      inv_mem' := by
        rintro x ⟨hxT, hx⟩
        refine ⟨T.inv_mem hxT, fun a => ?_⟩
        have := congrArg (fun z => x⁻¹ * z * x) (hx a)
        simpa [mul_assoc] using this.symm }
  haveI hC_norm : C.Normal := ⟨fun c hc p => by
    refine ⟨Subgroup.Normal.conj_mem inferInstance c hc.1 p, fun a => ?_⟩
    have hpa : p⁻¹ * a.1 * p ∈ A := by
      simpa using Subgroup.Normal.conj_mem inferInstance a.1 a.2 p⁻¹
    have h1 := hc.2 ⟨p⁻¹ * a.1 * p, hpa⟩
    have h2 := congrArg (fun z => p * z * p⁻¹) h1
    simpa [mul_assoc] using h2⟩
  have hAC : A ≤ C := fun a ha => ⟨hAT ha, fun b => by
    have hc : a * b.1 = b.1 * a := congrArg Subtype.val (hA_comm ⟨a, ha⟩ b)
    rw [hc]; group⟩
  have hCT : C ≤ T := fun _ h => h.1
  let CT : Subgroup T := C.subgroupOf T
  haveI : CT.Normal := Subgroup.Normal.comap hC_norm _
  have hfin_TC : Finite (T ⧸ CT) := by
    let emb : (T ⧸ CT) → φT.range :=
      Quotient.lift (fun t => ⟨actGL t.1, ⟨QuotientGroup.mk t, rfl⟩⟩) (by
        intro t₁ t₂ hrel
        apply Subtype.ext
        have hc : (t₁⁻¹ * t₂).1 ∈ C := (QuotientGroup.leftRel_apply (s := CT)).mp hrel
        have h1 : actGL (t₁⁻¹ * t₂).1 = 1 := (hact_ker_iff _).mpr hc.2
        rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, inv_mul_eq_one] at h1
        exact show actGL t₁.1 = actGL t₂.1 from h1)
    have hinj : Function.Injective emb := by
      intro q₁ q₂ hq
      obtain ⟨t₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨t₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      apply QuotientGroup.eq.mpr
      have heq : actGL t₁.1 = actGL t₂.1 := congrArg Subtype.val hq
      refine ⟨(t₁⁻¹ * t₂).2, (hact_ker_iff _).mp ?_⟩
      change actGL (t₁⁻¹ * t₂).1 = 1
      rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, heq, inv_mul_cancel]
    exact Finite.of_injective emb hinj
  have hC_comm : ∀ x y : C, x * y = y * x := by
    let commC : Subgroup P := (commutator C).map C.subtype
    haveI hcommC_norm : commC.Normal := ⟨fun x hx p => by
      obtain ⟨c, hc, rfl⟩ := hx
      exact ⟨MulAut.conjNormal p c, map_commutator_le (MulAut.conjNormal p).toMonoidHom ⟨c, hc, rfl⟩,
        rfl⟩⟩
    have hcommC_per : IsPeriodic commC := by
      rintro ⟨x, hx⟩
      obtain ⟨c, hc, rfl⟩ := hx
      have hex_fg : ∃ K : Subgroup C, Group.FG K ∧ ∃ cK : K, cK.1 = c ∧ cK ∈ commutator K := by
        have hc' : c ∈ commutator C := hc
        rw [mem_commutator_closure] at hc'
        refine Subgroup.closure_induction
          (p := fun y _ => ∃ K : Subgroup C, Group.FG K ∧ ∃ cK : K, cK.1 = y ∧ cK ∈ commutator K)
          ?_ ?_ ?_ ?_ hc'
        · rintro _ ⟨a, b, rfl⟩
          let K : Subgroup C := Subgroup.closure ({a, b} : Set C)
          haveI : Group.FG K :=
            Group.fg_iff.mpr ⟨K.subtype ⁻¹' ({a, b} : Set C), Subgroup.closure_closure_coe_preimage,
              ((Set.finite_singleton b).insert a).preimage K.subtype_injective.injOn⟩
          let aK : K := ⟨a, Subgroup.subset_closure (by simp)⟩
          let bK : K := ⟨b, Subgroup.subset_closure (by simp)⟩
          exact ⟨K, inferInstance, ⁅aK, bK⁆, rfl,
            Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩
        · exact ⟨⊥, inferInstance, 1, rfl, Subgroup.one_mem _⟩
        · rintro y₁ y₂ _ _ ⟨K₁, hfg₁, c₁, hc₁, hm₁⟩ ⟨K₂, hfg₂, c₂, hc₂, hm₂⟩
          obtain ⟨S₁, hS₁, hfin₁⟩ := Group.fg_iff.mp hfg₁
          obtain ⟨S₂, hS₂, hfin₂⟩ := Group.fg_iff.mp hfg₂
          let K : Subgroup C := K₁ ⊔ K₂
          let i₁ : K₁ →* K := Subgroup.inclusion le_sup_left
          let i₂ : K₂ →* K := Subgroup.inclusion le_sup_right
          haveI : Group.FG K := by
            let Tset : Set K := (i₁ '' S₁) ∪ (i₂ '' S₂)
            refine Group.fg_iff.mpr ⟨Tset, eq_top_iff.mpr fun z _ => ?_,
              (hfin₁.image i₁).union (hfin₂.image i₂)⟩
            have hle1 : K₁ ≤ (Subgroup.closure Tset).map K.subtype := by
              intro w hw
              have hw' : (⟨w, hw⟩ : K₁) ∈ Subgroup.closure S₁ := by rw [hS₁]; trivial
              refine Subgroup.closure_induction
                (p := fun u _ => u.1 ∈ (Subgroup.closure Tset).map K.subtype)
                (fun u hu => ⟨i₁ u, Subgroup.subset_closure (Or.inl ⟨u, hu, rfl⟩), rfl⟩)
                (Subgroup.one_mem _) (fun _ _ _ _ => Subgroup.mul_mem _)
                (fun _ _ => Subgroup.inv_mem _) hw'
            have hle2 : K₂ ≤ (Subgroup.closure Tset).map K.subtype := by
              intro w hw
              have hw' : (⟨w, hw⟩ : K₂) ∈ Subgroup.closure S₂ := by rw [hS₂]; trivial
              refine Subgroup.closure_induction
                (p := fun u _ => u.1 ∈ (Subgroup.closure Tset).map K.subtype)
                (fun u hu => ⟨i₂ u, Subgroup.subset_closure (Or.inr ⟨u, hu, rfl⟩), rfl⟩)
                (Subgroup.one_mem _) (fun _ _ _ _ => Subgroup.mul_mem _)
                (fun _ _ => Subgroup.inv_mem _) hw'
            obtain ⟨w, hw, hweq⟩ := sup_le hle1 hle2 z.2
            exact (show w = z from Subtype.ext hweq) ▸ hw
          exact ⟨K, inferInstance, i₁ c₁ * i₂ c₂, by simp [i₁, i₂, hc₁, hc₂],
            Subgroup.mul_mem _ (map_commutator_le i₁ ⟨c₁, hm₁, rfl⟩)
              (map_commutator_le i₂ ⟨c₂, hm₂, rfl⟩)⟩
        · rintro y _ ⟨K, hfg, cK, hcK, hm⟩
          exact ⟨K, hfg, cK⁻¹, by simp [hcK], Subgroup.inv_mem _ hm⟩
      obtain ⟨K, hfgK, cK, hcK, hcmem⟩ := hex_fg
      let AK : Subgroup K := (A.comap C.subtype).comap K.subtype
      have hAK_cent : AK ≤ Subgroup.center K := by
        intro a ha
        rw [Subgroup.mem_center_iff]
        intro k
        apply Subtype.ext; apply Subtype.ext
        have hc := k.1.2.2 ⟨a.1.1, ha⟩
        change k.1.1 * a.1.1 = a.1.1 * k.1.1
        calc k.1.1 * a.1.1 = k.1.1 * a.1.1 * k.1.1⁻¹ * k.1.1 := by group
          _ = a.1.1 * k.1.1 := by rw [hc]
      haveI : AK.Normal := ⟨fun a ha k => by
        have h := (Subgroup.mem_center_iff.mp (hAK_cent ha) k).symm
        rw [← h, mul_inv_cancel_right]
        exact ha⟩
      haveI : Group.FG (K ⧸ AK) :=
        Group.fg_of_surjective (f := QuotientGroup.mk' AK) QuotientGroup.mk_surjective
      haveI : Group.IsSolvable (K ⧸ AK) :=
        Group.isSolvable_of_surjective (QuotientGroup.mk'_surjective AK)
      have hKAK_per : IsPeriodic (K ⧸ AK) := by
        intro q
        obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
        obtain ⟨n, hn, hkn⟩ := periodicRadical_isPeriodic (P ⧸ A) ⟨QuotientGroup.mk k.1.1, k.1.2.1⟩
        refine ⟨n, hn, ?_⟩
        change QuotientGroup.mk (k ^ n) = 1
        rw [QuotientGroup.eq_one_iff]
        change k.1.1 ^ n ∈ A
        rw [← QuotientGroup.eq_one_iff]
        simpa using congrArg Subtype.val hkn
      haveI : Finite (K ⧸ AK) := finite_of_fg_periodic_solvable hKAK_per
      haveI : AK.FiniteIndex := ⟨by rw [Subgroup.index_eq_card]; exact Nat.card_pos.ne'⟩
      haveI : Finite (commutator K) := schur_commutator_finite AK hAK_cent
      have hord := orderOf_pos (⟨cK, hcmem⟩ : commutator K)
      refine ⟨orderOf (⟨cK, hcmem⟩ : commutator K), hord, Subtype.ext ?_⟩
      have hp := pow_orderOf_eq_one (⟨cK, hcmem⟩ : commutator K)
      have hp' : cK.1.1 ^ orderOf (⟨cK, hcmem⟩ : commutator K) = 1 :=
        congrArg (fun z : commutator K => z.1.1.1) hp
      simpa [hcK] using hp'
    have hcommC_bot : commC = ⊥ := bot_unique ((le_periodicRadical hcommC_per).trans hτ.le)
    intro x y
    have hmem : ⁅x, y⁆.1 ∈ commC :=
      ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), rfl⟩
    rw [hcommC_bot, Subgroup.mem_bot] at hmem
    exact Subtype.ext (comm_eq_one_iff.mp hmem)
  exact ⟨C, hC_norm, hAC, hCT, hfin_TC, hC_comm⟩

/-- Given a normal finite-index subgroup `H₂ ◁ P` containing a normal torsion-free abelian
finite-rank subgroup `C ◁ P` with `commutator (H₂ ⧸ C)` nilpotent, Malcev triangularization yields
a normal finite-index subgroup `H ◁ P` with `commutator H` nilpotent. -/
lemma nilpotent_commutator_of_malcev_flag {P : Type} [Group P] [Group.IsSolvable P]
    (H₂ C : Subgroup P) [H₂.FiniteIndex] [C.Normal]
    (hC_comm : ∀ x y : C, x * y = y * x)
    (hC_tf : IsMulTorsionFree C)
    (hC_rank : letI : CommGroup C := { Subgroup.toGroup C with mul_comm := hC_comm }
      HasFiniteTorsionFreeRank C)
    (hQ₂_nil : letI : (C.subgroupOf H₂).Normal := Subgroup.Normal.comap inferInstance _
      Group.IsNilpotent (commutator (H₂ ⧸ C.subgroupOf H₂))) :
    ∃ H : Subgroup P, H.Normal ∧ H.FiniteIndex ∧ Group.IsNilpotent (commutator H) := by
  letI : CommGroup C := { Subgroup.toGroup C with mul_comm := hC_comm }
  let CH₂ : Subgroup H₂ := C.subgroupOf H₂
  haveI : CH₂.Normal := Subgroup.Normal.comap inferInstance _
  let VC_Q := ℚ ⊗[ℤ] Additive C
  haveI : Module.Finite ℚ VC_Q := hC_rank
  let rC : ℕ := Module.finrank ℚ VC_Q
  let bC : Module.Basis (Fin rC) ℚ VC_Q := Module.finBasis ℚ VC_Q
  let conjLinC : H₂ →* Module.End ℚ VC_Q :=
    { toFun := fun h => ((MulAut.conjNormal h.1).toMonoidHom.toAdditive.toIntLinearMap).baseChange ℚ
      map_one' := by
        ext a
        change (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (MulAut.conjNormal (1 : P) (Additive.toMul a)) = _
        simp
      map_mul' := fun h₁ h₂ => by
        ext a
        change (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (MulAut.conjNormal (h₁.1 * h₂.1) (Additive.toMul a)) =
          (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul
            (MulAut.conjNormal h₁.1 (MulAut.conjNormal h₂.1 (Additive.toMul a)))
        congr 2; ext; simp [mul_assoc] }
  let matC : H₂ →* Matrix (Fin rC) (Fin rC) ℚ :=
    (LinearMap.toMatrixAlgEquiv bC).toRingHom.toMonoidHom.comp conjLinC
  let ρC : Rep H₂ (Fin rC → ℂ) :=
    { toFun := fun h => Matrix.toLin' ((matC h).map (Rat.castHom ℂ))
      map_one' := by
        rw [map_one, Matrix.map_one (Rat.castHom ℂ) (map_zero _) (map_one _), Matrix.toLin'_one]; rfl
      map_mul' := fun h₁ h₂ => by
        rw [map_mul, Matrix.map_mul, Matrix.toLin'_mul]; rfl }
  haveI : Group.IsSolvable H₂ := inferInstance
  obtain ⟨H₃, F, _, hH₃_fin, hF0, hFr, _, hFuni⟩ := malcev_flag ρC
  haveI := hH₃_fin
  haveI : (H₃.map H₂.subtype).FiniteIndex := finiteIndex_map_subtype H₂ H₃
  let H : Subgroup P := (H₃.map H₂.subtype).normalCore
  have hH_le_map : H ≤ H₃.map H₂.subtype := Subgroup.normalCore_le _
  have hH_le_H₂ : H ≤ H₂ := hH_le_map.trans (Subgroup.map_subtype_le H₃)
  have hH_to_H₃ : ∀ (h : P) (hh : h ∈ H), (⟨h, hH_le_H₂ hh⟩ : H₂) ∈ H₃ := by
    intro h hh
    obtain ⟨k, hk, heq⟩ := hH_le_map hh
    exact (show k = ⟨h, hH_le_H₂ hh⟩ from Subtype.ext heq) ▸ hk
  let jH₃ : H →* H₃ :=
    { toFun := fun h => ⟨⟨h.1, hH_le_H₂ h.2⟩, hH_to_H₃ h.1 h.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hj_comm : ∀ g : commutator H, jH₃ g.1 ∈ commutator H₃ := fun g =>
    map_commutator_le jH₃ ⟨g.1, g.2, rfl⟩
  let ιC : C → (Fin rC → ℂ) := fun c j => (bC.repr ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul c) j : ℂ)
  have hιC_add : ∀ c₁ c₂ : C, ιC (c₁ * c₂) = ιC c₁ + ιC c₂ := by
    intro c₁ c₂; ext j
    simp only [ιC, Pi.add_apply, ← Rat.cast_add]
    congr 1
    have h1 : ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (c₁ * c₂)) =
        ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul c₁) + ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul c₂) := by
      rw [ofMul_mul, TensorProduct.tmul_add]
    rw [h1, map_add]; rfl
  have hιC_one : ιC 1 = 0 := by ext j; simp [ιC]
  have hιC_inv : ∀ c : C, ιC c⁻¹ = -ιC c := by
    intro c
    have h := hιC_add c c⁻¹
    rw [mul_inv_cancel, hιC_one] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  have hιC_inj : ∀ c : C, ιC c = 0 → c = 1 := by
    intro c hc
    have hrepr : bC.repr ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul c) = 0 := by
      ext j
      have hj : (bC.repr ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul c) j : ℂ) = 0 := congrFun hc j
      exact_mod_cast hj
    have htmul : ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul c) = 0 := bC.repr.injective (by simpa using hrepr)
    obtain ⟨k, hk, hkc⟩ := exists_pos_nsmul_eq_zero_of_one_tmul_eq_zero htmul
    have hpow : c ^ k = 1 := by
      change Additive.toMul (k • Additive.ofMul c) = 1
      rw [hkc]; rfl
    exact (pow_eq_one_iff_left hk.ne').mp hpow
  have hιC_conj : ∀ (h : H₂) (c : C), ιC (MulAut.conjNormal h.1 c) = ρC h (ιC c) := by
    intro h c; ext j
    have hmat := LinearMap.toMatrix_mulVec_repr bC bC (conjLinC h) ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul c)
    have hq : bC.repr ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (MulAut.conjNormal h.1 c)) j =
        ((matC h).mulVec (bC.repr ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul c))) j :=
      congrFun hmat.symm j
    simp only [ιC, ρC, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.toLin'_apply, hq,
      Matrix.mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul]
    rfl
  let C' : Subgroup (commutator H) := (C.comap H.subtype).comap (commutator H).subtype
  haveI : C'.Normal := Subgroup.Normal.comap (Subgroup.Normal.comap inferInstance _) _
  have hQ'_nil : Group.IsNilpotent ((commutator H) ⧸ C') := by
    let ψ : H →* (H₂ ⧸ CH₂) := (QuotientGroup.mk' CH₂).comp (Subgroup.inclusion hH_le_H₂)
    let ψC : commutator H →* commutator (H₂ ⧸ CH₂) :=
      (ψ.comp (commutator H).subtype).codRestrict (commutator (H₂ ⧸ CH₂))
        (fun x => map_commutator_le ψ ⟨x.1, x.2, rfl⟩)
    let ψQ : ((commutator H) ⧸ C') →* commutator (H₂ ⧸ CH₂) :=
      QuotientGroup.lift C' ψC (fun x hx => by
        apply Subtype.ext
        change QuotientGroup.mk (s := CH₂) (⟨x.1.1, hH_le_H₂ x.1.2⟩ : H₂) = 1
        rw [QuotientGroup.eq_one_iff]
        exact hx)
    have hψQ_inj : Function.Injective ψQ := by
      intro q₁ q₂ hq
      obtain ⟨x₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨x₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      apply QuotientGroup.eq.mpr
      have h1 : ψC (x₁⁻¹ * x₂) = 1 := by rw [map_mul, map_inv, inv_mul_eq_one]; exact hq
      have h2 : QuotientGroup.mk (s := CH₂) (⟨(x₁⁻¹ * x₂).1.1, hH_le_H₂ (x₁⁻¹ * x₂).1.2⟩ : H₂) =
          1 := congrArg Subtype.val h1
      rw [QuotientGroup.eq_one_iff] at h2
      exact h2
    exact isNilpotent_of_injective ψQ hψQ_inj hQ₂_nil
  let Fsub : ℕ → Subgroup (commutator H) := fun i =>
    { carrier := {x | ∃ hx : x.1.1 ∈ C, ιC ⟨x.1.1, hx⟩ ∈ F i}
      one_mem' := ⟨C.one_mem, by
        change ιC (1 : C) ∈ F i
        rw [hιC_one]; exact (F i).zero_mem⟩
      mul_mem' := by
        rintro x y ⟨hx, hFx⟩ ⟨hy, hFy⟩
        refine ⟨C.mul_mem hx hy, ?_⟩
        have heq : (⟨(x * y).1.1, C.mul_mem hx hy⟩ : C) = ⟨x.1.1, hx⟩ * ⟨y.1.1, hy⟩ := rfl
        rw [heq, hιC_add]; exact (F i).add_mem hFx hFy
      inv_mem' := by
        rintro x ⟨hx, hFx⟩
        refine ⟨C.inv_mem hx, ?_⟩
        have heq : (⟨(x⁻¹).1.1, C.inv_mem hx⟩ : C) = (⟨x.1.1, hx⟩ : C)⁻¹ := rfl
        rw [heq, hιC_inv]; exact (F i).neg_mem hFx }
  have hFsub0 : Fsub 0 = ⊥ := by
    apply bot_unique
    rintro x ⟨hx, hFx⟩
    rw [hF0, Submodule.mem_bot] at hFx
    rw [Subgroup.mem_bot]
    have h1 : (⟨x.1.1, hx⟩ : C) = 1 := hιC_inj ⟨x.1.1, hx⟩ hFx
    exact Subtype.ext (Subtype.ext (congrArg (fun z : C => z.1) h1))
  have hFsubr : C' ≤ Fsub rC := fun x hx => by
    have hr : Module.finrank ℂ (Fin rC → ℂ) = rC := by simp
    rw [hr] at hFr
    exact ⟨hx, by rw [hFr]; trivial⟩
  have hFsub_step : ∀ i : ℕ, ∀ g : commutator H, ∀ c ∈ Fsub (i + 1), ⁅g, c⁆ ∈ Fsub i := by
    rintro i g c ⟨hcC, hcF⟩
    have hcommC : ⁅g, c⁆.1.1 ∈ C := by
      change g.1.1 * c.1.1 * g.1.1⁻¹ * c.1.1⁻¹ ∈ C
      exact C.mul_mem (Subgroup.Normal.conj_mem inferInstance c.1.1 hcC g.1.1) (C.inv_mem hcC)
    refine ⟨hcommC, ?_⟩
    have heq : (⟨⁅g, c⁆.1.1, hcommC⟩ : C) =
        MulAut.conjNormal (⟨g.1.1, hH_le_H₂ g.1.2⟩ : H₂).1 ⟨c.1.1, hcC⟩ * (⟨c.1.1, hcC⟩ : C)⁻¹ := by
      ext; rfl
    rw [heq, hιC_add, hιC_inv, hιC_conj, ← sub_eq_add_neg]
    exact hFuni i (jH₃ g.1) (hj_comm g) (ιC ⟨c.1.1, hcC⟩) hcF
  exact ⟨H, inferInstance, inferInstance,
    isNilpotent_of_unipotent_on_normal C' hQ'_nil rC Fsub hFsub0 hFsubr hFsub_step⟩

/-- Core induction: every group `P` with a finite Hirsch series and trivial periodic radical
contains a normal finite-index subgroup `H ◁ P` with nilpotent commutator subgroup. -/
theorem exists_finiteIndex_nilpotent_commutator_of_series
    {P : Type} [Group P] (hs : HasFiniteHirschSeries P) (hτ : periodicRadical P = ⊥) :
    ∃ H : Subgroup P, H.Normal ∧ H.FiniteIndex ∧ Group.IsNilpotent (commutator H) := by
  haveI : Group.IsSolvable P := hasFiniteHirschSeries_solvable hs
  obtain ⟨d, hd⟩ := (inferInstance : Group.IsSolvable P).solvable
  induction d generalizing P with
  | zero =>
    rw [derivedSeries_zero] at hd
    haveI : Subsingleton P := ⟨fun x y => by
      have hx : x ∈ (⊥ : Subgroup P) := by rw [← hd]; trivial
      have hy : y ∈ (⊥ : Subgroup P) := by rw [← hd]; trivial
      rw [Subgroup.mem_bot.mp hx, Subgroup.mem_bot.mp hy]⟩
    exact ⟨⊤, inferInstance, inferInstance, inferInstance⟩
  | succ d ih =>
    let A : Subgroup P := derivedSeries P d
    haveI : A.Normal := inferInstance
    have hA_comm : ∀ x y : A, x * y = y * x := by
      intro x y
      have h1 : ⁅x.1, y.1⁆ ∈ derivedSeries P (d + 1) := by
        rw [derivedSeries_succ]
        exact Subgroup.commutator_mem_commutator x.2 y.2
      rw [hd, Subgroup.mem_bot] at h1
      exact Subtype.ext (comm_eq_one_iff.mp h1)
    have hA_rank : letI : CommGroup A := { Subgroup.toGroup A with mul_comm := hA_comm }
        HasFiniteTorsionFreeRank A := by
      letI : CommGroup A := { Subgroup.toGroup A with mul_comm := hA_comm }
      have hsA : HasFiniteHirschSeries A :=
        hasFiniteHirschSeries_of_injective hs A.subtype A.subtype_injective
      have hAb : HasFiniteTorsionFreeRank (Abelianization A) :=
        hasFiniteTorsionFreeRank_abelianization_of_series hsA
      exact hasFiniteTorsionFreeRank_of_surjective
        (f := Abelianization.lift (MonoidHom.id A))
        (fun a => ⟨Abelianization.of a, by simp⟩) hAb
    let T : Subgroup P := (periodicRadical (P ⧸ A)).comap (QuotientGroup.mk' A)
    haveI : T.Normal := Subgroup.Normal.comap (periodicRadical_normal (P ⧸ A)) _
    have hAT : A ≤ T := fun a ha => by
      change QuotientGroup.mk a ∈ periodicRadical (P ⧸ A)
      rw [(QuotientGroup.eq_one_iff a).mpr ha]; exact Subgroup.one_mem _
    obtain ⟨C, hC_norm, hAC, hCT, hfin_TC, hC_comm⟩ :=
      centralizer_of_periodic_abelian_step hτ A hA_comm hA_rank
    haveI := hC_norm
    haveI hC_tf : IsMulTorsionFree C := isMulTorsionFree_of_normal_abelian hτ C hC_comm
    have hC_rank : letI : CommGroup C := { Subgroup.toGroup C with mul_comm := hC_comm }
        HasFiniteTorsionFreeRank C := by
      letI : CommGroup C := { Subgroup.toGroup C with mul_comm := hC_comm }
      have hsC : HasFiniteHirschSeries C :=
        hasFiniteHirschSeries_of_injective hs C.subtype C.subtype_injective
      have hAb : HasFiniteTorsionFreeRank (Abelianization C) :=
        hasFiniteTorsionFreeRank_abelianization_of_series hsC
      exact hasFiniteTorsionFreeRank_of_surjective
        (f := Abelianization.lift (MonoidHom.id C))
        (fun c => ⟨Abelianization.of c, by simp⟩) hAb
    have hsPT : HasFiniteHirschSeries (P ⧸ T) := hasFiniteHirschSeries_quotient hs T
    have hτPT : periodicRadical (P ⧸ T) = ⊥ := by
      let φ : (P ⧸ A) →* (P ⧸ T) := QuotientGroup.map A T (MonoidHom.id P) hAT
      have hφ_surj : Function.Surjective φ := fun q => by
        obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective q
        exact ⟨QuotientGroup.mk p, rfl⟩
      have hφ_ker : φ.ker = periodicRadical (P ⧸ A) := by
        ext q; obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective q
        change QuotientGroup.mk (s := T) p = 1 ↔
          QuotientGroup.mk (s := A) p ∈ periodicRadical (P ⧸ A)
        rw [QuotientGroup.eq_one_iff]; rfl
      let e : ((P ⧸ A) ⧸ periodicRadical (P ⧸ A)) ≃* (P ⧸ T) :=
        (QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)
      apply bot_unique
      refine iSup_le fun N => iSup_le fun hN => iSup_le fun hper => ?_
      haveI := hN
      let N' : Subgroup ((P ⧸ A) ⧸ periodicRadical (P ⧸ A)) := N.comap e.toMonoidHom
      haveI : N'.Normal := Subgroup.Normal.comap hN _
      have hN'per : IsPeriodic N' := fun x => by
        obtain ⟨n, hn, hxn⟩ := hper ⟨e x.1, x.2⟩
        exact ⟨n, hn, Subtype.ext (e.injective (by simpa [map_pow] using congrArg Subtype.val hxn))⟩
      have hN'bot : N' = ⊥ :=
        bot_unique ((le_periodicRadical hN'per).trans (periodicRadical_quotient_eq_bot (P ⧸ A)).le)
      intro y hy
      rw [Subgroup.mem_bot]
      have hmem : e.symm y ∈ N' := by simpa [N'] using hy
      rw [hN'bot, Subgroup.mem_bot] at hmem
      exact e.symm.injective (hmem.trans (map_one e.symm).symm)
    have hdPT : derivedSeries (P ⧸ T) d = ⊥ := by
      have hmap : ∀ m : ℕ, (derivedSeries P m).map (QuotientGroup.mk' T) =
          derivedSeries (P ⧸ T) m := by
        intro m
        induction m with
        | zero =>
          simp [derivedSeries_zero,
            Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective T)]
        | succ m ihm =>
          rw [derivedSeries_succ, derivedSeries_succ, Subgroup.map_commutator, ihm]
      rw [← hmap d, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
      exact hAT
    obtain ⟨H₁bar, hH₁bar_norm, hH₁bar_fin, hH₁bar_nil⟩ :=
      ih hsPT hτPT (hasFiniteHirschSeries_solvable hsPT) hdPT
    let H₁ : Subgroup P := H₁bar.comap (QuotientGroup.mk' T)
    haveI : H₁.Normal := Subgroup.Normal.comap hH₁bar_norm _
    haveI : H₁.FiniteIndex := inferInstance
    have hTH₁ : T ≤ H₁ := fun t ht => by
      change QuotientGroup.mk t ∈ H₁bar
      rw [(QuotientGroup.eq_one_iff t).mpr ht]; exact H₁bar.one_mem
    let CT : Subgroup T := C.subgroupOf T
    haveI : CT.Normal := Subgroup.Normal.comap hC_norm _
    let conjTC : P →* Equiv.Perm (T ⧸ CT) :=
      { toFun := fun p =>
          { toFun := QuotientGroup.map CT CT (MulAut.conjNormal p).toMonoidHom (fun t ht =>
              Subgroup.Normal.conj_mem hC_norm t.1 ht p)
            invFun := QuotientGroup.map CT CT (MulAut.conjNormal p⁻¹).toMonoidHom (fun t ht =>
              Subgroup.Normal.conj_mem hC_norm t.1 ht p⁻¹)
            left_inv := fun q => by
              obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
              change QuotientGroup.mk (MulAut.conjNormal p⁻¹ (MulAut.conjNormal p t)) = _
              congr 1; ext; simp
            right_inv := fun q => by
              obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
              change QuotientGroup.mk (MulAut.conjNormal p (MulAut.conjNormal p⁻¹ t)) = _
              congr 1; ext; simp }
        map_one' := by
          ext q; obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
          change QuotientGroup.mk (MulAut.conjNormal (1 : P) t) = _; congr 1; ext; simp
        map_mul' := fun p₁ p₂ => by
          ext q; obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
          change QuotientGroup.mk (MulAut.conjNormal (p₁ * p₂) t) =
            QuotientGroup.mk (MulAut.conjNormal p₁ (MulAut.conjNormal p₂ t))
          congr 1; ext; simp [mul_assoc] }
    let Kcent : Subgroup P := conjTC.ker
    haveI : Kcent.Normal := MonoidHom.normal_ker conjTC
    haveI : Kcent.FiniteIndex := by
      haveI : Finite (Equiv.Perm (T ⧸ CT)) := inferInstance
      haveI : Finite (P ⧸ Kcent) :=
        Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange conjTC).symm.toEquiv
      exact ⟨by rw [Subgroup.index_eq_card]; exact Nat.card_pos.ne'⟩
    let H₂ : Subgroup P := H₁ ⊓ Kcent
    haveI : H₂.Normal := inferInstance
    haveI : H₂.FiniteIndex := inferInstance
    have hCH₂ : C ≤ H₂ := fun c hc => ⟨hTH₁ (hCT hc), by
      ext q; obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
      change QuotientGroup.mk (MulAut.conjNormal c t) = QuotientGroup.mk t
      rw [QuotientGroup.eq]
      change ((c * t.1 * c⁻¹)⁻¹ * t.1) ∈ C
      have heq : (c * t.1 * c⁻¹)⁻¹ * t.1 = c * (t.1⁻¹ * c⁻¹ * t.1) := by group
      rw [heq]
      have hconj : t.1⁻¹ * c⁻¹ * t.1 ∈ C := by
        simpa using Subgroup.Normal.conj_mem hC_norm c⁻¹ (C.inv_mem hc) t.1⁻¹
      exact C.mul_mem hc hconj⟩
    let CH₂ : Subgroup H₂ := C.subgroupOf H₂
    haveI : CH₂.Normal := Subgroup.Normal.comap hC_norm _
    have hQ₂_nil : Group.IsNilpotent (commutator (H₂ ⧸ CH₂)) := by
      let πT : (H₂ ⧸ CH₂) →* H₁bar :=
        QuotientGroup.lift CH₂
          (((QuotientGroup.mk' T).comp H₂.subtype).codRestrict H₁bar (fun x => x.2.1))
          (fun x hx => Subtype.ext ((QuotientGroup.eq_one_iff x.1).mpr (hCT hx)))
      obtain ⟨m, hm⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hH₁bar_nil
      let πC : commutator (H₂ ⧸ CH₂) →* commutator H₁bar :=
        (πT.comp (commutator (H₂ ⧸ CH₂)).subtype).codRestrict (commutator H₁bar)
          (fun x => map_commutator_le πT ⟨x.1, x.2, rfl⟩)
      have hker_cent : ∀ z : H₂ ⧸ CH₂, πT z = 1 → ∀ g : H₂ ⧸ CH₂, g * z = z * g := by
        intro z hz g
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
        obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective g
        have hxT : x.1 ∈ T := (QuotientGroup.eq_one_iff x.1).mp (congrArg Subtype.val hz)
        have hyK : conjTC y.1 = 1 := y.2.2
        have hfix : conjTC y.1 (QuotientGroup.mk (s := CT) ⟨x.1, hxT⟩) =
            QuotientGroup.mk (s := CT) ⟨x.1, hxT⟩ := by rw [hyK]; rfl
        have hrel : (MulAut.conjNormal y.1 ⟨x.1, hxT⟩)⁻¹ * ⟨x.1, hxT⟩ ∈ CT :=
          QuotientGroup.eq.mp hfix
        change QuotientGroup.mk (s := CH₂) (y * x) = QuotientGroup.mk (s := CH₂) (x * y)
        rw [QuotientGroup.eq]
        change (y.1 * x.1)⁻¹ * (x.1 * y.1) ∈ C
        have hrel' : y.1 * x.1⁻¹ * y.1⁻¹ * x.1 ∈ C := by
          have h0 : ((MulAut.conjNormal y.1 ⟨x.1, hxT⟩)⁻¹ * ⟨x.1, hxT⟩).1 ∈ C := hrel
          have heq : ((MulAut.conjNormal y.1 ⟨x.1, hxT⟩)⁻¹ * ⟨x.1, hxT⟩).1 =
              y.1 * x.1⁻¹ * y.1⁻¹ * x.1 := by
            change (y.1 * x.1 * y.1⁻¹)⁻¹ * x.1 = _; group
          rwa [heq] at h0
        have hconj := Subgroup.Normal.conj_mem hC_norm _ hrel' y.1⁻¹
        have heq2 : y.1⁻¹ * (y.1 * x.1⁻¹ * y.1⁻¹ * x.1) * (y.1⁻¹)⁻¹ =
            (y.1 * x.1)⁻¹ * (x.1 * y.1) := by group
        rwa [heq2] at hconj
      refine Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨m + 1, bot_unique ?_⟩
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_def]
      refine (Subgroup.closure_le _).mpr ?_
      rintro _ ⟨z, hz, g, -, rfl⟩
      have hz_ker : πT z.1 = 1 := by
        have hmem : πC z ∈ lcs (commutator H₁bar) m := by
          have hmon : (lcs (commutator (H₂ ⧸ CH₂)) m).map πC ≤ lcs (commutator H₁bar) m := by
            rw [lcs, lcs, Subgroup.map_lowerCentralSeries]
            exact Subgroup.lowerCentralSeries_mono m le_top
          exact hmon ⟨z, hz, rfl⟩
        rw [lcs, hm, Subgroup.mem_bot] at hmem
        exact congrArg Subtype.val hmem
      change ⁅z, g⁆ ∈ (⊥ : Subgroup (commutator (H₂ ⧸ CH₂)))
      rw [Subgroup.mem_bot]
      apply Subtype.ext
      exact comm_eq_one_iff.mpr (hker_cent z.1 hz_ker g.1).symm
    exact nilpotent_commutator_of_malcev_flag H₂ C hC_comm hC_tf hC_rank hQ₂_nil

/-- Every torsion-free virtually solvable group of finite Hirsch length contains a normal
finite-index subgroup whose commutator subgroup is nilpotent. -/
theorem exists_finiteIndex_nilpotent_commutator
    {G : Type} [Group G] [IsMulTorsionFree G]
    (h : IsVirtuallySolvableFiniteHirsch G) :
    ∃ H : Subgroup G, H.Normal ∧ H.FiniteIndex ∧ Group.IsNilpotent (commutator H) := by
  obtain ⟨P₀, hP₀_fin, hP₀_sfh⟩ := h
  let P : Subgroup G := P₀.normalCore
  haveI : P.Normal := Subgroup.normalCore_normal P₀
  haveI : P.FiniteIndex := inferInstance
  have hsP : HasFiniteHirschSeries P :=
    hasFiniteHirschSeries_of_injective
      (hasFiniteHirschSeries_of_isSolvableFiniteHirsch hP₀_sfh)
      (Subgroup.inclusion P₀.normalCore_le) (Subgroup.inclusion_injective _)
  haveI : IsMulTorsionFree P :=
    ⟨fun {n} hn {a b} hab hpow =>
      Subtype.ext (IsMulTorsionFree.eq_of_pow_eq_pow_of_commute hn (hab.map P.subtype)
        (by simpa using congrArg Subtype.val hpow))⟩
  obtain ⟨H₁, hH₁_norm, hH₁_fin, hH₁_nil⟩ :=
    exists_finiteIndex_nilpotent_commutator_of_series hsP (periodicRadical_eq_bot_of_torsionFree P)
  haveI := hH₁_fin
  haveI : (H₁.map P.subtype).FiniteIndex := finiteIndex_map_subtype P H₁
  let H : Subgroup G := (H₁.map P.subtype).normalCore
  have hH_le : H ≤ H₁.map P.subtype := Subgroup.normalCore_le _
  let emb : H →* H₁ :=
    { toFun := fun x =>
        ⟨⟨x.1, (Subgroup.map_subtype_le H₁) (hH_le x.2)⟩, by
          obtain ⟨y, hy, heq⟩ := hH_le x.2
          exact (show y = ⟨x.1, (Subgroup.map_subtype_le H₁) (hH_le x.2)⟩ from
            Subtype.ext heq) ▸ hy⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hemb_inj : Function.Injective emb := fun x y h =>
    Subtype.ext (congrArg (fun z : H₁ => z.1.1) h)
  let embC : commutator H →* commutator H₁ :=
    (emb.comp (commutator H).subtype).codRestrict (commutator H₁)
      (fun x => map_commutator_le emb ⟨x.1, x.2, rfl⟩)
  have hembC_inj : Function.Injective embC := fun x y h =>
    Subtype.ext (hemb_inj (congrArg Subtype.val h))
  exact ⟨H, inferInstance, inferInstance, isNilpotent_of_injective embC hembC_inj hH₁_nil⟩

end AmenUP.NilpotentCommutator
