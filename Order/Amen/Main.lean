module

public import Order.Amen.Statement
public import Order.Amen.NilpotentCommutator
public import Order.Amen.Obstruction

/-!
# Main equivalences for virtually solvable groups of finite Hirsch length

This file assembles the three pieces:
* `Order.Amen.NilpotentCommutator` (`exists_finiteIndex_nilpotent_commutator`)
* `Order.Amen.Obstruction` (`not_uniqueProds_of_nilpotent_by_nilpotent`)
* Fixed-series Hirsch rank minimization (`periodic_of_rankIn_eq`)

to prove:
* `up_implies_locallyIndicable_of_virtuallySolvableFiniteHirsch`
* `equivalences_of_virtuallySolvableFiniteHirsch`
-/

@[expose] public section
noncomputable section

namespace AmenUP.Main

open scoped TensorProduct commutatorElement
open Subgroup AmenUP.DelayedClosure AmenUP.NilpotentCommutator AmenUP.Obstruction

/-! ### Fixed-series Hirsch rank minimization -/

section SeriesRank

variable {P : Type} [Group P]

/-- For a subgroup `A ≤ P`, the `ℚ`-subspace of `ℚ ⊗[ℤ] Additive (Abelianization (derivedSeries P i))`
spanned by the images of elements of `A ⊓ derivedSeries P i`. -/
def seriesSpan (i : ℕ) (A : Subgroup P) :
    Submodule ℚ (ℚ ⊗[ℤ] Additive (Abelianization (derivedSeries P i))) :=
  Submodule.span ℚ
    {v | ∃ (a : P) (ha : a ∈ derivedSeries P i),
      a ∈ A ∧ v = (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of (⟨a, ha⟩ : derivedSeries P i))}

lemma seriesSpan_mono (i : ℕ) {B A : Subgroup P} (hBA : B ≤ A) :
    seriesSpan i B ≤ seriesSpan i A := by
  refine Submodule.span_mono ?_
  rintro v ⟨a, ha, haB, rfl⟩
  exact ⟨a, ha, hBA haB, rfl⟩

/-- Fixed-series Hirsch rank of a subgroup `A ≤ P` relative to `derivedSeries P` of length `d`. -/
def rankIn (d : ℕ) (A : Subgroup P) : ℕ :=
  ∑ i ∈ Finset.range d, Module.finrank ℚ (seriesSpan i A)

lemma rankIn_mono (d : ℕ) (hfin : ∀ i, HasFiniteTorsionFreeRank (Abelianization (derivedSeries P i)))
    {B A : Subgroup P} (hBA : B ≤ A) :
    rankIn d B ≤ rankIn d A := by
  refine Finset.sum_le_sum fun i _ => ?_
  haveI : Module.Finite ℚ (ℚ ⊗[ℤ] Additive (Abelianization (derivedSeries P i))) := hfin i
  exact Submodule.finrank_mono (seriesSpan_mono i hBA)

lemma seriesSpan_eq_of_rankIn_eq (d : ℕ)
    (hfin : ∀ i, HasFiniteTorsionFreeRank (Abelianization (derivedSeries P i)))
    {B A : Subgroup P} (hBA : B ≤ A) (heq : rankIn d B = rankIn d A)
    {i : ℕ} (hi : i < d) :
    seriesSpan i B = seriesSpan i A := by
  haveI : Module.Finite ℚ (ℚ ⊗[ℤ] Additive (Abelianization (derivedSeries P i))) := hfin i
  have hle : ∀ j ∈ Finset.range d,
      Module.finrank ℚ (seriesSpan j B) ≤ Module.finrank ℚ (seriesSpan j A) := fun j _ => by
    haveI : Module.Finite ℚ (ℚ ⊗[ℤ] Additive (Abelianization (derivedSeries P j))) := hfin j
    exact Submodule.finrank_mono (seriesSpan_mono j hBA)
  have hfin_eq : Module.finrank ℚ (seriesSpan i B) = Module.finrank ℚ (seriesSpan i A) := by
    by_contra hne
    have hlt : Module.finrank ℚ (seriesSpan i B) < Module.finrank ℚ (seriesSpan i A) :=
      lt_of_le_of_ne (hle i (Finset.mem_range.mpr hi)) hne
    have hsum_lt : rankIn d B < rankIn d A :=
      Finset.sum_lt_sum hle ⟨i, Finset.mem_range.mpr hi, hlt⟩
    omega
  exact Submodule.eq_of_le_of_finrank_eq (seriesSpan_mono i hBA) hfin_eq

/-- If `B ≤ A ≤ P` with `B` normal in `P` and `rankIn d B = rankIn d A` (where
`derivedSeries P d = ⊥`), then `A / B` is periodic: every element of `A` has a positive power
in `B`. -/
lemma pow_mem_of_rankIn_eq (d : ℕ) (hd : derivedSeries P d = ⊥)
    (hfin : ∀ i, HasFiniteTorsionFreeRank (Abelianization (derivedSeries P i)))
    {B A : Subgroup P} [B.Normal] (hBA : B ≤ A) (heq : rankIn d B = rankIn d A) :
    ∀ a ∈ A, ∃ n : ℕ, 0 < n ∧ a ^ n ∈ B := by
  have hback : ∀ k : ℕ, k ≤ d →
      ∀ a ∈ A, a ∈ derivedSeries P (d - k) → ∃ n : ℕ, 0 < n ∧ a ^ n ∈ B := by
    intro k hk
    induction k with
    | zero =>
      intro a _ haD
      rw [Nat.sub_zero, hd, Subgroup.mem_bot] at haD
      exact ⟨1, Nat.one_pos, by rw [haD, pow_one]; exact B.one_mem⟩
    | succ k ih =>
      intro a haA haD
      let i := d - (k + 1)
      have hi_lt : i < d := by omega
      have hsub_eq : i + 1 = d - k := by omega
      have hspan : seriesSpan i B = seriesSpan i A :=
        seriesSpan_eq_of_rankIn_eq d hfin hBA heq hi_lt
      have hmemA : ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of (⟨a, haD⟩ : derivedSeries P i))) ∈
          seriesSpan i B := by
        rw [hspan]
        exact Submodule.subset_span ⟨a, haD, haA, rfl⟩
      -- Express as a finite `ℚ`-linear combination of `1 ⊗ₜ of b_j` with `b_j ∈ B ⊓ D_i`
      have hcomb : ∀ v ∈ seriesSpan i B, ∃ (m : ℕ) (b : derivedSeries P i), 0 < m ∧ b.1 ∈ B ∧
          (m : ℚ) • v = (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of b) := by
        intro v hv
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨b, hbD, hbB, rfl⟩
          exact ⟨1, ⟨b, hbD⟩, Nat.one_pos, hbB, by simp⟩
        · exact ⟨1, 1, Nat.one_pos, B.one_mem, by simp⟩
        · rintro x y _ _ ⟨m₁, b₁, hm₁, hb₁, hx⟩ ⟨m₂, b₂, hm₂, hb₂, hy⟩
          refine ⟨m₁ * m₂, b₁ ^ m₂ * b₂ ^ m₁, Nat.mul_pos hm₁ hm₂,
            B.mul_mem (B.pow_mem hb₁ m₂) (B.pow_mem hb₂ m₁), ?_⟩
          rw [Nat.cast_mul, smul_add]
          have h1 : ((m₁ : ℚ) * (m₂ : ℚ)) • x = (m₂ : ℚ) • ((m₁ : ℚ) • x) := by
            rw [mul_comm, mul_smul]
          have h2 : ((m₁ : ℚ) * (m₂ : ℚ)) • y = (m₁ : ℚ) • ((m₂ : ℚ) • y) := by
            rw [mul_smul]
          rw [h1, h2, hx, hy]
          have hsm : ∀ (n : ℕ) (c : derivedSeries P i),
              (n : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of c)) =
                (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of (c ^ n)) := by
            intro n c
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one,
              ← Int.cast_natCast (R := ℚ), ← zsmul_one, TensorProduct.smul_tmul, natCast_zsmul,
              map_pow]
            rfl
          rw [hsm m₂ b₁, hsm m₁ b₂, map_mul, ofMul_mul, TensorProduct.tmul_add]
        · rintro q x _ ⟨m, b, hm, hb, hx⟩
          let n := q.num
          let den := q.den
          refine ⟨den * m, b ^ n, Nat.mul_pos q.pos hm, B.zpow_mem hb n, ?_⟩
          have hq : (den : ℚ) * q = (n : ℚ) := by
            dsimp only [den, n]; rw [mul_comm]; exact q.mul_den_eq_num
          calc ((den * m : ℕ) : ℚ) • (q • x)
              = ((den : ℚ) * q) • ((m : ℚ) • x) := by
                  push_cast; rw [mul_smul, mul_smul, smul_comm ((m : ℚ)) q x]
            _ = (n : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of b)) := by rw [hq, hx]
            _ = (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of (b ^ n)) := by
                rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← zsmul_one,
                  TensorProduct.smul_tmul, map_zpow]
                rfl
      obtain ⟨m, b, hm, hbB, hmb⟩ := hcomb _ hmemA
      have hdiff : ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul
          (Abelianization.of ((⟨a, haD⟩ : derivedSeries P i) ^ m * b⁻¹))) = 0 := by
        have hsm : (m : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of (⟨a, haD⟩ : derivedSeries P i))) =
            (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of ((⟨a, haD⟩ : derivedSeries P i) ^ m)) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← Int.cast_natCast (R := ℚ),
            ← zsmul_one, TensorProduct.smul_tmul, natCast_zsmul, map_pow]
          rfl
        rw [hsm] at hmb
        rw [map_mul, map_inv, ofMul_mul, ofMul_inv, TensorProduct.tmul_add, TensorProduct.tmul_neg,
          hmb, add_neg_cancel]
      obtain ⟨r, hr, hrm⟩ := exists_pos_nsmul_eq_zero_of_one_tmul_eq_zero hdiff
      have hpow_comm : (((⟨a, haD⟩ : derivedSeries P i) ^ m * b⁻¹) ^ r) ∈
          commutator (derivedSeries P i) := by
        rw [← Abelianization.ker_of, MonoidHom.mem_ker, map_pow]
        change Additive.toMul (r • Additive.ofMul (Abelianization.of _)) = 1
        rw [hrm]; rfl
      have hmem_next : (a ^ m * b.1⁻¹) ^ r ∈ derivedSeries P (d - k) := by
        have hmap : (commutator (derivedSeries P i)).map (derivedSeries P i).subtype =
            derivedSeries P (d - k) := by
          change Subgroup.map (derivedSeries P i).subtype ⁅(⊤ : Subgroup (derivedSeries P i)), ⊤⁆ = _
          rw [← hsub_eq, derivedSeries_succ, Subgroup.map_commutator, Subgroup.map_top,
            Subgroup.range_subtype]
        rw [← hmap]
        exact ⟨((⟨a, haD⟩ : derivedSeries P i) ^ m * b⁻¹) ^ r, hpow_comm, by simp⟩
      have hmemA_next : (a ^ m * b.1⁻¹) ^ r ∈ A :=
        A.pow_mem (A.mul_mem (A.pow_mem haA m) (A.inv_mem (hBA hbB))) r
      obtain ⟨t, ht, hBt⟩ := ih (by omega) _ hmemA_next hmem_next
      refine ⟨m * (r * t), Nat.mul_pos hm (Nat.mul_pos hr ht), ?_⟩
      rw [← QuotientGroup.eq_one_iff]
      have hqB : QuotientGroup.mk (s := B) b.1 = 1 := (QuotientGroup.eq_one_iff b.1).mpr hbB
      have hq1 : QuotientGroup.mk (s := B) (((a ^ m * b.1⁻¹) ^ r) ^ t) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hBt
      rw [QuotientGroup.mk_pow, QuotientGroup.mk_pow, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        hqB, inv_one, mul_one, ← QuotientGroup.mk_pow, ← pow_mul, ← QuotientGroup.mk_pow,
        ← pow_mul] at hq1
      simpa [mul_assoc] using hq1
  intro a haA
  exact hback d le_rfl a haA (by rw [Nat.sub_self, derivedSeries_zero]; trivial)

end SeriesRank

/-! ### Main theorems -/

/-- Any subgroup of a virtually solvable group of finite Hirsch length is virtually solvable of
finite Hirsch length. -/
lemma isVirtuallySolvableFiniteHirsch_subgroup {G : Type} [Group G]
    (h : IsVirtuallySolvableFiniteHirsch G) (K : Subgroup G) :
    IsVirtuallySolvableFiniteHirsch K := by
  obtain ⟨P, hPfin, hPsfh⟩ := h
  let PK : Subgroup K := P.comap K.subtype
  have hsPK : HasFiniteHirschSeries PK :=
    hasFiniteHirschSeries_of_injective
      (hasFiniteHirschSeries_of_isSolvableFiniteHirsch hPsfh)
      ((K.subtype.comp PK.subtype).codRestrict P fun x => x.2)
      (fun a b e => Subtype.ext (Subtype.ext (congrArg (fun x : P => x.1) e)))
  refine ⟨PK, inferInstance, hasFiniteHirschSeries_solvable hsPK, fun n => ?_⟩
  have hsD : HasFiniteHirschSeries (derivedSeries PK n) :=
    hasFiniteHirschSeries_of_injective hsPK (derivedSeries PK n).subtype Subtype.val_injective
  exact hasFiniteTorsionFreeRank_abelianization_of_series hsD

/-- No nontrivial finitely generated torsion-free virtually solvable group of finite Hirsch length
with finite abelianization has unique products. -/
theorem not_uniqueProds_of_fg_finiteAb {K : Type} [Group K] [Group.FG K] [IsMulTorsionFree K]
    [Nontrivial K] [Finite (Abelianization K)] (hK : IsVirtuallySolvableFiniteHirsch K) :
    ¬ UniqueProds K := by
  classical
  -- Get `H₀ ◁ K` finite-index with `commutator H₀` nilpotent, and `P₀ ≤ K` finite-index solvable
  -- of finite Hirsch length, and intersect to get `P ◁ K` having BOTH properties.
  obtain ⟨H₀, hH₀_norm, hH₀_fin, hH₀_nil⟩ :=
    AmenUP.NilpotentCommutator.exists_finiteIndex_nilpotent_commutator hK
  obtain ⟨P₀, hP₀_fin, hP₀_sfh⟩ := hK
  let P : Subgroup K := (H₀ ⊓ P₀).normalCore
  haveI : P.Normal := Subgroup.normalCore_normal _
  haveI : P.FiniteIndex := inferInstance
  have hP_le_H₀ : P ≤ H₀ := (Subgroup.normalCore_le _).trans inf_le_left
  have hP_le_P₀ : P ≤ P₀ := (Subgroup.normalCore_le _).trans inf_le_right
  have hsP : HasFiniteHirschSeries P :=
    hasFiniteHirschSeries_of_injective
      (hasFiniteHirschSeries_of_isSolvableFiniteHirsch hP₀_sfh)
      (Subgroup.inclusion hP_le_P₀) (Subgroup.inclusion_injective _)
  haveI : Group.IsSolvable P := hasFiniteHirschSeries_solvable hsP
  obtain ⟨d, hd⟩ := (inferInstance : Group.IsSolvable P).solvable
  have hfinP : ∀ i, HasFiniteTorsionFreeRank (Abelianization (derivedSeries P i)) := fun i =>
    hasFiniteTorsionFreeRank_abelianization_of_series
      (hasFiniteHirschSeries_of_injective hsP (derivedSeries P i).subtype Subtype.val_injective)
  have hP_comm_nil : Group.IsNilpotent (commutator P) := by
    let emb : P →* H₀ := Subgroup.inclusion hP_le_H₀
    let embC : commutator P →* commutator H₀ :=
      (emb.comp (commutator P).subtype).codRestrict (commutator H₀)
        (fun x => map_commutator_le emb ⟨x.1, x.2, rfl⟩)
    exact isNilpotent_of_injective embC
      (fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z : commutator H₀ => z.1.1) h))) hH₀_nil
  -- Minimize `rankIn d ((H.lowerCentralSeries s).subgroupOf P)` over `H ◁ K` finite-index `≤ P`, `s ≥ 1`.
  let Pred (r : ℕ) : Prop :=
    ∃ (H : Subgroup K), H.Normal ∧ H.FiniteIndex ∧ H ≤ P ∧
      ∃ s : ℕ, 1 ≤ s ∧ rankIn d ((H.lowerCentralSeries s).subgroupOf P) = r
  have hex : ∃ r, Pred r :=
    ⟨rankIn d ((P.lowerCentralSeries 1).subgroupOf P), P, inferInstance, inferInstance, le_rfl,
      1, le_rfl, rfl⟩
  let rMin := Nat.find hex
  obtain ⟨H, hH_norm, hH_fin, hHP, s, hs, hrMin⟩ := Nat.find_spec hex
  haveI := hH_norm
  haveI := hH_fin
  let N : Subgroup K := H.lowerCentralSeries s
  haveI : N.Normal := inferInstance
  have hNH : N ≤ H := Subgroup.lowerCentralSeries_le_self H s
  have hNP : N ≤ P := hNH.trans hHP
  -- `N` is nilpotent (since `N ≤ H.lowerCentralSeries 1 ≤ (commutator P).map P.subtype`)
  haveI : Group.IsNilpotent N := by
    have hN1 : N ≤ P.lowerCentralSeries 1 :=
      (Subgroup.lowerCentralSeries_mono s hHP).trans (P.lowerCentralSeries_antitone hs)
    have hP1 : P.lowerCentralSeries 1 = (commutator P).map P.subtype := by
      rw [← Subgroup.top_subtype_lowerCentralSeries, Subgroup.top_lowerCentralSeries_one]
    rw [hP1] at hN1
    let embN : N →* commutator P :=
      { toFun := fun x =>
          let hmem := hN1 x.2
          ⟨⟨x.1, hNP x.2⟩, by
            obtain ⟨y, hy, hyEq⟩ := hmem
            exact (show y = ⟨x.1, hNP x.2⟩ from Subtype.ext hyEq) ▸ hy⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    exact isNilpotent_of_injective embN
      (fun a b h => Subtype.ext (congrArg (fun z : commutator P => z.1.1) h)) hP_comm_nil
  -- `H ⧸ N.subgroupOf H` is nilpotent (since `H.lowerCentralSeries s = N`)
  haveI : Group.IsNilpotent (H ⧸ N.subgroupOf H) := by
    refine Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨s, ?_⟩
    rw [← Subgroup.map_top_of_surjective (QuotientGroup.mk' (N.subgroupOf H))
      (QuotientGroup.mk'_surjective _), ← Subgroup.map_lowerCentralSeries,
      Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    intro x hx
    change x.1 ∈ N
    have hmap : ((⊤ : Subgroup H).lowerCentralSeries s).map H.subtype = N := by
      rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top, Subgroup.range_subtype]
    rw [← hmap]
    exact ⟨x, hx, rfl⟩
  -- `Abelianization N` has finite torsion-free rank
  have hrankN : HasFiniteTorsionFreeRank (Abelianization N) :=
    hasFiniteTorsionFreeRank_abelianization_of_series
      (hasFiniteHirschSeries_of_injective hsP (Subgroup.inclusion hNP) (Subgroup.inclusion_injective _))
  -- Minimality of `rMin` implies `hnoinv`!
  have hnoinv : ∀ (J : Subgroup K) [J.Normal] [J.FiniteIndex], J ≤ H →
      ∀ f : N →* Multiplicative ℝ,
        (∀ (j : J) (n : N),
          f ⟨j.1 * n.1 * j.1⁻¹, Subgroup.Normal.conj_mem inferInstance n.1 n.2 j.1⟩ = f n) →
        f = 1 := by
    intro J _ _ hJH f hfinv
    let M : Subgroup K := J.lowerCentralSeries (s + 1)
    have hM_le_comm : M ≤ ⁅J, N⁆ := by
      rw [show M = ⁅J.lowerCentralSeries s, J⁆ from Subgroup.lowerCentralSeries_succ J s,
        Subgroup.commutator_comm]
      exact Subgroup.commutator_mono le_rfl (Subgroup.lowerCentralSeries_mono s hJH)
    have hcomm_le_N : ⁅J, N⁆ ≤ N := Subgroup.commutator_le_right J N
    have hJP : J ≤ P := hJH.trans hHP
    have hmin_le : rMin ≤ rankIn d (M.subgroupOf P) := by
      by_contra hlt
      push_neg at hlt
      exact Nat.find_min hex hlt ⟨J, inferInstance, inferInstance, hJP, s + 1, by omega, rfl⟩
    have h1 : rankIn d (M.subgroupOf P) ≤ rankIn d ((⁅J, N⁆).subgroupOf P) :=
      rankIn_mono d hfinP (Subgroup.comap_mono hM_le_comm)
    have h2 : rankIn d ((⁅J, N⁆).subgroupOf P) ≤ rankIn d (N.subgroupOf P) :=
      rankIn_mono d hfinP (Subgroup.comap_mono hcomm_le_N)
    have hrMin' : rankIn d (N.subgroupOf P) = rMin := hrMin
    have hrank_eq : rankIn d ((⁅J, N⁆).subgroupOf P) = rankIn d (N.subgroupOf P) := by
      omega
    haveI : ((⁅J, N⁆).subgroupOf P).Normal := Subgroup.Normal.comap inferInstance _
    have hper := pow_mem_of_rankIn_eq d hd hfinP (Subgroup.comap_mono hcomm_le_N) hrank_eq
    -- `f` vanishes on `⁅J, N⁆`
    have hf_comm : ∀ x ∈ ⁅J, N⁆, ∀ hx : x ∈ N, f ⟨x, hx⟩ = 1 := by
      intro x hx
      rw [Subgroup.commutator_def] at hx
      refine Subgroup.closure_induction
        (p := fun y _ => ∀ hy : y ∈ N, f ⟨y, hy⟩ = 1) ?_ (fun _ => map_one f) ?_ ?_ hx
      · rintro _ ⟨j, hj, n, hn, rfl⟩ hy
        have hconj : f ⟨j * n * j⁻¹, Subgroup.Normal.conj_mem inferInstance n hn j⟩ = f ⟨n, hn⟩ :=
          hfinv ⟨j, hj⟩ ⟨n, hn⟩
        have heq : (⟨⁅j, n⁆, hy⟩ : N) =
            ⟨j * n * j⁻¹, Subgroup.Normal.conj_mem inferInstance n hn j⟩ * (⟨n, hn⟩ : N)⁻¹ := by
          ext; simp [commutatorElement_def]
        rw [heq, map_mul, map_inv, hconj, mul_inv_cancel]
      · rintro a b ha hb iha ihb hab
        -- Actually `a ∈ ⁅J, N⁆ ≤ N` and `b ∈ ⁅J, N⁆ ≤ N`!
        have haN : a ∈ N := hcomm_le_N (by rw [Subgroup.commutator_def]; exact ha)
        have hbN : b ∈ N := hcomm_le_N (by rw [Subgroup.commutator_def]; exact hb)
        have heq : (⟨a * b, hab⟩ : N) = ⟨a, haN⟩ * ⟨b, hbN⟩ := rfl
        rw [heq, map_mul, iha haN, ihb hbN, mul_one]
      · rintro a ha iha ha'
        have haN : a ∈ N := hcomm_le_N (by rw [Subgroup.commutator_def]; exact ha)
        have heq : (⟨a⁻¹, ha'⟩ : N) = (⟨a, haN⟩ : N)⁻¹ := rfl
        rw [heq, map_inv, iha haN, inv_one]
    ext a
    obtain ⟨n, hn, hpow⟩ := hper ⟨a.1, hNP a.2⟩ a.2
    have hfn : f (a ^ n) = 1 := hf_comm (a.1 ^ n) hpow (a ^ n).2
    rw [map_pow] at hfn
    have hadd : (n : ℝ) * Multiplicative.toAdd (f a) = 0 := by
      have h1 := congrArg Multiplicative.toAdd hfn
      simpa [nsmul_eq_mul] using h1
    have h0 : Multiplicative.toAdd (f a) = 0 :=
      (mul_eq_zero.mp hadd).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
    exact Multiplicative.toAdd.injective h0
  exact AmenUP.Obstruction.not_uniqueProds_of_nilpotent_by_nilpotent H N hNH hrankN hnoinv

/-- Every virtually solvable group of finite Hirsch length with the unique product property is
locally indicable. -/
theorem up_implies_locallyIndicable_of_virtuallySolvableFiniteHirsch
    {G : Type} [Group G] (h : IsVirtuallySolvableFiniteHirsch G) (up : UniqueProds G) :
    IsLocallyIndicable G := by
  haveI : IsMulTorsionFree G := Poly.up_tf up
  intro K _ _
  haveI : IsMulTorsionFree K :=
    ⟨fun {n} hn {a b} hab hpow =>
      Subtype.ext (IsMulTorsionFree.eq_of_pow_eq_pow_of_commute hn (hab.map K.subtype)
        (by simpa using congrArg Subtype.val hpow))⟩
  have hupK : UniqueProds K :=
    UniqueProds.of_injective_mulHom K.subtype.toMulHom Subtype.val_injective up
  have hK : IsVirtuallySolvableFiniteHirsch K := isVirtuallySolvableFiniteHirsch_subgroup h K
  have hinfAb : Infinite (Abelianization K) :=
    ⟨fun hfin => not_uniqueProds_of_fg_finiteAb hK hupK⟩
  obtain ⟨g, mul, x, nx⟩ := Fibres.character hinfAb
  let φ : K →* Multiplicative ℤ := MonoidHom.mk' (fun y => Multiplicative.ofAdd (g y))
    (fun a b => congrArg Multiplicative.ofAdd (mul a b))
  haveI : Nontrivial φ.range := ⟨φ.rangeRestrict x, 1,
    fun eq => nx (Multiplicative.ofAdd.injective (congrArg Subtype.val eq))⟩
  let e := (intCyclicMulEquiv (G := φ.range)).symm
  exact ⟨e.toMonoidHom.comp φ.rangeRestrict, e.surjective.comp φ.rangeRestrict_surjective⟩

/-- Bridge from `IsLocallyIndicable` to `Fibres.Local`. -/
lemma fibres_local_of_isLocallyIndicable {G : Type} [Group G] (h : IsLocallyIndicable G) :
    Fibres.Local G := by
  intro K _ _
  obtain ⟨f, hf⟩ := h K
  have hsurj : Function.Surjective (Abelianization.lift f) := fun z => by
    obtain ⟨k, rfl⟩ := hf z
    exact ⟨Abelianization.of k, by simp⟩
  exact Infinite.of_surjective _ hsurj

/-- Bridge from `Fibres.Left` to `Collision.IsLeftOrderable`. -/
lemma isLeftOrderable_of_fibres_left {G : Type} [Group G] (h : Fibres.Left G) :
    Collision.IsLeftOrderable G := by
  classical
  obtain ⟨r, hsto, hinv⟩ := h
  letI : LinearOrder G := linearOrderOfSTO r
  refine ⟨inferInstance, ⟨fun a b c hbc => ?_⟩⟩
  change r (a * b) (a * c)
  exact (hinv a b c).mpr hbc

/-- For every virtually solvable group `G` of finite Hirsch length, the unique product property,
diffuseness, left-orderability, and local indicability are equivalent. -/
theorem equivalences_of_virtuallySolvableFiniteHirsch
    {G : Type} [Group G] (h : IsVirtuallySolvableFiniteHirsch G) :
    (UniqueProds G ↔ Collision.Diffuse G) ∧
    (UniqueProds G ↔ Collision.IsLeftOrderable G) ∧
    (UniqueProds G ↔ IsLocallyIndicable G) := by
  have h_up_li : UniqueProds G → IsLocallyIndicable G :=
    up_implies_locallyIndicable_of_virtuallySolvableFiniteHirsch h
  have h_li_lo : IsLocallyIndicable G → Collision.IsLeftOrderable G := fun hli =>
    isLeftOrderable_of_fibres_left (fibres_local_of_isLocallyIndicable hli).left
  have h_lo_diff : Collision.IsLeftOrderable G → Collision.Diffuse G :=
    Collision.IsLeftOrderable.diffuse
  have h_diff_up : Collision.Diffuse G → UniqueProds G := fun hd =>
    @Collision.Diffuse.toUniqueProds G _ hd
  exact ⟨⟨fun u => h_lo_diff (h_li_lo (h_up_li u)), h_diff_up⟩,
    ⟨fun u => h_li_lo (h_up_li u), fun lo => h_diff_up (h_lo_diff lo)⟩,
    ⟨h_up_li, fun li => h_diff_up (h_lo_diff (h_li_lo li))⟩⟩

end AmenUP.Main
