/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Depth.Inv.Statement

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intrinsic certification depth (`pairingDepth`): Theorems 1–6

This file establishes the foundational properties of `DepthInv.pairingDepth`, `DepthInv.sl2Depth`,
and `DepthInv.sl2PairingDepth`, proving Theorems 1 through 6:

* Theorem 1 (`hasPairingDepth_of_any_universe`): universe independence of `HasPairingDepth`.
* Theorem 2 (`pairingDepth_eq_zero_iff_diffuse`): `pairingDepth G = 0 ↔ Collision.Diffuse G`
  for every group `G` of arbitrary cardinality.
* Theorem 3 (`uniqueProds_of_pairingDepth_lt_top`): `pairingDepth G < ⊤ → UniqueProds G`.
* Theorem 4 (`pairingDepth_congr`): isomorphism invariance across universes.
* Theorem 5 (`pairingDepth_le_of_injective`): monotonicity under injective homomorphisms.
* Theorem 6 (`pairingDepth_prod_int`): direct-product stability `× Multiplicative ℤ`.
-/

@[expose] public section

universe u v w

namespace DepthInv.Basic

open Complex Finset UPMech UPMech.Game UPMech.Hierarchy DepthInv

/-! ### General `PeakClosedDepth` transport and infimum API -/

/-- Pullback of `IsDepthPeakFree` along an injective group homomorphism. -/
theorem isDepthPeakFree_pullback {G : Type u} {H : Type v} {Z : Type w}
    [Group G] [Group H] (P : SeparatingPairing G Z) (f : H →* G) (hf : Function.Injective f)
    {k : ℕ} (hk : IsDepthPeakFree P k) :
    IsDepthPeakFree (P.pullback f hf) k := by
  classical
  intro g p q hbad
  have hfg : f g ≠ 1 := fun heq ↦ hbad.1 (hf (heq.trans (map_one f).symm))
  have hbad' : IsBadTriple P (f g) p q := ⟨hfg, hbad.2⟩
  have hclosed := hk (f g) p q hbad'
  have himg : ({1, f g} : Finset G) = ({1, g} : Finset H).image f := by
    simp [image_insert, map_one]
  exact peakClosedDepth_pullback P f hf hclosed himg himg

/-- Transport of `PeakClosedDepth` backwards along an equivariant map preserving `ω` up to a
nonzero scalar (or preserving norms and equality of `ω`-values). -/
lemma peakClosedDepth_of_equivariant {G : Type u} {Z₁ : Type v} {Z₂ : Type w}
    [Group G] [DecidableEq G]
    (P₁ : SeparatingPairing G Z₁) (P₂ : SeparatingPairing G Z₂)
    (ι : Z₁ → Z₂)
    (hact : ∀ g z, ι (P₁.act g z) = P₂.act g (ι z))
    (hnorm : ∀ u v a b, ‖P₁.ω u v‖ ≤ ‖P₁.ω a b‖ ↔ ‖P₂.ω (ι u) (ι v)‖ ≤ ‖P₂.ω (ι a) (ι b)‖)
    {p q : Z₁} {k : ℕ} {S T : Finset G}
    (h : PeakClosedDepth P₂ (ι p) (ι q) k S T) :
    PeakClosedDepth P₁ p q k S T := by
  have hlt : ∀ u v a b, ‖P₂.ω (ι u) (ι v)‖ < ‖P₂.ω (ι a) (ι b)‖ →
      ‖P₁.ω u v‖ < ‖P₁.ω a b‖ := by
    intro u v a b hlt'
    exact lt_of_not_ge fun hge ↦ hlt'.not_ge ((hnorm a b u v).mp hge)
  induction h with
  | prune x y hx hy hgt =>
    refine PeakClosedDepth.prune x y hx hy (hlt p q (P₁.act x p) (P₁.act y q) ?_)
    rwa [hact, hact]
  | branch x y hx hy _ ih =>
    refine PeakClosedDepth.branch x y hx hy fun g hg ht hs ↦ ?_
    refine ih g hg (fun t htm ↦ ?_) (fun s hsm ↦ ?_)
    · rw [← hact, ← hact]
      exact (hnorm _ _ _ _).mp (ht t htm)
    · rw [← hact, ← hact]
      exact (hnorm _ _ _ _).mp (hs s hsm)

/-- Transport of `IsDepthPeakFree` backwards along an equivariant map preserving `ω` strictly. -/
theorem isDepthPeakFree_of_equivariant {G : Type u} {Z₁ : Type v} {Z₂ : Type w}
    [Group G] (P₁ : SeparatingPairing G Z₁) (P₂ : SeparatingPairing G Z₂)
    (ι : Z₁ → Z₂)
    (hact : ∀ g z, ι (P₁.act g z) = P₂.act g (ι z))
    (hω : ∀ u v, P₁.ω u v = P₂.ω (ι u) (ι v))
    {k : ℕ} (hk : IsDepthPeakFree P₂ k) :
    IsDepthPeakFree P₁ k := by
  classical
  intro g p q hbad
  have hbad₂ : IsBadTriple P₂ g (ι p) (ι q) := by
    refine ⟨hbad.1, ?_, ?_, ?_, ?_⟩
    · rw [← hω]; exact hbad.2.1
    · rw [← hact, ← hact, ← hω, ← hω]; exact hbad.2.2.1
    · rw [← hact, ← hω, ← hω]; exact hbad.2.2.2.1
    · rw [← hact, ← hω, ← hω]; exact hbad.2.2.2.2
  exact peakClosedDepth_of_equivariant P₁ P₂ ι hact
    (fun u v a b ↦ by rw [hω, hω]) (hk g (ι p) (ι q) hbad₂)

/-- `NoOrderTwo` pulls back along injective group homomorphisms. -/
lemma noOrderTwo_of_injective {G : Type u} {H : Type v} [Group G] [Group H]
    (f : H →* G) (hf : Function.Injective f) (h2 : NoOrderTwo G) : NoOrderTwo H := by
  intro x hx
  apply hf
  rw [map_one]
  exact h2 (f x) (by rw [← map_mul, hx, map_one])

/-- Every torsion-free group has no element of order `2`. -/
lemma noOrderTwo_of_isMulTorsionFree {G : Type u} [Group G] [IsMulTorsionFree G] :
    NoOrderTwo G := by
  intro g hg
  have hpow : g ^ (2 : ℕ) = (1 : G) ^ (2 : ℕ) := by simpa [pow_two] using hg
  exact IsMulTorsionFree.eq_of_pow_eq_pow_of_commute (by norm_num) (Commute.one_right g) hpow

/-- `HasPairingDepth` is monotone in `k`. -/
lemma hasPairingDepth_mono {G : Type u} [Group G] {k l : ℕ} (hkl : k ≤ l)
    (hk : HasPairingDepth G k) : HasPairingDepth G l :=
  let ⟨h2, Z, P, hpf⟩ := hk
  ⟨h2, Z, P, UPMech.Hierarchy.depthPeakFree_mono P hkl hpf⟩

/-- `HasSL2Depth` is monotone in `k`. -/
lemma hasSL2Depth_mono {G : Type u} [Group G] {k l : ℕ} (hkl : k ≤ l)
    (hk : HasSL2Depth G k) : HasSL2Depth G l :=
  let ⟨h2, ρ, hρ, hpf⟩ := hk
  ⟨h2, ρ, hρ, UPMech.Hierarchy.depthPeakFree_mono _ hkl hpf⟩

/-- Monotonicity helper for `ℕ∞` infima of monotone predicates on `ℕ`. -/
lemma iInf_nat_le_coe_iff {P : ℕ → Prop} (hmono : ∀ {k l}, k ≤ l → P k → P l) (n : ℕ) :
    (⨅ (k : ℕ) (_ : P k), (k : ℕ∞)) ≤ (n : ℕ∞) ↔ P n := by
  constructor
  · intro hle
    by_contra hnot
    have hge : ((n + 1 : ℕ) : ℕ∞) ≤ ⨅ (k : ℕ) (_ : P k), (k : ℕ∞) := by
      refine le_iInf fun k ↦ le_iInf fun hk ↦ ?_
      have hkn : n + 1 ≤ k := by
        by_contra hlt
        exact hnot (hmono (by omega) hk)
      exact_mod_cast hkn
    have hbad : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := hge.trans hle
    have hbad' : n + 1 ≤ n := by exact_mod_cast hbad
    omega
  · intro hn
    exact iInf₂_le n hn

/-- `pairingDepth G ≤ n` if and only if `HasPairingDepth G n`. -/
theorem pairingDepth_le_coe_iff {G : Type u} [Group G] (n : ℕ) :
    pairingDepth G ≤ (n : ℕ∞) ↔ HasPairingDepth G n :=
  iInf_nat_le_coe_iff hasPairingDepth_mono n

/-- `sl2Depth G ≤ n` if and only if `HasSL2Depth G n`. -/
theorem sl2Depth_le_coe_iff {G : Type u} [Group G] (n : ℕ) :
    sl2Depth G ≤ (n : ℕ∞) ↔ HasSL2Depth G n :=
  iInf_nat_le_coe_iff hasSL2Depth_mono n

/-- `sl2PairingDepth Γ ≤ n` if and only if `NoOrderTwo Γ ∧ IsDepthPeakFree (sl2Pairing Γ) n`. -/
theorem sl2PairingDepth_le_coe_iff (Γ : Subgroup SL2C) (n : ℕ) :
    sl2PairingDepth Γ ≤ (n : ℕ∞) ↔ NoOrderTwo Γ ∧ IsDepthPeakFree (sl2Pairing Γ) n :=
  iInf_nat_le_coe_iff (fun hkl ⟨h2, h⟩ ↦ ⟨h2, UPMech.Hierarchy.depthPeakFree_mono _ hkl h⟩) n

/-- `pairingDepth G < ⊤` if and only if `∃ k : ℕ, HasPairingDepth G k`. -/
theorem pairingDepth_lt_top_iff {G : Type u} [Group G] :
    pairingDepth G < ⊤ ↔ ∃ k : ℕ, HasPairingDepth G k := by
  constructor
  · intro hlt
    lift pairingDepth G to ℕ using hlt.ne with n hn
    exact ⟨n, (pairingDepth_le_coe_iff n).mp hn.symm.le⟩
  · rintro ⟨k, hk⟩
    exact lt_of_le_of_lt ((pairingDepth_le_coe_iff k).mpr hk) (ENat.natCast_lt_top k)

/-- `pairingDepth G = ⊤` if and only if `∀ k : ℕ, ¬ HasPairingDepth G k`. -/
theorem pairingDepth_eq_top_iff {G : Type u} [Group G] :
    pairingDepth G = ⊤ ↔ ∀ k : ℕ, ¬ HasPairingDepth G k := by
  constructor
  · intro htop k hk
    have hle := (pairingDepth_le_coe_iff k).mpr hk
    rw [htop] at hle
    exact (ENat.natCast_lt_top k).not_ge hle
  · intro hno
    rw [eq_top_iff]
    exact le_iInf fun k ↦ le_iInf fun hk ↦ (hno k hk).elim

/-- `sl2Depth G = ⊤` if and only if `∀ k : ℕ, ¬ HasSL2Depth G k`. -/
theorem sl2Depth_eq_top_iff {G : Type u} [Group G] :
    sl2Depth G = ⊤ ↔ ∀ k : ℕ, ¬ HasSL2Depth G k := by
  constructor
  · intro htop k hk
    have hle := (sl2Depth_le_coe_iff k).mpr hk
    rw [htop] at hle
    exact (ENat.natCast_lt_top k).not_ge hle
  · intro hno
    rw [eq_top_iff]
    exact le_iInf fun k ↦ le_iInf fun hk ↦ (hno k hk).elim

/-- `sl2PairingDepth Γ = ⊤` if and only if `∀ k : ℕ, ¬ (NoOrderTwo Γ ∧ IsDepthPeakFree _ k)`. -/
theorem sl2PairingDepth_eq_top_iff (Γ : Subgroup SL2C) :
    sl2PairingDepth Γ = ⊤ ↔ ∀ k : ℕ, ¬ (NoOrderTwo Γ ∧ IsDepthPeakFree (sl2Pairing Γ) k) := by
  constructor
  · intro htop k hk
    have hle := (sl2PairingDepth_le_coe_iff Γ k).mpr hk
    rw [htop] at hle
    exact (ENat.natCast_lt_top k).not_ge hle
  · intro hno
    rw [eq_top_iff]
    exact le_iInf fun k ↦ le_iInf fun hk ↦ (hno k hk).elim

/-! ### Theorem 1: Universe independence -/

/-- **Theorem 1 (Universe independence)**: a depth-`k` peak-free separating pairing on a carrier
`Z : Type w` in any universe yields `HasPairingDepth G k` (on a carrier in `Type u`), and hence
`pairingDepth G ≤ k`. -/
theorem hasPairingDepth_of_any_universe {G : Type u} [Group G] {Z : Type w}
    (P : SeparatingPairing G Z) (h2 : NoOrderTwo G) {k : ℕ}
    (hk : IsDepthPeakFree P k) :
    HasPairingDepth G k ∧ pairingDepth G ≤ (k : ℕ∞) := by
  let pS (S : Finset G) : Z := (P.separates S).choose
  let qS (S : Finset G) : Z := (P.separates S).choose_spec.choose
  let Z' : Type u := Finset G × Bool × G
  let ι : Z' → Z := fun ⟨S, b, g⟩ ↦ P.act g (if b then qS S else pS S)
  have hact : ∀ g (z : Z'), ι (z.1, z.2.1, g * z.2.2) = P.act g (ι z) := by
    rintro g ⟨S, b, x⟩
    simp only [ι, P.act_mul]
  let P' : SeparatingPairing G Z' :=
    { act := fun g z ↦ (z.1, z.2.1, g * z.2.2)
      act_one := fun ⟨S, b, x⟩ ↦ by simp
      act_mul := fun g h ⟨S, b, x⟩ ↦ by simp [mul_assoc]
      ω := fun u v ↦ P.ω (ι u) (ι v)
      ω_inv := fun g u v ↦ by rw [hact, hact, P.ω_inv]
      separates := fun S ↦ by
        refine ⟨(S, false, 1), (S, true, 1), fun g hg h hh hne ↦ ?_⟩
        change P.ω (P.act 1 (pS S)) (P.act (g * 1) (qS S)) ≠
          P.ω (P.act 1 (pS S)) (P.act (h * 1) (qS S))
        rw [P.act_one, mul_one, mul_one]
        exact (P.separates S).choose_spec.choose_spec g hg h hh hne }
  have hpf' : IsDepthPeakFree P' k :=
    isDepthPeakFree_of_equivariant P' P ι hact (fun _ _ ↦ rfl) hk
  have hhas : HasPairingDepth G k := ⟨h2, Z', P', hpf'⟩
  exact ⟨hhas, (pairingDepth_le_coe_iff k).mpr hhas⟩

/-! ### Theorem 2: Exact depth-0 characterization (`pairingDepth G = 0 ↔ Diffuse G`) -/

section DiffusePairing

/-- Every finite subset `F` of a diffuse group admits a ranking `r : H → ℕ` injective on `F`
whose maximum on any nonempty subset `A ⊆ F` is extremal in `A`. -/
private lemma exists_extremal_rank {H : Type*} [Group H] [Collision.Diffuse H] :
    ∀ F : Finset H, ∃ r : H → ℕ,
      (∀ x ∈ F, ∀ y ∈ F, x ≠ y → r x ≠ r y) ∧
      (∀ A : Finset H, A ⊆ F → ∀ a ∈ A, (∀ b ∈ A, r b ≤ r a) → Collision.IsExtremal A a) := by
  classical
  intro F
  induction hcard : F.card using Nat.strong_induction_on generalizing F with
  | h n ih =>
    rcases F.eq_empty_or_nonempty with rfl | hFne
    · refine ⟨fun _ ↦ 0, by simp, fun A hA a ha _ ↦ ?_⟩
      exact (notMem_empty a (hA ha)).elim
    · obtain ⟨m, hm⟩ := Collision.Diffuse.exists_isExtremal hFne
      let F' : Finset H := F.erase m
      have hcard' : F'.card < n := by
        rw [← hcard]
        exact card_erase_lt_of_mem hm.1
      obtain ⟨r', hinj', hext'⟩ := ih F'.card hcard' F' rfl
      let M : ℕ := F'.sup r' + 1
      let r : H → ℕ := fun x ↦ if x = m then M else r' x
      have hr_lt : ∀ x ∈ F', r' x < M := fun x hx ↦
        Nat.lt_succ_of_le (le_sup (f := r') hx)
      refine ⟨r, ?_, ?_⟩
      · intro x hx y hy hne
        by_cases hxm : x = m
        · subst hxm
          have hy' : y ∈ F' := mem_erase.mpr ⟨hne.symm, hy⟩
          dsimp only [r]
          simp only [↓reduceIte, hne.symm]
          exact (hr_lt y hy').ne'
        · by_cases hym : y = m
          · subst hym
            have hx' : x ∈ F' := mem_erase.mpr ⟨hxm, hx⟩
            dsimp only [r]
            simp only [hxm, ↓reduceIte]
            exact (hr_lt x hx').ne
          · dsimp only [r]
            simp only [hxm, hym, ↓reduceIte]
            exact hinj' x (mem_erase.mpr ⟨hxm, hx⟩) y (mem_erase.mpr ⟨hym, hy⟩) hne
      · intro A hAF a ha hmax
        by_cases hmA : m ∈ A
        · have ham : a = m := by
            by_contra hne
            have ha' : a ∈ F' := mem_erase.mpr ⟨hne, hAF ha⟩
            have hle : M ≤ r' a := by
              have h1 := hmax m hmA
              dsimp only [r] at h1
              simpa [hne] using h1
            exact (hr_lt a ha').not_ge hle
          subst ham
          exact hm.mono hAF ha
        · have hAF' : A ⊆ F' := fun x hx ↦
            mem_erase.mpr ⟨fun hxm ↦ hmA (hxm ▸ hx), hAF hx⟩
          apply hext' A hAF' a ha
          intro b hb
          have h1 := hmax b hb
          have hbm : b ≠ m := fun h ↦ hmA (h ▸ hb)
          have ham : a ≠ m := fun h ↦ hmA (h ▸ ha)
          dsimp only [r] at h1
          simpa [hbm, ham] using h1

/-- Every diffuse group admits a strict total order `lt` forbidding `lt (h⁻¹ * a) a ∧ lt (h * a) a`
for every `h ≠ 1`. -/
private lemma exists_extremal_order {H : Type*} [Group H] [Collision.Diffuse H] :
    ∃ lt : H → H → Prop,
      (∀ x, ¬ lt x x) ∧
      (∀ x y z, lt x y → lt y z → lt x z) ∧
      (∀ x y, x ≠ y → lt x y ∨ lt y x) ∧
      (∀ a h : H, h ≠ 1 → ¬ (lt (h⁻¹ * a) a ∧ lt (h * a) a)) := by
  classical
  have hrank : ∀ F : Finset H, ∃ r : H → ℕ,
      (∀ x ∈ F, ∀ y ∈ F, x ≠ y → r x ≠ r y) ∧
      (∀ A : Finset H, A ⊆ F → ∀ a ∈ A, (∀ b ∈ A, r b ≤ r a) → Collision.IsExtremal A a) :=
    exists_extremal_rank
  let rF (F : Finset H) : H → ℕ := (hrank F).choose
  have hrF_inj (F : Finset H) : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → rF F x ≠ rF F y :=
    (hrank F).choose_spec.1
  have hrF_ext (F : Finset H) :
      ∀ A : Finset H, A ⊆ F → ∀ a ∈ A, (∀ b ∈ A, rF F b ≤ rF F a) → Collision.IsExtremal A a :=
    (hrank F).choose_spec.2
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (Filter.atTop : Filter (Finset H))
  let lt : H → H → Prop := fun x y ↦ {F : Finset H | rF F x < rF F y} ∈ U
  refine ⟨lt, ?_, ?_, ?_, ?_⟩
  · intro x hx
    dsimp only [lt] at hx
    have hempty : ({F : Finset H | rF F x < rF F x} : Set (Finset H)) = ∅ := by
      ext F; simp
    rw [hempty] at hx
    exact U.empty_notMem hx
  · intro x y z hxy hyz
    have hinter : {F : Finset H | rF F x < rF F y} ∩ {F : Finset H | rF F y < rF F z} ∈ U :=
      Filter.inter_mem hxy hyz
    refine Filter.mem_of_superset hinter fun F hF ↦ ?_
    exact lt_trans (Set.mem_ofPred_eq.mp hF.1) (Set.mem_ofPred_eq.mp hF.2)
  · intro x y hne
    have hsup : {F : Finset H | ({x, y} : Finset H) ⊆ F} ∈ U :=
      hU (Filter.mem_atTop {x, y})
    have hunion : {F : Finset H | rF F x < rF F y} ∪ {F : Finset H | rF F y < rF F x} ∈ U := by
      refine Filter.mem_of_superset hsup fun F hF ↦ ?_
      have hneq : rF F x ≠ rF F y :=
        hrF_inj F x (hF (by simp)) y (hF (by simp)) hne
      exact lt_or_gt_of_ne hneq
    exact (Ultrafilter.union_mem_iff.mp hunion)
  · intro a h hh ⟨h1, h2⟩
    let A : Finset H := {a, h * a, h⁻¹ * a}
    have hA_mem : {F : Finset H | A ⊆ F} ∈ U := hU (Filter.mem_atTop A)
    have hall : ({F : Finset H | A ⊆ F} ∩
        ({F : Finset H | rF F (h⁻¹ * a) < rF F a} ∩
         {F : Finset H | rF F (h * a) < rF F a})) ∈ U :=
      Filter.inter_mem hA_mem (Filter.inter_mem h1 h2)
    obtain ⟨F, hAF, hlt1, hlt2⟩ := U.nonempty_of_mem hall
    have hext : Collision.IsExtremal A a := by
      refine hrF_ext F A hAF a (by simp [A]) fun b hb ↦ ?_
      simp only [A, mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      · exact le_rfl
      · exact hlt2.le
      · exact hlt1.le
    exact hh (hext.eq_one_of_mul_mem (by simp [A]) (by simp [A]))

/-- Every finitely generated subgroup of a group is countable. -/
private lemma countable_closure_finset {G : Type u} [Group G] (S : Finset G) :
    Countable (Subgroup.closure (S : Set G)) := by
  classical
  let φ : FreeGroup S →* Subgroup.closure (S : Set G) :=
    FreeGroup.lift fun s ↦ ⟨s.1, Subgroup.subset_closure s.2⟩
  have hsurj : Function.Surjective φ := by
    intro ⟨g, hg⟩
    have hmem : g ∈ (Subgroup.map (Subgroup.closure (S : Set G)).subtype φ.range) := by
      have hle : Subgroup.closure (S : Set G) ≤
          Subgroup.map (Subgroup.closure (S : Set G)).subtype φ.range := by
        rw [Subgroup.closure_le]
        intro s hs
        refine ⟨⟨s, Subgroup.subset_closure hs⟩, ?_, rfl⟩
        exact ⟨FreeGroup.of ⟨s, hs⟩, by simp [φ]⟩
      exact hle hg
    rcases hmem with ⟨⟨x, hx⟩, ⟨w, hw⟩, hxeq⟩
    dsimp only [Subgroup.coe_subtype] at hxeq
    subst hxeq
    exact ⟨w, hw⟩
  have hcnt : Countable (FreeGroup S) := by
    have hq : Function.Surjective (FreeGroup.mk : List (S × Bool) → FreeGroup S) :=
      Quot.exists_rep
    exact hq.countable
  exact hsurj.countable

/-- A countable type with a strict total order admits a strictly monotone positive real function. -/
private lemma exists_pos_strictMono_of_countable {H : Type*} [Countable H]
    (lt : H → H → Prop)
    (hirr : ∀ x, ¬ lt x x)
    (htrans : ∀ x y z, lt x y → lt y z → lt x z) :
    ∃ f : H → ℝ, (∀ x, 0 < f x) ∧ ∀ x y, lt x y → f x < f y := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat H
  let w : H → ℝ := fun y ↦ ((1 / 2 : ℝ) ^ (e y + 1))
  have hw_pos : ∀ y, 0 < w y := fun y ↦ by positivity
  have hw_sum : Summable w := by
    have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
      have h0 : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      exact (summable_nat_add_iff 1).mpr h0
    exact hgeom.comp_injective he
  let f : H → ℝ := fun x ↦ 1 + ∑' y : H, if lt y x then w y else 0
  have hsumm : ∀ x : H, Summable (fun y : H ↦ if lt y x then w y else 0) := fun x ↦
    Summable.of_nonneg_of_le (fun y ↦ by split_ifs <;> [exact (hw_pos y).le; exact le_rfl])
      (fun y ↦ by split_ifs <;> [exact le_rfl; exact (hw_pos y).le]) hw_sum
  refine ⟨f, fun x ↦ ?_, fun x z hxz ↦ ?_⟩
  · have hnn : 0 ≤ ∑' y : H, if lt y x then w y else 0 :=
      tsum_nonneg fun y ↦ by split_ifs <;> [exact (hw_pos y).le; exact le_rfl]
    dsimp only [f]
    linarith
  · dsimp only [f]
    suffices hlt : (∑' y : H, if lt y x then w y else 0) <
        ∑' y : H, if lt y z then w y else 0 by linarith
    refine (hsumm x).tsum_lt_tsum (i := x) (fun y ↦ ?_) ?_ (hsumm z)
    · by_cases hyx : lt y x
      · simp only [hyx, htrans y x z hyx hxz, ↓reduceIte, le_rfl]
      · simp only [hyx, ↓reduceIte]
        split_ifs
        · exact (hw_pos y).le
        · exact le_rfl
    · simp only [hirr x, hxz, ↓reduceIte]
      exact hw_pos x

/-- Every diffuse group `G : Type u` admits a depth-`0` peak-free separating pairing on a carrier
in `Type u`. -/
private lemma hasPairingDepth_zero_of_diffuse (G : Type u) [Group G] [Collision.Diffuse G] :
    HasPairingDepth G 0 := by
  classical
  have h2 : NoOrderTwo G := noOrderTwo_of_isMulTorsionFree
  -- For each finite subset `S`, choose a strictly order-preserving positive real function on
  -- the countable diffuse subgroup `H_S = Subgroup.closure S`.
  let H (S : Finset G) : Subgroup G := Subgroup.closure (S : Set G)
  have hdata : ∀ S : Finset G, ∃ (lt : H S → H S → Prop) (f : H S → ℝ),
      (∀ x y, x ≠ y → lt x y ∨ lt y x) ∧
      (∀ a h : H S, h ≠ 1 → ¬ (lt (h⁻¹ * a) a ∧ lt (h * a) a)) ∧
      (∀ x, 0 < f x) ∧ (∀ x y, lt x y → f x < f y) := by
    intro S
    have _ : Countable (H S) := countable_closure_finset S
    obtain ⟨lt, hirr, htrans, htri, hext⟩ := exists_extremal_order (H := H S)
    obtain ⟨f, hpos, hmono⟩ := exists_pos_strictMono_of_countable lt hirr htrans
    exact ⟨lt, f, htri, hext, hpos, hmono⟩
  let ltS (S : Finset G) := (hdata S).choose
  let fS (S : Finset G) := (hdata S).choose_spec.choose
  have htriS (S : Finset G) : ∀ x y : H S, x ≠ y → ltS S x y ∨ ltS S y x :=
    (hdata S).choose_spec.choose_spec.1
  have hextS (S : Finset G) : ∀ a h : H S, h ≠ 1 → ¬ (ltS S (h⁻¹ * a) a ∧ ltS S (h * a) a) :=
    (hdata S).choose_spec.choose_spec.2.1
  have hposS (S : Finset G) : ∀ x : H S, 0 < fS S x :=
    (hdata S).choose_spec.choose_spec.2.2.1
  have hmonoS (S : Finset G) : ∀ x y : H S, ltS S x y → fS S x < fS S y :=
    (hdata S).choose_spec.choose_spec.2.2.2
  let Z : Type u := Finset G × G
  let ω : Z → Z → ℂ := fun p q ↦
    if hEq : p.1 = q.1 then
      if hmem : p.2⁻¹ * q.2 ∈ H p.1 then ((fS p.1 ⟨p.2⁻¹ * q.2, hmem⟩ : ℝ) : ℂ) else 0
    else 0
  let P : SeparatingPairing G Z :=
    { act := fun g z ↦ (z.1, g * z.2)
      act_one := fun ⟨S, x⟩ ↦ by simp
      act_mul := fun g h ⟨S, x⟩ ↦ by simp [mul_assoc]
      ω := ω
      ω_inv := fun g ⟨S, x⟩ ⟨T, y⟩ ↦ by
        simp only [ω, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      separates := fun S ↦ by
        refine ⟨(S, 1), (S, 1), fun g hg h hh hne ↦ ?_⟩
        have hgH : (1 : G)⁻¹ * (g * 1) ∈ H S := by
          simpa using Subgroup.subset_closure (show g ∈ (S : Set G) from hg)
        have hhH : (1 : G)⁻¹ * (h * 1) ∈ H S := by
          simpa using Subgroup.subset_closure (show h ∈ (S : Set G) from hh)
        change ω (S, 1) (S, g * 1) ≠ ω (S, 1) (S, h * 1)
        simp only [ω, ↓reduceDIte, hgH, hhH]
        intro heq
        have hfeq : fS S ⟨(1 : G)⁻¹ * (g * 1), hgH⟩ = fS S ⟨(1 : G)⁻¹ * (h * 1), hhH⟩ :=
          Complex.ofReal_injective heq
        have hne' : (⟨(1 : G)⁻¹ * (g * 1), hgH⟩ : H S) ≠ ⟨(1 : G)⁻¹ * (h * 1), hhH⟩ := by
          intro hsub
          apply hne
          simpa using congrArg Subtype.val hsub
        rcases htriS S _ _ hne' with hlt | hlt
        · exact (hmonoS S _ _ hlt).ne hfeq
        · exact (hmonoS S _ _ hlt).ne' hfeq }
  refine ⟨h2, Z, P, (isDepthPeakFree_zero_iff_no_badTriple P).mpr ?_⟩
  rintro g ⟨S, x⟩ ⟨T, y⟩ hbad
  obtain ⟨hg, hnz, hcross, hle1, hle2⟩ := hbad
  have hST : S = T := by
    by_contra hne
    exact hnz (by simp [P, ω, hne])
  subst hST
  have ha_mem : x⁻¹ * y ∈ H S := by
    by_contra hnot
    exact hnz (by simp [P, ω, hnot])
  set a : G := x⁻¹ * y
  set h : G := x⁻¹ * g * x
  have hh_ne : h ≠ 1 := by
    intro h1
    apply hg
    have h2' : x⁻¹ * g = x⁻¹ := by
      have := congrArg (· * x⁻¹) h1
      simpa [h, mul_assoc] using this
    exact mul_left_cancel (h2'.trans (mul_one x⁻¹).symm)
  have hleft_eq : (g * x)⁻¹ * y = h⁻¹ * a := by
    simp [h, a, mul_assoc]
  have hright_eq : x⁻¹ * (g * y) = h * a := by
    simp [h, a, mul_assoc]
  have hiff : h⁻¹ * a ∈ H S ↔ h * a ∈ H S := by
    constructor
    · intro h1
      have hhi : h⁻¹ ∈ H S := by
        simpa [mul_assoc] using (H S).mul_mem h1 ((H S).inv_mem ha_mem)
      exact (H S).mul_mem (by simpa using (H S).inv_mem hhi) ha_mem
    · intro h2'
      have hh' : h ∈ H S := by
        simpa [mul_assoc] using (H S).mul_mem h2' ((H S).inv_mem ha_mem)
      exact (H S).mul_mem ((H S).inv_mem hh') ha_mem
  by_cases hb1 : h⁻¹ * a ∈ H S
  · have hb2 : h * a ∈ H S := hiff.mp hb1
    have hh_mem : h ∈ H S := by
      simpa [mul_assoc] using (H S).mul_mem hb2 ((H S).inv_mem ha_mem)
    let aH : H S := ⟨a, ha_mem⟩
    let hH : H S := ⟨h, hh_mem⟩
    have hhH_ne : hH ≠ 1 := fun h1 ↦ hh_ne (congrArg Subtype.val h1)
    have hnorm_eq : ∀ u : H S, ‖((fS S u : ℝ) : ℂ)‖ = fS S u := fun u ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (hposS S u).le]
    have hle1' : fS S (hH⁻¹ * aH) ≤ fS S aH := by
      have hval1 : P.ω (P.act g (S, x)) (S, y) = ((fS S (hH⁻¹ * aH) : ℝ) : ℂ) := by
        change ω (S, g * x) (S, y) = _
        have hmem1 : (g * x)⁻¹ * y ∈ H S := hleft_eq.symm ▸ hb1
        simp only [ω, ↓reduceDIte, hmem1]
        congr 2
        exact Subtype.ext hleft_eq
      have hval0 : P.ω (S, x) (S, y) = ((fS S aH : ℝ) : ℂ) := by
        change ω (S, x) (S, y) = _
        have hmem0 : x⁻¹ * y ∈ H S := ha_mem
        simp only [ω, ↓reduceDIte, hmem0]
        rfl
      rw [hval1, hval0, hnorm_eq, hnorm_eq] at hle1
      exact hle1
    have hle2' : fS S (hH * aH) ≤ fS S aH := by
      have hval2 : P.ω (S, x) (P.act g (S, y)) = ((fS S (hH * aH) : ℝ) : ℂ) := by
        change ω (S, x) (S, g * y) = _
        have hmem2 : x⁻¹ * (g * y) ∈ H S := hright_eq.symm ▸ hb2
        simp only [ω, ↓reduceDIte, hmem2]
        congr 2
        exact Subtype.ext hright_eq
      have hval0 : P.ω (S, x) (S, y) = ((fS S aH : ℝ) : ℂ) := by
        change ω (S, x) (S, y) = _
        have hmem0 : x⁻¹ * y ∈ H S := ha_mem
        simp only [ω, ↓reduceDIte, hmem0]
        rfl
      rw [hval2, hval0, hnorm_eq, hnorm_eq] at hle2
      exact hle2
    have hlt1 : ltS S (hH⁻¹ * aH) aH := by
      have hne1 : hH⁻¹ * aH ≠ aH := fun heq ↦
        hhH_ne (inv_eq_one.mp (mul_right_cancel (heq.trans (one_mul aH).symm)))
      rcases htriS S _ _ hne1 with hlt | hgt
      · exact hlt
      · exact ((hmonoS S _ _ hgt).not_ge hle1').elim
    have hlt2 : ltS S (hH * aH) aH := by
      have hne2 : hH * aH ≠ aH := fun heq ↦
        hhH_ne (mul_right_cancel (heq.trans (one_mul aH).symm))
      rcases htriS S _ _ hne2 with hlt | hgt
      · exact hlt
      · exact ((hmonoS S _ _ hgt).not_ge hle2').elim
    exact hextS S aH hH hhH_ne ⟨hlt1, hlt2⟩
  · have hb2 : h * a ∉ H S := fun h2' ↦ hb1 (hiff.mpr h2')
    apply hcross
    have h1 : P.ω (P.act g (S, x)) (S, y) = 0 := by
      change ω (S, g * x) (S, y) = 0
      have hnot1 : (g * x)⁻¹ * y ∉ H S := by rw [hleft_eq]; exact hb1
      dsimp only [ω]
      simp only [↓reduceDIte, hnot1]
    have h2' : P.ω (S, x) (P.act g (S, y)) = 0 := by
      change ω (S, x) (S, g * y) = 0
      have hnot2 : x⁻¹ * (g * y) ∉ H S := by rw [hright_eq]; exact hb2
      dsimp only [ω]
      simp only [↓reduceDIte, hnot2]
    rw [h1, h2']

end DiffusePairing

/-- **Theorem 2 (Exact depth-0 characterization)**: for every group `G` (of arbitrary cardinality),
`pairingDepth G = 0` holds if and only if `G` is diffuse (and equivalently `HasPairingDepth G 0`).
-/
theorem pairingDepth_eq_zero_iff_diffuse (G : Type u) [Group G] :
    (pairingDepth G = 0 ↔ Collision.Diffuse G) ∧
    (HasPairingDepth G 0 ↔ Collision.Diffuse G) := by
  have hhas : HasPairingDepth G 0 ↔ Collision.Diffuse G := by
    constructor
    · rintro ⟨h2, Z, P, h0⟩
      exact UPMech.Game.diffuse_of_depthZero_peakFree P h2 h0
    · intro hdiff
      have _ := hdiff
      exact hasPairingDepth_zero_of_diffuse G
  have hdepth : pairingDepth G = 0 ↔ HasPairingDepth G 0 := by
    rw [← le_zero_iff]
    exact pairingDepth_le_coe_iff 0
  exact ⟨hdepth.trans hhas, hhas⟩

/-! ### Theorems 3, 4, and 5: Soundness, monotonicity, and isomorphism invariance -/

/-- **Theorem 3 (Unique-product soundness)**: every group of finite intrinsic certification depth
has the unique product property (`UniqueProds`). -/
theorem uniqueProds_of_pairingDepth_lt_top {G : Type u} [Group G]
    (hfin : pairingDepth G < ⊤) : UniqueProds G := by
  obtain ⟨k, h2, Z, P, hk⟩ := pairingDepth_lt_top_iff.mp hfin
  exact UPMech.Game.uniqueProds_of_peakFree P h2
    (UPMech.Hierarchy.peakFree_of_depthPeakFree P k hk)

/-- **Theorem 5 (Monotonicity under injective homomorphisms and subgroups)**: intrinsic
certification depth does not increase along injective homomorphisms or when passing to subgroups.
-/
theorem pairingDepth_le_of_injective {G : Type u} {H : Type v} [Group G] [Group H]
    (f : H →* G) (hf : Function.Injective f) :
    pairingDepth H ≤ pairingDepth G := by
  refine le_iInf fun k ↦ le_iInf fun ⟨h2, Z, P, hk⟩ ↦ ?_
  have h2H : NoOrderTwo H := noOrderTwo_of_injective f hf h2
  have hkH : IsDepthPeakFree (P.pullback f hf) k := isDepthPeakFree_pullback P f hf hk
  exact (hasPairingDepth_of_any_universe (P.pullback f hf) h2H hkH).2

/-- **Theorem 4 (Isomorphism invariance across universes)**: isomorphic groups have identical
intrinsic certification depth. -/
theorem pairingDepth_congr {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) : pairingDepth G = pairingDepth H :=
  le_antisymm
    (pairingDepth_le_of_injective e.toMonoidHom e.injective)
    (pairingDepth_le_of_injective e.symm.toMonoidHom e.symm.injective)

/-! ### Theorem 6: Direct-product stability with `ℤ` -/

section ProdInt

/-- Radial compression `ψ : ℂ → ℂ` mapping `ℂ` injectively into the open annulus `{1 ≤ ‖w‖ < 2}`
while strictly preserving the norm ordering (`‖ψ u‖ ≤ ‖ψ v‖ ↔ ‖u‖ ≤ ‖v‖`). -/
private noncomputable def compressC (z : ℂ) : ℂ :=
  if z = 0 then 1
  else (((1 + ‖z‖ / (1 + ‖z‖)) / ‖z‖ : ℝ) : ℂ) * z

private lemma norm_compressC (z : ℂ) :
    ‖compressC z‖ = 1 + ‖z‖ / (1 + ‖z‖) := by
  by_cases hz : z = 0
  · simp [compressC, hz]
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hcoeff : 0 ≤ (1 + ‖z‖ / (1 + ‖z‖)) / ‖z‖ := by positivity
    dsimp only [compressC]
    rw [ite_eq_right fun h ↦ (hz h).elim, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcoeff,
      div_mul_cancel₀ _ hpos.ne']

private lemma one_le_norm_compressC (z : ℂ) : 1 ≤ ‖compressC z‖ := by
  rw [norm_compressC]
  have : 0 ≤ ‖z‖ / (1 + ‖z‖) := by positivity
  linarith

private lemma norm_compressC_lt_two (z : ℂ) : ‖compressC z‖ < 2 := by
  rw [norm_compressC]
  have h1 : 0 < 1 + ‖z‖ := by positivity
  have h2 : ‖z‖ / (1 + ‖z‖) < 1 := (div_lt_one h1).mpr (by linarith)
  linarith

private lemma norm_compressC_le_iff (u v : ℂ) :
    ‖compressC u‖ ≤ ‖compressC v‖ ↔ ‖u‖ ≤ ‖v‖ := by
  rw [norm_compressC, norm_compressC]
  have hu : 0 < 1 + ‖u‖ := by positivity
  have hv : 0 < 1 + ‖v‖ := by positivity
  constructor
  · intro h
    have h1 : ‖u‖ / (1 + ‖u‖) ≤ ‖v‖ / (1 + ‖v‖) := by linarith
    rw [div_le_div_iff₀ hu hv] at h1
    nlinarith
  · intro h
    have h1 : ‖u‖ / (1 + ‖u‖) ≤ ‖v‖ / (1 + ‖v‖) := by
      rw [div_le_div_iff₀ hu hv]
      nlinarith
    linarith

private lemma norm_compressC_lt_iff (u v : ℂ) :
    ‖compressC u‖ < ‖compressC v‖ ↔ ‖u‖ < ‖v‖ := by
  rw [← not_le, ← not_le, norm_compressC_le_iff]

private lemma compressC_injective : Function.Injective compressC := by
  intro u v huv
  have hnorm_eq : ‖u‖ = ‖v‖ := le_antisymm
    ((norm_compressC_le_iff u v).mp (by rw [huv]))
    ((norm_compressC_le_iff v u).mp (by rw [huv]))
  by_cases hu : u = 0
  · subst hu
    rw [norm_zero] at hnorm_eq
    exact (norm_eq_zero.mp hnorm_eq.symm).symm
  · have hv : v ≠ 0 := fun hv0 ↦ hu (norm_eq_zero.mp (hnorm_eq.trans (by rw [hv0, norm_zero])))
    dsimp only [compressC] at huv
    rw [ite_eq_right (fun h ↦ (hu h).elim), ite_eq_right (fun h ↦ (hv h).elim), hnorm_eq] at huv
    have hcoeff_ne : (((1 + ‖v‖ / (1 + ‖v‖)) / ‖v‖ : ℝ) : ℂ) ≠ 0 := by
      apply Complex.ofReal_ne_zero.mpr
      have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      positivity
    exact mul_left_cancel₀ hcoeff_ne huv

/-- Helper weight `2 ^ (d.natAbs ^ 2)` on `ℤ`. -/
private noncomputable def zWeight (d : ℤ) : ℝ :=
  (2 : ℝ) ^ (d.natAbs ^ 2)

private lemma zWeight_pos (d : ℤ) : 0 < zWeight d := by
  dsimp only [zWeight]; positivity

private lemma zWeight_step_contradiction {d c : ℤ} (hc : c ≠ 0) {u v w : ℂ}
    (h1 : zWeight (d + c) * ‖compressC u‖ ≤ zWeight d * ‖compressC w‖)
    (h2 : zWeight (d - c) * ‖compressC v‖ ≤ zWeight d * ‖compressC w‖) : False := by
  have hsum : (d + c).natAbs ^ 2 + (d - c).natAbs ^ 2 = 2 * d.natAbs ^ 2 + 2 * c.natAbs ^ 2 := by
    zify
    rw [sq_abs, sq_abs, sq_abs, sq_abs]
    ring
  have hc_pos : 1 ≤ c.natAbs ^ 2 := by
    have : 1 ≤ c.natAbs := Int.natAbs_pos.mpr hc
    nlinarith
  have hmax : d.natAbs ^ 2 + 1 ≤ (d + c).natAbs ^ 2 ∨ d.natAbs ^ 2 + 1 ≤ (d - c).natAbs ^ 2 := by
    omega
  have hw_lt : ‖compressC w‖ < 2 := norm_compressC_lt_two w
  rcases hmax with hge | hge
  · have hpow : 2 * zWeight d ≤ zWeight (d + c) := by
      dsimp only [zWeight]
      calc 2 * (2 : ℝ) ^ (d.natAbs ^ 2) = (2 : ℝ) ^ (d.natAbs ^ 2 + 1) := (pow_succ' 2 _).symm
        _ ≤ (2 : ℝ) ^ ((d + c).natAbs ^ 2) :=
            pow_le_pow_right₀ (by norm_num) hge
    have hu1 : 1 ≤ ‖compressC u‖ := one_le_norm_compressC u
    have hposd : 0 < zWeight d := zWeight_pos d
    nlinarith
  · have hpow : 2 * zWeight d ≤ zWeight (d - c) := by
      dsimp only [zWeight]
      calc 2 * (2 : ℝ) ^ (d.natAbs ^ 2) = (2 : ℝ) ^ (d.natAbs ^ 2 + 1) := (pow_succ' 2 _).symm
        _ ≤ (2 : ℝ) ^ ((d - c).natAbs ^ 2) :=
            pow_le_pow_right₀ (by norm_num) hge
    have hv1 : 1 ≤ ‖compressC v‖ := one_le_norm_compressC v
    have hposd : 0 < zWeight d := zWeight_pos d
    nlinarith

private lemma hasPairingDepth_prod_int {G : Type u} [Group G] {k : ℕ}
    (hk : HasPairingDepth G k) : HasPairingDepth (G × Multiplicative ℤ) k := by
  let _ : DecidableEq G := Classical.decEq G
  let _ : DecidableEq (G × Multiplicative ℤ) := Classical.decEq (G × Multiplicative ℤ)
  obtain ⟨h2G, Z, P, hpf⟩ := hk
  have h2 : NoOrderTwo (G × Multiplicative ℤ) := by
    rintro ⟨g, a⟩ hsq
    have hg : g * g = 1 := congrArg Prod.fst hsq
    have ha : a.toAdd + a.toAdd = 0 := by
      have := congrArg (fun x : G × Multiplicative ℤ ↦ x.2.toAdd) hsq
      simpa using this
    exact Prod.ext (h2G g hg) (Multiplicative.toAdd.injective (by
      change a.toAdd = 0
      omega))
  let P' : SeparatingPairing (G × Multiplicative ℤ) (Z × ℤ) :=
    { act := fun ga zn ↦ (P.act ga.1 zn.1, ga.2.toAdd + zn.2)
      act_one := fun ⟨z, n⟩ ↦ by simp [P.act_one]
      act_mul := fun ⟨g₁, a₁⟩ ⟨g₂, a₂⟩ ⟨z, n⟩ ↦ by
        simp [P.act_mul, add_assoc]
      ω := fun u v ↦ ((zWeight (u.2 - v.2) : ℝ) : ℂ) * compressC (P.ω u.1 v.1)
      ω_inv := fun ⟨g, a⟩ ⟨u, n⟩ ⟨v, m⟩ ↦ by
        simp only [P.ω_inv]
        have : a.toAdd + n - (a.toAdd + m) = n - m := by omega
        rw [this]
      separates := fun S ↦ by
        obtain ⟨pG, qG, hsepG⟩ := P.separates (S.image Prod.fst)
        let M : ℤ := S.sup (fun x ↦ x.2.toAdd.natAbs) + 1
        refine ⟨(pG, 0), (qG, M), fun x hx y hy hne ↦ ?_⟩
        intro heq
        have hpos_x : 0 < x.2.toAdd + M := by
          have hle : x.2.toAdd.natAbs ≤ S.sup (fun z ↦ z.2.toAdd.natAbs) :=
            le_sup (f := fun z : G × Multiplicative ℤ ↦ z.2.toAdd.natAbs) hx
          dsimp only [M]; omega
        have hpos_y : 0 < y.2.toAdd + M := by
          have hle : y.2.toAdd.natAbs ≤ S.sup (fun z ↦ z.2.toAdd.natAbs) :=
            le_sup (f := fun z : G × Multiplicative ℤ ↦ z.2.toAdd.natAbs) hy
          dsimp only [M]; omega
        by_cases h2eq : x.2 = y.2
        · have h1ne : x.1 ≠ y.1 := fun h1 ↦ hne (Prod.ext h1 h2eq)
          dsimp only at heq
          rw [h2eq] at heq
          have hwne : ((zWeight (0 - (y.2.toAdd + M)) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (zWeight_pos _).ne'
          have hceq := compressC_injective (mul_left_cancel₀ hwne heq)
          exact hsepG x.1 (mem_image_of_mem _ hx) y.1 (mem_image_of_mem _ hy) h1ne hceq
        · have hadd_ne : x.2.toAdd ≠ y.2.toAdd := fun h ↦ h2eq (Multiplicative.toAdd.injective h)
          have hnorm := congrArg norm heq
          dsimp only at hnorm
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (zWeight_pos _).le, Real.norm_of_nonneg (zWeight_pos _).le] at hnorm
          have hdx : (0 - (x.2.toAdd + M)).natAbs = (x.2.toAdd + M).natAbs := by
            rw [zero_sub, Int.natAbs_neg]
          have hdy : (0 - (y.2.toAdd + M)).natAbs = (y.2.toAdd + M).natAbs := by
            rw [zero_sub, Int.natAbs_neg]
          have hne_nat : (x.2.toAdd + M).natAbs ≠ (y.2.toAdd + M).natAbs := by
            intro hnat; omega
          rcases lt_or_gt_of_ne hne_nat with hlt | hgt
          · have hsq : (0 - (x.2.toAdd + M)).natAbs ^ 2 + 1 ≤
                (0 - (y.2.toAdd + M)).natAbs ^ 2 := by
              rw [hdx, hdy]
              exact Nat.succ_le_of_lt (Nat.pow_lt_pow_left hlt (by norm_num))
            have hpow : 2 * zWeight (0 - (x.2.toAdd + M)) ≤ zWeight (0 - (y.2.toAdd + M)) := by
              dsimp only [zWeight]
              calc 2 * (2 : ℝ) ^ ((0 - (x.2.toAdd + M)).natAbs ^ 2)
                  = (2 : ℝ) ^ ((0 - (x.2.toAdd + M)).natAbs ^ 2 + 1) := (pow_succ' 2 _).symm
                _ ≤ (2 : ℝ) ^ ((0 - (y.2.toAdd + M)).natAbs ^ 2) :=
                    pow_le_pow_right₀ (by norm_num) hsq
            nlinarith [zWeight_pos (0 - (x.2.toAdd + M)),
              norm_compressC_lt_two (P.ω pG (P.act x.1 qG)),
              one_le_norm_compressC (P.ω pG (P.act y.1 qG))]
          · have hsq : (0 - (y.2.toAdd + M)).natAbs ^ 2 + 1 ≤
                (0 - (x.2.toAdd + M)).natAbs ^ 2 := by
              rw [hdx, hdy]
              exact Nat.succ_le_of_lt (Nat.pow_lt_pow_left hgt (by norm_num))
            have hpow : 2 * zWeight (0 - (y.2.toAdd + M)) ≤ zWeight (0 - (x.2.toAdd + M)) := by
              dsimp only [zWeight]
              calc 2 * (2 : ℝ) ^ ((0 - (y.2.toAdd + M)).natAbs ^ 2)
                  = (2 : ℝ) ^ ((0 - (y.2.toAdd + M)).natAbs ^ 2 + 1) := (pow_succ' 2 _).symm
                _ ≤ (2 : ℝ) ^ ((0 - (x.2.toAdd + M)).natAbs ^ 2) :=
                    pow_le_pow_right₀ (by norm_num) hsq
            nlinarith [zWeight_pos (0 - (y.2.toAdd + M)),
              norm_compressC_lt_two (P.ω pG (P.act y.1 qG)),
              one_le_norm_compressC (P.ω pG (P.act x.1 qG))] }
  have hnorm_P' : ∀ (u v : Z) (n m : ℤ),
      ‖P'.ω (u, n) (v, m)‖ = zWeight (n - m) * ‖compressC (P.ω u v)‖ := fun u v n m ↦ by
    change ‖((zWeight (n - m) : ℝ) : ℂ) * compressC (P.ω u v)‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zWeight_pos _).le]
  -- Lift `PeakClosedDepth P p q l S T` to `P'` along `g ↦ (g, 1)`.
  have hlift : ∀ {p q : Z} {n m : ℤ} {l : ℕ} {S T : Finset G},
      PeakClosedDepth P p q l S T →
      PeakClosedDepth P' (p, n) (q, m) l
        (S.image fun x ↦ (x, (1 : Multiplicative ℤ)))
        (T.image fun y ↦ (y, (1 : Multiplicative ℤ))) := by
    intro p q n m l S T hclosed
    induction hclosed with
    | prune x y hx hy hgt =>
      refine PeakClosedDepth.prune (x, 1) (y, 1)
        (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) ?_
      change ‖P'.ω (p, n) (q, m)‖ < ‖P'.ω (P.act x p, 0 + n) (P.act y q, 0 + m)‖
      rw [zero_add, zero_add, hnorm_P', hnorm_P']
      exact mul_lt_mul_of_pos_left ((norm_compressC_lt_iff _ _).mpr hgt) (zWeight_pos _)
    | @branch l' S' T' x y hx hy _ ih =>
      refine PeakClosedDepth.branch (x, 1) (y, 1)
        (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) ?_
      rintro ⟨h, b⟩ hhb ht hs
      have hb0 : b.toAdd = 0 := by
        by_contra hbne
        have ht1 := ht (y, 1) (mem_image_of_mem _ hy)
        have hs1 := hs (x, 1) (mem_image_of_mem _ hx)
        change ‖P'.ω (P.act (h * x) p, (b * 1).toAdd + n) (P.act y q, 0 + m)‖ ≤
            ‖P'.ω (p, n) (q, m)‖ at ht1
        change ‖P'.ω (P.act x p, 0 + n) (P.act (h * y) q, (b * 1).toAdd + m)‖ ≤
            ‖P'.ω (p, n) (q, m)‖ at hs1
        rw [mul_one, zero_add, hnorm_P', hnorm_P'] at ht1 hs1
        have h1' : b.toAdd + n - m = (n - m) + b.toAdd := by omega
        have h2' : n - (b.toAdd + m) = (n - m) - b.toAdd := by omega
        rw [h1'] at ht1
        rw [h2'] at hs1
        exact zWeight_step_contradiction hbne ht1 hs1
      have hb1 : b = 1 := Multiplicative.toAdd.injective hb0
      subst hb1
      have hh : h ≠ 1 := fun h1 ↦ hhb (Prod.ext h1 rfl)
      have ht' : ∀ t ∈ T', ‖P.ω (P.act (h * x) p) (P.act t q)‖ ≤ ‖P.ω p q‖ := by
        intro t htm
        have h1 := ht (t, 1) (mem_image_of_mem _ htm)
        change ‖P'.ω (P.act (h * x) p, 0 + n) (P.act t q, 0 + m)‖ ≤ ‖P'.ω (p, n) (q, m)‖ at h1
        rw [zero_add, zero_add, hnorm_P', hnorm_P'] at h1
        exact (norm_compressC_le_iff _ _).mp (le_of_mul_le_mul_left h1 (zWeight_pos _))
      have hs' : ∀ s ∈ S', ‖P.ω (P.act s p) (P.act (h * y) q)‖ ≤ ‖P.ω p q‖ := by
        intro s hsm
        have h1 := hs (s, 1) (mem_image_of_mem _ hsm)
        change ‖P'.ω (P.act s p, 0 + n) (P.act (h * y) q, 0 + m)‖ ≤ ‖P'.ω (p, n) (q, m)‖ at h1
        rw [zero_add, zero_add, hnorm_P', hnorm_P'] at h1
        exact (norm_compressC_le_iff _ _).mp (le_of_mul_le_mul_left h1 (zWeight_pos _))
      have himgS : insert ((h, (1 : Multiplicative ℤ)) * (x, 1))
          (S'.image fun u ↦ (u, (1 : Multiplicative ℤ))) =
          (insert (h * x) S').image fun u ↦ (u, (1 : Multiplicative ℤ)) := by
        simp [image_insert]
      have himgT : insert ((h, (1 : Multiplicative ℤ)) * (y, 1))
          (T'.image fun u ↦ (u, (1 : Multiplicative ℤ))) =
          (insert (h * y) T').image fun u ↦ (u, (1 : Multiplicative ℤ)) := by
        simp [image_insert]
      rw [himgS, himgT]
      exact ih h hh ht' hs'
  have hpf' : IsDepthPeakFree P' k := by
    rintro ⟨g, a⟩ ⟨p, n⟩ ⟨q, m⟩ hbad
    obtain ⟨hga, _, hcross, hle1, hle2⟩ := hbad
    have ha0 : a.toAdd = 0 := by
      by_contra hane
      have h1 := hle1
      have h2' := hle2
      change ‖P'.ω (P.act g p, a.toAdd + n) (q, m)‖ ≤ ‖P'.ω (p, n) (q, m)‖ at h1
      change ‖P'.ω (p, n) (P.act g q, a.toAdd + m)‖ ≤ ‖P'.ω (p, n) (q, m)‖ at h2'
      rw [hnorm_P', hnorm_P'] at h1 h2'
      have e1 : a.toAdd + n - m = (n - m) + a.toAdd := by omega
      have e2 : n - (a.toAdd + m) = (n - m) - a.toAdd := by omega
      rw [e1] at h1
      rw [e2] at h2'
      exact zWeight_step_contradiction hane h1 h2'
    have ha1 : a = 1 := Multiplicative.toAdd.injective ha0
    subst ha1
    have hg : g ≠ 1 := fun h1 ↦ hga (Prod.ext h1 rfl)
    have hle1G : ‖P.ω (P.act g p) q‖ ≤ ‖P.ω p q‖ := by
      change ‖P'.ω (P.act g p, 0 + n) (q, m)‖ ≤ ‖P'.ω (p, n) (q, m)‖ at hle1
      rw [zero_add, hnorm_P', hnorm_P'] at hle1
      exact (norm_compressC_le_iff _ _).mp (le_of_mul_le_mul_left hle1 (zWeight_pos _))
    have hle2G : ‖P.ω p (P.act g q)‖ ≤ ‖P.ω p q‖ := by
      change ‖P'.ω (p, n) (P.act g q, 0 + m)‖ ≤ ‖P'.ω (p, n) (q, m)‖ at hle2
      rw [zero_add, hnorm_P', hnorm_P'] at hle2
      exact (norm_compressC_le_iff _ _).mp (le_of_mul_le_mul_left hle2 (zWeight_pos _))
    have hcrossG : P.ω (P.act g p) q ≠ P.ω p (P.act g q) := by
      intro heq
      apply hcross
      change ((zWeight (0 + n - m) : ℝ) : ℂ) * compressC (P.ω (P.act g p) q) =
        ((zWeight (n - (0 + m)) : ℝ) : ℂ) * compressC (P.ω p (P.act g q))
      rw [zero_add, zero_add, heq]
    have hnzG : P.ω p q ≠ 0 := by
      intro h0
      rw [h0, norm_zero, norm_le_zero_iff] at hle1G hle2G
      exact hcrossG (hle1G.trans hle2G.symm)
    have hbadG : IsBadTriple P g p q := ⟨hg, hnzG, hcrossG, hle1G, hle2G⟩
    have hclosed := hlift (n := n) (m := m) (hpf g p q hbadG)
    have himg : (({1, g} : Finset G).image fun x ↦ (x, (1 : Multiplicative ℤ))) =
        ({1, (g, (1 : Multiplicative ℤ))} : Finset (G × Multiplicative ℤ)) := by
      ext ⟨a, b⟩
      simp [Prod.ext_iff]
    rwa [himg] at hclosed
  exact (hasPairingDepth_of_any_universe P' h2 hpf').1

end ProdInt

/-- **Theorem 6 (Direct-product stability with `ℤ`)**: taking the direct product with
`Multiplicative ℤ` preserves intrinsic certification depth exactly. -/
theorem pairingDepth_prod_int (G : Type u) [Group G] :
    pairingDepth (G × Multiplicative ℤ) = pairingDepth G := by
  apply le_antisymm
  · refine le_iInf fun k ↦ le_iInf fun hk ↦ ?_
    exact (pairingDepth_le_coe_iff k).mpr (hasPairingDepth_prod_int hk)
  · exact pairingDepth_le_of_injective (MonoidHom.inl G (Multiplicative ℤ))
      (fun _ _ h ↦ congrArg Prod.fst h)

end DepthInv.Basic
