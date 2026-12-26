module

public import Order.HigherRank.H0Units.OreGraded
public import Order.HigherRank.H0Units.QLevel
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Weighted Ore-extension filtration on `k[Q_t]` and zero-divisor freedom in characteristic `2`

Proves `h0Padic_noZeroDivisors_char2_proved` and `h0_noZeroDivisors_char2_proved`:
for every field `k` of characteristic `2`, `k[H0Padic]` and `k[H₀]` have no zero divisors.
-/

@[expose] public section

namespace H0Units.WeightedFiltration

open MonoidAlgebra MvPolynomial Polynomial H0Units.OreGraded H0Units.QLevel

/-! ### 1. Characteristic-`2` helpers and nilpotency of the augmentation ideal -/

section Char2Helpers

variable {R : Type*} [Ring R] [CharP R 2]

lemma char2_add_self (x : R) : x + x = 0 := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  calc x + x = (2 : R) * x := by rw [two_mul]
    _ = 0 := by rw [h2, zero_mul]

lemma char2_neg_eq (x : R) : -x = x :=
  neg_eq_of_add_eq_zero_right (char2_add_self x)

lemma char2_sub_eq_add (x y : R) : x - y = x + y := by
  rw [sub_eq_add_neg, char2_neg_eq]

lemma char2_one_add_sq (x : R) : (1 + x) ^ 2 = 1 + x ^ 2 := by
  calc (1 + x) ^ 2 = 1 + (x + x) + x ^ 2 := by rw [sq]; noncomm_ring
    _ = 1 + x ^ 2 := by rw [char2_add_self, add_zero]

lemma char2_one_add_pow_two_pow (x : R) (m : ℕ) : (1 + x) ^ (2 ^ m) = 1 + x ^ (2 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_mul, ih, char2_one_add_sq, ← pow_mul, ← pow_succ]

lemma char2_sub_one_pow_two_pow (x : R) (m : ℕ) : (x - 1) ^ (2 ^ m) = x ^ (2 ^ m) - 1 := by
  have hx : x = 1 + (x - 1) := by abel
  conv_rhs => rw [hx, char2_one_add_pow_two_pow]
  abel

end Char2Helpers

/-- The group algebra `k[G]` over a field of characteristic `2` has characteristic `2`. -/
private instance charP_monoidAlgebra_two (k : Type*) [Field k] [CharP k 2]
    (G : Type*) [Monoid G] : CharP k[G] 2 := by
  refine ⟨fun n => ?_⟩
  constructor
  · intro h
    have h0 := congrArg (fun x : k[G] => x.coeff 1) h
    have hcast : ∀ m : ℕ, ((m : k[G]).coeff 1) = (m : k) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.cast_succ, Nat.cast_succ, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
        have h1 : ((1 : k[G]).coeff 1) = (1 : k) := by
          change (Finsupp.single (1 : G) (1 : k)) 1 = 1
          simp
        rw [h1]
    rw [hcast n, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0
    exact (CharP.cast_eq_zero_iff k 2 n).mp h0
  · intro h
    have h0 : (n : k) = 0 := (CharP.cast_eq_zero_iff k 2 n).mpr h
    rw [← map_natCast (algebraMap k k[G]), h0, map_zero]

section AugmentationNilpotent

variable (k : Type*) [Field k] [CharP k 2]

/-- Induction principle for `MonoidAlgebra k G` via `Finsupp.induction_linear`. -/
lemma monoidAlgebra_induction {G : Type*} [Group G]
    {p : MonoidAlgebra k G → Prop} (x : MonoidAlgebra k G)
    (h0 : p 0) (hadd : ∀ a b, p a → p b → p (a + b))
    (hsingle : ∀ (g : G) (c : k), p (MonoidAlgebra.single g c)) : p x := by
  rcases x with ⟨f⟩
  induction f using Finsupp.induction_linear with
  | zero => exact h0
  | add f₁ f₂ ih₁ ih₂ => exact hadd (MonoidAlgebra.ofCoeff f₁) (MonoidAlgebra.ofCoeff f₂) ih₁ ih₂
  | single g c => exact hsingle g c

/-- Augmentation homomorphism `k[G] →ₐ[k] k` sending every group element to `1`. -/
noncomputable def augMap (G : Type*) [Group G] : MonoidAlgebra k G →ₐ[k] k :=
  MonoidAlgebra.liftNCAlgHom (Algebra.ofId k k) (1 : G →* k) fun _ _ => Commute.all _ _

lemma augMap_single {G : Type*} [Group G] (g : G) (c : k) :
    augMap k G (MonoidAlgebra.single g c) = c := by
  simp [augMap]

/-- Augmentation ideal of `k[G]` as a `k`-submodule. -/
noncomputable def augSub (G : Type*) [Group G] : Submodule k (MonoidAlgebra k G) :=
  LinearMap.ker (augMap k G).toLinearMap

lemma single_sub_one_mem_augSub {G : Type*} [Group G] (g : G) :
    MonoidAlgebra.single g (1 : k) - 1 ∈ augSub k G := by
  change augMap k G (MonoidAlgebra.single g 1 - 1) = 0
  rw [map_sub, augMap_single, map_one, sub_self]

lemma augSub_mul_left {G : Type*} [Group G] (r x : MonoidAlgebra k G) (hx : x ∈ augSub k G) :
    r * x ∈ augSub k G := by
  change augMap k G (r * x) = 0
  rw [map_mul, show augMap k G x = 0 from hx, mul_zero]

/-- `n`-th power of the augmentation ideal `I(G)^n` as a `k`-submodule. -/
noncomputable def augPow (G : Type*) [Group G] : ℕ → Submodule k (MonoidAlgebra k G)
  | 0 => ⊤
  | n + 1 => Submodule.span k { z | ∃ x ∈ augSub k G, ∃ y ∈ augPow G n, z = x * y }

lemma augPow_map_le {G H : Type*} [Group G] [Group H] (f : G →* H) (n : ℕ) :
    (augPow k G n).map (MonoidAlgebra.mapDomainAlgHom k k f).toLinearMap ≤ augPow k H n := by
  induction n with
  | zero => exact le_top
  | succ n ih =>
    rw [Submodule.map_le_iff_le_comap, augPow, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change MonoidAlgebra.mapDomainAlgHom k k f (x * y) ∈ augPow k H (n + 1)
    rw [map_mul]
    have hx' : MonoidAlgebra.mapDomainAlgHom k k f x ∈ augSub k H := by
      change augMap k H (MonoidAlgebra.mapDomainAlgHom k k f x) = 0
      have hcomp : ∀ u : MonoidAlgebra k G,
          augMap k H (MonoidAlgebra.mapDomainAlgHom k k f u) = augMap k G u := by
        intro u
        refine monoidAlgebra_induction k (p := fun u =>
            augMap k H (MonoidAlgebra.mapDomainAlgHom k k f u) = augMap k G u) u
          (by rw [map_zero, map_zero, map_zero])
          (fun a b ha hb => by rw [map_add, map_add, map_add, ha, hb])
          (fun g c => by
            rw [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
              augMap_single, augMap_single])
      rw [hcomp]; exact hx
    have hy' : MonoidAlgebra.mapDomainAlgHom k k f y ∈ augPow k H n :=
      ih ⟨y, hy, rfl⟩
    exact Submodule.subset_span ⟨_, hx', _, hy', rfl⟩

/-- The augmentation ideal of any finite `2`-group over a field of characteristic `2` is nilpotent. -/
theorem augPow_eq_bot_of_isPGroup2 :
    ∀ n : ℕ, ∀ (Q : Type*) [Group Q] [Finite Q], IsPGroup 2 Q → Nat.card Q ≤ n →
      ∃ N : ℕ, augPow k Q N = ⊥ := by
  intro n
  induction n with
  | zero =>
    intro Q _ _ _ hcard
    have := Nat.card_pos (α := Q)
    omega
  | succ n ih =>
    intro Q _ _ hQ hcard
    classical
    by_cases h1 : Nat.card Q ≤ 1
    · refine ⟨1, ?_⟩
      rw [eq_bot_iff, augPow, Submodule.span_le]
      rintro _ ⟨x, hx, y, _, rfl⟩
      haveI : Subsingleton Q := ⟨fun a b => by
        by_contra hne
        have : Nontrivial Q := ⟨⟨a, b, hne⟩⟩
        have := Finite.one_lt_card_iff_nontrivial.mpr this
        omega⟩
      have hx0 : x = 0 := by
        ext g
        have hsum : augMap k Q x = x.coeff g := by
          have hsupp : x.coeff.support ⊆ {g} :=
            fun a _ => Finset.mem_singleton.mpr (Subsingleton.elim a g)
          have haug : ∀ u : MonoidAlgebra k Q, augMap k Q u = u.coeff.sum fun _ c => c := by
            intro u
            refine monoidAlgebra_induction k (p := fun u =>
                augMap k Q u = u.coeff.sum fun _ c => c) u
              (by simp [map_zero])
              (fun a b ha hb => by
                rw [map_add, ha, hb]
                change (a.coeff.sum fun _ c => c) + (b.coeff.sum fun _ c => c) =
                  (a.coeff + b.coeff).sum fun _ c => c
                rw [Finsupp.sum_add_index (fun _ _ => rfl) (fun _ _ _ _ => rfl)])
              (fun a c => by
                rw [augMap_single]
                change c = (Finsupp.single a c).sum fun _ v => v
                rw [Finsupp.sum_single_index rfl])
          rw [haug x, Finsupp.sum_of_support_subset x.coeff hsupp _ (fun _ _ => rfl),
            Finset.sum_singleton]
        rw [← hsum]; exact hx
      simp [hx0]
    · have hgt1 : 1 < Nat.card Q := by omega
      haveI : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp hgt1
      haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
      have hcent_nt : Nontrivial (Subgroup.center Q) := hQ.center_nontrivial
      obtain ⟨⟨z, hz_cent⟩, hz_ne1⟩ := exists_ne (1 : Subgroup.center Q)
      have hz_ne : z ≠ 1 := fun h => hz_ne1 (Subtype.ext h)
      obtain ⟨m, hm⟩ := hQ z
      have hex_ord2 : ∃ z₀ : Q, z₀ ∈ Subgroup.center Q ∧ z₀ ≠ 1 ∧ z₀ ^ 2 = 1 := by
        have hfind : ∃ j : ℕ, z ^ (2 ^ j) = 1 := ⟨m, hm⟩
        let j := Nat.find hfind
        have hj_spec : z ^ (2 ^ j) = 1 := Nat.find_spec hfind
        have hj_pos : 1 ≤ j := by
          by_contra h0
          have hj0 : j = 0 := by omega
          rw [hj0, pow_zero, pow_one] at hj_spec
          exact hz_ne hj_spec
        refine ⟨z ^ (2 ^ (j - 1)), Subgroup.pow_mem _ hz_cent _, ?_, ?_⟩
        · exact Nat.find_min hfind (by omega)
        · rw [← pow_mul, ← pow_succ, show j - 1 + 1 = j by omega]
          exact hj_spec
      obtain ⟨z₀, hz₀_cent, hz₀_ne, hz₀_sq⟩ := hex_ord2
      let N : Subgroup Q := Subgroup.zpowers z₀
      have hN_norm : N.Normal := Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr hz₀_cent)
      haveI : N.Normal := hN_norm
      have hN_card : 2 ≤ Nat.card N := by
        haveI : Nontrivial N :=
          ⟨⟨⟨z₀, Subgroup.mem_zpowers z₀⟩, ⟨1, N.one_mem⟩, fun h => hz₀_ne (congrArg Subtype.val h)⟩⟩
        exact Finite.one_lt_card_iff_nontrivial.mpr inferInstance
      have hQ_quot_card : Nat.card (Q ⧸ N) ≤ n := by
        have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup N
        have hpos : 0 < Nat.card (Q ⧸ N) := Nat.card_pos
        nlinarith
      have hQ_quot_p : IsPGroup 2 (Q ⧸ N) := hQ.to_quotient N
      obtain ⟨M, hM⟩ := ih (Q ⧸ N) hQ_quot_p hQ_quot_card
      let q : MonoidAlgebra k Q →ₐ[k] MonoidAlgebra k (Q ⧸ N) :=
        MonoidAlgebra.mapDomainAlgHom k k (QuotientGroup.mk' N)
      let e : MonoidAlgebra k Q := MonoidAlgebra.single z₀ (1 : k) - 1
      have he_comm : ∀ r : MonoidAlgebra k Q, r * e = e * r := by
        intro r
        refine monoidAlgebra_induction k (p := fun r => r * e = e * r) r
          (by rw [zero_mul, mul_zero])
          (fun u v ihu ihv => by rw [add_mul, mul_add, ihu, ihv])
          (fun g c => by
            simp only [e, mul_sub, sub_mul, mul_one, one_mul, MonoidAlgebra.single_mul_single]
            rw [Subgroup.mem_center_iff.mp hz₀_cent g])
      have he_sq : e * e = 0 := by
        have hsq : e ^ 2 = MonoidAlgebra.single (z₀ ^ 2) (1 : k) - 1 := by
          have := char2_sub_one_pow_two_pow (MonoidAlgebra.single z₀ (1 : k)) 1
          simpa [e, MonoidAlgebra.single_pow] using this
        rw [← sq, hsq, hz₀_sq]
        exact sub_self 1
      have hker_mul : ∀ x : MonoidAlgebra k Q, q x = 0 → ∃ r : MonoidAlgebra k Q, x = r * e := by
        intro x hx
        have hpair : ∀ g : Q, x.coeff g + x.coeff (g * z₀) = 0 := by
          intro g
          have hq := congrArg (fun f : MonoidAlgebra k (Q ⧸ N) => f.coeff (QuotientGroup.mk' N g)) hx
          change (Finsupp.mapDomain (QuotientGroup.mk' N) x.coeff) (QuotientGroup.mk' N g) = 0 at hq
          have hq_sum : ∑ a ∈ x.coeff.support with QuotientGroup.mk' N a = QuotientGroup.mk' N g,
              x.coeff a = 0 := by
            rw [← hq, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun a _ => ?_
            simp [Finsupp.single_apply, eq_comm]
          have hpre : ∀ a : Q, QuotientGroup.mk' N a = QuotientGroup.mk' N g ↔
              a = g ∨ a = g * z₀ := by
            intro a
            rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
            constructor
            · intro ha
              obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp ha
              have hzinv : z₀⁻¹ = z₀ := inv_eq_of_mul_eq_one_right (by simpa [sq] using hz₀_sq)
              have hnat : ∀ r : ℕ, z₀ ^ r = 1 ∨ z₀ ^ r = z₀ := fun r => by
                induction r with
                | zero => left; simp
                | succ r ihr =>
                  rcases ihr with h | h
                  · right; rw [pow_succ, h, one_mul]
                  · left; rw [pow_succ, h, ← sq, hz₀_sq]
              have hm_cases : z₀ ^ m = 1 ∨ z₀ ^ m = z₀ := by
                cases m with
                | ofNat r => simpa using hnat r
                | negSucc r =>
                  rw [zpow_negSucc]
                  rcases hnat (r + 1) with h | h
                  · left; rw [h, inv_one]
                  · right; rw [h, hzinv]
              rcases hm_cases with h1 | hz
              · left; exact inv_mul_eq_one.mp (hm.symm.trans h1)
              · right
                have hag : a⁻¹ * g = z₀ := hm.symm.trans hz
                calc a = a * (a⁻¹ * g * z₀⁻¹) := by rw [hag, mul_inv_cancel, mul_one]
                  _ = g * z₀ := by rw [hzinv]; group
            · rintro (rfl | rfl)
              · rw [inv_mul_cancel]; exact N.one_mem
              · have : (g * z₀)⁻¹ * g = z₀⁻¹ := by group
                rw [this]; exact N.inv_mem (Subgroup.mem_zpowers z₀)
          have hfin : {a ∈ x.coeff.support | QuotientGroup.mk' N a = QuotientGroup.mk' N g} ⊆
              ({g, g * z₀} : Finset Q) := by
            intro a ha
            rw [Finset.mem_filter] at ha
            rcases (hpre a).mp ha.2 with rfl | rfl <;> simp
          have hne : g ≠ g * z₀ := fun h => hz₀_ne (by simpa using congrArg (g⁻¹ * ·) h.symm)
          have hsum_eq : ∑ a ∈ x.coeff.support with QuotientGroup.mk' N a = QuotientGroup.mk' N g, x.coeff a =
              x.coeff g + x.coeff (g * z₀) := by
            calc ∑ a ∈ x.coeff.support with QuotientGroup.mk' N a = QuotientGroup.mk' N g, x.coeff a
                = ∑ a ∈ ({g, g * z₀} : Finset Q), x.coeff a :=
                  Finset.sum_subset hfin fun a ha hnot => by
                    rw [Finset.mem_filter] at hnot
                    by_cases hmem : a ∈ x.coeff.support
                    · exfalso; apply hnot
                      refine ⟨hmem, (hpre a).mpr ?_⟩
                      simpa using ha
                    · exact Finsupp.notMem_support_iff.mp hmem
              _ = x.coeff g + x.coeff (g * z₀) := Finset.sum_pair hne
          rw [← hsum_eq]; exact hq_sum
        let rep (c : Q ⧸ N) : Q := Quotient.out c
        let r : MonoidAlgebra k Q :=
          ∑ c ∈ (x.coeff.support.image (QuotientGroup.mk' N)),
            MonoidAlgebra.single (rep c) (x.coeff (rep c))
        refine ⟨r, ?_⟩
        ext g
        have hre : (r * e).coeff g =
            ∑ c ∈ (x.coeff.support.image (QuotientGroup.mk' N)),
              (MonoidAlgebra.single (rep c) (x.coeff (rep c)) * e).coeff g := by
          simp only [r, Finset.sum_mul, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_sum]
        rw [hre]
        have hsingle_e : ∀ (h : Q) (v : k),
            (MonoidAlgebra.single h v * e).coeff g =
              (if h * z₀ = g then v else 0) + (if h = g then v else 0) := by
          intro h v
          have h1 : MonoidAlgebra.single h v * e =
              MonoidAlgebra.single (h * z₀) v - MonoidAlgebra.single h v := by
            simp only [e, mul_sub, mul_one, MonoidAlgebra.single_mul_single]
          rw [h1, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, char2_sub_eq_add,
            MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
            Finsupp.single_apply, Finsupp.single_apply]
        let c₀ : Q ⧸ N := QuotientGroup.mk' N g
        have hterm0 : ∀ c ∈ x.coeff.support.image (QuotientGroup.mk' N), c ≠ c₀ →
            (MonoidAlgebra.single (rep c) (x.coeff (rep c)) * e).coeff g = 0 := by
          intro c _ hc
          rw [hsingle_e]
          have h1 : rep c ≠ g := fun h => hc (by simpa [c₀, rep, ← h] using Quotient.out_eq c)
          have h2 : rep c * z₀ ≠ g := fun h => hc (by
            have hmk : QuotientGroup.mk' N (rep c * z₀) = c := by
              rw [map_mul, show QuotientGroup.mk' N z₀ = 1 from
                (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers z₀), mul_one]
              exact Quotient.out_eq c
            rw [← hmk, h])
          simp [h1, h2]
        by_cases hc₀ : c₀ ∈ x.coeff.support.image (QuotientGroup.mk' N)
        · rw [Finset.sum_eq_single c₀ hterm0 (fun h => absurd hc₀ h), hsingle_e]
          have hrep_eq : rep c₀ = g ∨ rep c₀ * z₀ = g := by
            have hmk : QuotientGroup.mk' N (rep c₀) = QuotientGroup.mk' N g := Quotient.out_eq c₀
            rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hmk
            obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmk
            have hzinv : z₀⁻¹ = z₀ := inv_eq_of_mul_eq_one_right (by simpa [sq] using hz₀_sq)
            have hnat : ∀ r : ℕ, z₀ ^ r = 1 ∨ z₀ ^ r = z₀ := fun r => by
              induction r with
              | zero => left; simp
              | succ r ihr =>
                rcases ihr with h | h
                · right; rw [pow_succ, h, one_mul]
                · left; rw [pow_succ, h, ← sq, hz₀_sq]
            have hm_cases : z₀ ^ m = 1 ∨ z₀ ^ m = z₀ := by
              cases m with
              | ofNat r => simpa using hnat r
              | negSucc r =>
                rw [zpow_negSucc]
                rcases hnat (r + 1) with h | h
                · left; rw [h, inv_one]
                · right; rw [h, hzinv]
            rcases hm_cases with h1 | hz
            · left; exact inv_mul_eq_one.mp (hm.symm.trans h1)
            · right
              have hrg : (rep c₀)⁻¹ * g = z₀ := hm.symm.trans hz
              calc rep c₀ * z₀ = rep c₀ * ((rep c₀)⁻¹ * g) := by rw [hrg]
                _ = g := by group
          have hne : rep c₀ ≠ rep c₀ * z₀ :=
            fun h => hz₀_ne (by simpa using congrArg ((rep c₀)⁻¹ * ·) h.symm)
          rcases hrep_eq with h1 | h2
          · rw [if_neg (by rw [← h1]; exact hne.symm), if_pos h1, zero_add, h1]
          · rw [if_pos h2, if_neg (by rw [← h2]; exact hne), add_zero]
            have hp := hpair (rep c₀)
            rw [h2] at hp
            have : x.coeff (rep c₀) = -x.coeff g := eq_neg_of_add_eq_zero_left hp
            rw [this, char2_neg_eq]
        · rw [Finset.sum_eq_zero fun c hc => hterm0 c hc (fun h => hc₀ (h ▸ hc))]
          by_contra hgx
          exact hc₀ (Finset.mem_image.mpr ⟨g, Finsupp.mem_support_iff.mpr hgx, rfl⟩)
      refine ⟨M + M, ?_⟩
      rw [eq_bot_iff]
      intro z hz
      have hmul_bot : ∀ a b : MonoidAlgebra k Q, a ∈ augPow k Q M → b ∈ augPow k Q M → a * b = 0 := by
        intro a b ha hb
        have hqa : q a = 0 := (Submodule.mem_bot k).mp (hM ▸ augPow_map_le k (QuotientGroup.mk' N) M ⟨a, ha, rfl⟩)
        have hqb : q b = 0 := (Submodule.mem_bot k).mp (hM ▸ augPow_map_le k (QuotientGroup.mk' N) M ⟨b, hb, rfl⟩)
        obtain ⟨ra, rfl⟩ := hker_mul a hqa
        obtain ⟨rb, rfl⟩ := hker_mul b hqb
        calc (ra * e) * (rb * e) = ra * (e * rb) * e := by noncomm_ring
          _ = ra * (rb * e) * e := by rw [← he_comm rb]
          _ = (ra * rb) * (e * e) := by noncomm_ring
          _ = 0 := by rw [he_sq, mul_zero]
      have hsplit : ∀ m : ℕ, augPow k Q (m + M) ≤
          Submodule.span k { w | ∃ a ∈ augPow k Q m, ∃ b ∈ augPow k Q M, w = a * b } := by
        intro m
        induction m with
        | zero =>
          rw [zero_add]
          intro u hu
          exact Submodule.subset_span ⟨1, trivial, u, hu, (one_mul u).symm⟩
        | succ m ihm =>
          rw [Nat.succ_add, augPow, Submodule.span_le]
          rintro _ ⟨x, hx, y, hy, rfl⟩
          have hy' := ihm hy
          refine Submodule.span_induction (p := fun y _ =>
              x * y ∈ Submodule.span k { w | ∃ a ∈ augPow k Q (m + 1), ∃ b ∈ augPow k Q M, w = a * b })
            ?_ ?_ ?_ ?_ hy'
          · rintro _ ⟨a, ha, b, hb, rfl⟩
            rw [← mul_assoc]
            exact Submodule.subset_span ⟨x * a, Submodule.subset_span ⟨x, hx, a, ha, rfl⟩, b, hb, rfl⟩
          · rw [mul_zero]; exact Submodule.zero_mem _
          · intro u v _ _ hu hv; rw [mul_add]; exact Submodule.add_mem _ hu hv
          · intro c u _ hu; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu
      have hz' := hsplit M hz
      rw [Submodule.mem_bot]
      refine Submodule.span_induction (p := fun w _ => w = 0) ?_ rfl ?_ ?_ hz'
      · rintro _ ⟨a, ha, b, hb, rfl⟩; exact hmul_bot a b ha hb
      · intro u v _ _ hu hv; rw [hu, hv, add_zero]
      · intro c u _ hu; rw [hu, smul_zero]

end AugmentationNilpotent

/-! ### 2. Weighted filtration `F_s`, ordered basis `E_s`, and `F_s = E_s` on `k[Q_t]` -/

section LevelAlgebra

variable (k : Type*) [Field k] [CharP k 2]

/-- The eight augmentation generators `Z₁, …, Z₆, X, Y` of `k[Q_t]`. -/
noncomputable def genElem (t : ℕ) (ht : 2 ≤ t) : Fin 8 → MonoidAlgebra k (Q t ht)
  | 0 => MonoidAlgebra.single (zGen t ht 0) 1 - 1
  | 1 => MonoidAlgebra.single (zGen t ht 1) 1 - 1
  | 2 => MonoidAlgebra.single (zGen t ht 2) 1 - 1
  | 3 => MonoidAlgebra.single (zGen t ht 3) 1 - 1
  | 4 => MonoidAlgebra.single (zGen t ht 4) 1 - 1
  | 5 => MonoidAlgebra.single (zGen t ht 5) 1 - 1
  | 6 => MonoidAlgebra.single (xGen t ht) 1 - 1
  | 7 => MonoidAlgebra.single (yGen t ht) 1 - 1

/-- Generator weights: `w(Zᵢ) = 2`, `w(X) = 1`, `w(Y) = 1`. -/
def genWeight : Fin 8 → ℕ
  | 6 => 1
  | 7 => 1
  | _ => 2

lemma genWeight_le_two (j : Fin 8) : genWeight j ≤ 2 := by
  fin_cases j <;> decide

lemma genElem_mem_augSub (t : ℕ) (ht : 2 ≤ t) (j : Fin 8) :
    genElem k t ht j ∈ augSub k (Q t ht) := by
  fin_cases j <;> exact single_sub_one_mem_augSub k _

lemma mapDomain_genElem {t₁ t₂ : ℕ} (h₁ : 2 ≤ t₁) (h₁₂ : t₁ ≤ t₂) (j : Fin 8) :
    MonoidAlgebra.mapDomainAlgHom k k (redQ h₁ h₁₂) (genElem k t₂ (h₁.trans h₁₂) j) =
      genElem k t₁ h₁ j := by
  fin_cases j
  all_goals
    simp [genElem, map_sub, map_one, redQ_zGen, redQ_xGen, redQ_yGen]

lemma genElem_pow_zero (t : ℕ) (ht : 2 ≤ t) :
    (∀ i : Fin 6, genElem k t ht i.castSucc.castSucc ^ (2 ^ (t - 2)) = 0) ∧
    genElem k t ht 6 ^ (2 ^ (t - 1)) = 0 ∧
    genElem k t ht 7 ^ (2 ^ (t - 1)) = 0 := by
  have hone : MonoidAlgebra.single (1 : Q t ht) (1 : k) - 1 = 0 := by
    change (1 : MonoidAlgebra k (Q t ht)) - 1 = 0
    exact sub_self 1
  refine ⟨fun i => ?_, ?_, ?_⟩
  · fin_cases i
    all_goals
      change (MonoidAlgebra.single (zGen t ht _) (1 : k) - 1) ^ (2 ^ (t - 2)) = 0
      rw [char2_sub_one_pow_two_pow, MonoidAlgebra.single_pow, one_pow, zGen_pow_eq_one, hone]
  · change (MonoidAlgebra.single (xGen t ht) (1 : k) - 1) ^ (2 ^ (t - 1)) = 0
    rw [char2_sub_one_pow_two_pow, MonoidAlgebra.single_pow, one_pow, xGen_pow_eq_one, hone]
  · change (MonoidAlgebra.single (yGen t ht) (1 : k) - 1) ^ (2 ^ (t - 1)) = 0
    rw [char2_sub_one_pow_two_pow, MonoidAlgebra.single_pow, one_pow, yGen_pow_eq_one, hone]

/-- Weighted two-sided ideal filtration `F s`: span of unordered generator products of weight `≥ s`. -/
noncomputable def F (t : ℕ) (ht : 2 ≤ t) (s : ℕ) : Submodule k (MonoidAlgebra k (Q t ht)) :=
  Submodule.span k { u | ∃ l : List (Fin 8), s ≤ (l.map genWeight).sum ∧ u = (l.map (genElem k t ht)).prod }

lemma F_antitone (t : ℕ) (ht : 2 ≤ t) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    F k t ht s₂ ≤ F k t ht s₁ := by
  rw [F, Submodule.span_le]
  rintro _ ⟨l, hl, rfl⟩
  exact Submodule.subset_span ⟨l, h.trans hl, rfl⟩

lemma word_mem_F (t : ℕ) (ht : 2 ≤ t) (l : List (Fin 8)) {s : ℕ}
    (hs : s ≤ (l.map genWeight).sum) :
    (l.map (genElem k t ht)).prod ∈ F k t ht s :=
  Submodule.subset_span ⟨l, hs, rfl⟩

lemma F_mul_mem (t : ℕ) (ht : 2 ≤ t) {r s : ℕ} {a b : MonoidAlgebra k (Q t ht)}
    (ha : a ∈ F k t ht r) (hb : b ∈ F k t ht s) :
    a * b ∈ F k t ht (r + s) := by
  refine Submodule.span_induction (p := fun a _ => a * b ∈ F k t ht (r + s)) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨l₁, hl₁, rfl⟩
    refine Submodule.span_induction (p := fun b _ =>
        (l₁.map (genElem k t ht)).prod * b ∈ F k t ht (r + s)) ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨l₂, hl₂, rfl⟩
      rw [← List.prod_append, ← List.map_append]
      exact word_mem_F k t ht (l₁ ++ l₂) (by rw [List.map_append, List.sum_append]; omega)
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro u v _ _ hu hv; rw [mul_add]; exact Submodule.add_mem _ hu hv
    · intro c u _ hu; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu
  · rw [zero_mul]; exact Submodule.zero_mem _
  · intro u v _ _ hu hv; rw [add_mul]; exact Submodule.add_mem _ hu hv
  · intro c u _ hu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu

/-- Level transition preserves the filtration `F s` (hence filtration degrees are non-increasing). -/
lemma mapDomain_F_le {t₁ t₂ : ℕ} (h₁ : 2 ≤ t₁) (h₁₂ : t₁ ≤ t₂) (s : ℕ) :
    (F k t₂ (h₁.trans h₁₂) s).map (MonoidAlgebra.mapDomainAlgHom k k (redQ h₁ h₁₂)).toLinearMap ≤
      F k t₁ h₁ s := by
  rw [Submodule.map_le_iff_le_comap, F, Submodule.span_le]
  rintro _ ⟨l, hl, rfl⟩
  change MonoidAlgebra.mapDomainAlgHom k k (redQ h₁ h₁₂)
      (l.map (genElem k t₂ (h₁.trans h₁₂))).prod ∈ F k t₁ h₁ s
  rw [map_list_prod, List.map_map]
  have hmap : l.map (MonoidAlgebra.mapDomainAlgHom k k (redQ h₁ h₁₂) ∘
      genElem k t₂ (h₁.trans h₁₂)) = l.map (genElem k t₁ h₁) :=
    List.map_congr_left fun j _ => mapDomain_genElem k h₁ h₁₂ j
  rw [hmap]
  exact word_mem_F k t₁ h₁ l hl

/-- Ordered monomial `Z₁^{c₀} ⋯ Z₆^{c₅} X^a Y^b` in `k[Q_t]`. -/
noncomputable def ordMonom (t : ℕ) (ht : 2 ≤ t) (c : Fin 6 → ℕ) (a b : ℕ) :
    MonoidAlgebra k (Q t ht) :=
  genElem k t ht 0 ^ c 0 * genElem k t ht 1 ^ c 1 * genElem k t ht 2 ^ c 2 *
  genElem k t ht 3 ^ c 3 * genElem k t ht 4 ^ c 4 * genElem k t ht 5 ^ c 5 *
  genElem k t ht 6 ^ a * genElem k t ht 7 ^ b

/-- Weight of `(c, a, b)`: `2 ∑ᵢ cᵢ + a + b`. -/
def monomWeight (c : Fin 6 → ℕ) (a b : ℕ) : ℕ :=
  2 * (c 0 + c 1 + c 2 + c 3 + c 4 + c 5) + a + b

lemma ordMonom_mem_F (t : ℕ) (ht : 2 ≤ t) (c : Fin 6 → ℕ) (a b : ℕ) {s : ℕ}
    (hs : s ≤ monomWeight c a b) :
    ordMonom k t ht c a b ∈ F k t ht s := by
  let l : List (Fin 8) :=
    List.replicate (c 0) 0 ++ List.replicate (c 1) 1 ++ List.replicate (c 2) 2 ++
    List.replicate (c 3) 3 ++ List.replicate (c 4) 4 ++ List.replicate (c 5) 5 ++
    List.replicate a 6 ++ List.replicate b 7
  have hprod : (l.map (genElem k t ht)).prod = ordMonom k t ht c a b := by
    simp [l, ordMonom, mul_assoc]
  have hw : (l.map genWeight).sum = monomWeight c a b := by
    simp only [l, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
      smul_eq_mul, genWeight, monomWeight]
    ring
  rw [← hprod]
  exact word_mem_F k t ht l (hw ▸ hs)

/-- `F k t ht 0 = ⊤`: the augmentation generators generate `k[Q_t]` as a `k`-algebra. -/
lemma F_zero_eq_top (t : ℕ) (ht : 2 ≤ t) : F k t ht 0 = ⊤ := by
  rw [eq_top_iff]
  intro u _
  refine monoidAlgebra_induction k (p := fun u => u ∈ F k t ht 0) u
    (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _) ?_
  intro g r
  have hsmul : MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : k) := by
    simp [MonoidAlgebra.smul_single]
  rw [hsmul]
  apply Submodule.smul_mem
  obtain ⟨⟨c, a, b⟩, rfl⟩ := (normalForm_bijective t ht).2 g
  have h1 : ∀ j : Fin 8, ∀ m : ℕ, (1 + genElem k t ht j) ^ m ∈ F k t ht 0 := by
    intro j m
    have hj : genElem k t ht j ∈ F k t ht 0 := by
      simpa using word_mem_F k t ht [j] (Nat.zero_le _)
    induction m with
    | zero =>
      rw [pow_zero]
      exact word_mem_F k t ht [] (le_refl 0)
    | succ m ih =>
      rw [pow_succ, mul_add, mul_one]
      exact Submodule.add_mem _ ih (F_antitone k t ht (by omega) (F_mul_mem k t ht ih hj))
  have hg_eq : ∀ (x : Q t ht) (m : ℕ),
      MonoidAlgebra.single (x ^ m) (1 : k) = (1 + (MonoidAlgebra.single x (1 : k) - 1)) ^ m := by
    intro x m
    have h1x : (1 : MonoidAlgebra k (Q t ht)) + (MonoidAlgebra.single x (1 : k) - 1) =
        MonoidAlgebra.single x (1 : k) := by abel
    rw [h1x, MonoidAlgebra.single_pow, one_pow]
  have hmul : ∀ {x y : Q t ht},
      MonoidAlgebra.single x (1 : k) ∈ F k t ht 0 →
      MonoidAlgebra.single y (1 : k) ∈ F k t ht 0 →
      MonoidAlgebra.single (x * y) (1 : k) ∈ F k t ht 0 := by
    intro x y hx hy
    have : MonoidAlgebra.single (x * y) (1 : k) =
        MonoidAlgebra.single x 1 * MonoidAlgebra.single y 1 := by
      simp [MonoidAlgebra.single_mul_single]
    rw [this]
    exact F_antitone k t ht (by omega) (F_mul_mem k t ht hx hy)
  have hz : ∀ (i : Fin 6) (m : ℕ),
      MonoidAlgebra.single (zGen t ht i ^ m) (1 : k) ∈ F k t ht 0 := fun i m => by
    rw [hg_eq]
    fin_cases i
    · exact h1 0 m
    · exact h1 1 m
    · exact h1 2 m
    · exact h1 3 m
    · exact h1 4 m
    · exact h1 5 m
  have hx : MonoidAlgebra.single (xGen t ht ^ a.val) (1 : k) ∈ F k t ht 0 := by
    rw [hg_eq]; exact h1 6 _
  have hy : MonoidAlgebra.single (yGen t ht ^ b.val) (1 : k) ∈ F k t ht 0 := by
    rw [hg_eq]; exact h1 7 _
  have hprod_mem : ∀ (l : List (Q t ht)),
      (∀ x ∈ l, MonoidAlgebra.single x (1 : k) ∈ F k t ht 0) →
      MonoidAlgebra.single l.prod (1 : k) ∈ F k t ht 0 := by
    intro l hl
    induction l with
    | nil => exact word_mem_F k t ht [] le_rfl
    | cons x tl ih =>
      rw [List.prod_cons]
      exact hmul (hl x (by simp)) (ih fun y hy => hl y (by simp [hy]))
  have hnf_list : normalForm t ht (c, a, b) =
      [zGen t ht 0 ^ (c 0).val, zGen t ht 1 ^ (c 1).val, zGen t ht 2 ^ (c 2).val,
       zGen t ht 3 ^ (c 3).val, zGen t ht 4 ^ (c 4).val, zGen t ht 5 ^ (c 5).val,
       xGen t ht ^ a.val, yGen t ht ^ b.val].prod := by
    simp [normalForm, mul_assoc]
  rw [hnf_list]
  apply hprod_mem
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hz 0 _
  · exact hz 1 _
  · exact hz 2 _
  · exact hz 3 _
  · exact hz 4 _
  · exact hz 5 _
  · exact hx
  · exact hy

lemma F_mul_left_ideal (t : ℕ) (ht : 2 ≤ t) {s : ℕ} (r : MonoidAlgebra k (Q t ht))
    {x : MonoidAlgebra k (Q t ht)} (hx : x ∈ F k t ht s) :
    r * x ∈ F k t ht s := by
  have hr : r ∈ F k t ht 0 := by rw [F_zero_eq_top]; trivial
  simpa using F_mul_mem k t ht hr hx

lemma F_mul_right_ideal (t : ℕ) (ht : 2 ≤ t) {s : ℕ} {x : MonoidAlgebra k (Q t ht)}
    (hx : x ∈ F k t ht s) (r : MonoidAlgebra k (Q t ht)) :
    x * r ∈ F k t ht s := by
  have hr : r ∈ F k t ht 0 := by rw [F_zero_eq_top]; trivial
  simpa using F_mul_mem k t ht hx hr

/-- `F k t ht s = ⊥` for all sufficiently large `s`. -/
lemma F_exists_eq_bot (t : ℕ) (ht : 2 ≤ t) : ∃ S : ℕ, F k t ht S = ⊥ := by
  obtain ⟨N, hN⟩ := augPow_eq_bot_of_isPGroup2 k (Nat.card (Q t ht)) (Q t ht) (isPGroup_Q t ht) le_rfl
  refine ⟨2 * N, ?_⟩
  rw [eq_bot_iff, F, Submodule.span_le]
  rintro _ ⟨l, hl, rfl⟩
  have hlen : N ≤ l.length := by
    have hsum_le : ∀ l' : List (Fin 8), (l'.map genWeight).sum ≤ 2 * l'.length := fun l' => by
      induction l' with
      | nil => simp
      | cons j tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := genWeight_le_two j
        omega
    have := hsum_le l
    omega
  have hmem : ∀ (m : ℕ) (l' : List (Fin 8)), m ≤ l'.length →
      (l'.map (genElem k t ht)).prod ∈ augPow k (Q t ht) m := by
    intro m
    induction m with
    | zero => intro _ _; trivial
    | succ m ihm =>
      intro l' hl'
      cases l' with
      | nil => simp at hl'
      | cons j tl =>
        simp only [List.map_cons, List.prod_cons]
        exact Submodule.subset_span
          ⟨genElem k t ht j, genElem_mem_augSub k t ht j,
           (tl.map (genElem k t ht)).prod, ihm tl (by simpa using hl'), rfl⟩
  rw [← hN]
  exact hmem N l hlen

/-- Bounded ordered-monomial index type for `k[Q_t]`. -/
abbrev MonomIdx (t : ℕ) :=
  (Fin 6 → Fin (2 ^ (t - 2))) × Fin (2 ^ (t - 1)) × Fin (2 ^ (t - 1))

/-- Bounded ordered monomial `M(c, a, b)` in `k[Q_t]`. -/
noncomputable def basisMonom (t : ℕ) (ht : 2 ≤ t) (p : MonomIdx t) : MonoidAlgebra k (Q t ht) :=
  ordMonom k t ht (fun i => (p.1 i).val) p.2.1.val p.2.2.val

def idxWeight {t : ℕ} (p : MonomIdx t) : ℕ :=
  monomWeight (fun i => (p.1 i).val) p.2.1.val p.2.2.val

/-- Ordered subspace filtration `E s`: span of bounded ordered monomials of weight `≥ s`. -/
noncomputable def E (t : ℕ) (ht : 2 ≤ t) (s : ℕ) : Submodule k (MonoidAlgebra k (Q t ht)) :=
  Submodule.span k { u | ∃ p : MonomIdx t, s ≤ idxWeight p ∧ u = basisMonom k t ht p }

lemma E_antitone (t : ℕ) (ht : 2 ≤ t) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    E k t ht s₂ ≤ E k t ht s₁ := by
  rw [E, Submodule.span_le]
  rintro _ ⟨p, hp, rfl⟩
  exact Submodule.subset_span ⟨p, h.trans hp, rfl⟩

lemma E_le_F (t : ℕ) (ht : 2 ≤ t) (s : ℕ) : E k t ht s ≤ F k t ht s := by
  rw [E, Submodule.span_le]
  rintro _ ⟨p, hp, rfl⟩
  exact ordMonom_mem_F k t ht _ _ _ hp

lemma mem_E_iff (t : ℕ) (ht : 2 ≤ t) (s : ℕ) (u : MonoidAlgebra k (Q t ht)) :
    u ∈ E k t ht s ↔ ∃ c : MonomIdx t → k, (∀ p, c p ≠ 0 → s ≤ idxWeight p) ∧
      u = ∑ p : MonomIdx t, c p • basisMonom k t ht p := by
  constructor
  · intro hu
    refine Submodule.span_induction
      (p := fun v _ => ∃ c : MonomIdx t → k, (∀ p, c p ≠ 0 → s ≤ idxWeight p) ∧
        v = ∑ p : MonomIdx t, c p • basisMonom k t ht p) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨p₀, hp₀, rfl⟩
      classical
      refine ⟨fun p => if p = p₀ then 1 else 0, ?_, ?_⟩
      · intro p hp
        have hEq : p = p₀ := by by_contra hne; exact hp (if_neg hne)
        exact hEq ▸ hp₀
      · rw [Finset.sum_eq_single p₀]
        · simp
        · intro p _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ p₀) h
    · exact ⟨0, fun _ h => absurd rfl h, by simp⟩
    · rintro _ _ _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
      refine ⟨c₁ + c₂, ?_, ?_⟩
      · intro p hp
        by_cases h1 : c₁ p = 0
        · exact hc₂ p (by simpa [h1] using hp)
        · exact hc₁ p h1
      · simp [add_smul, Finset.sum_add_distrib]
    · rintro r _ _ ⟨c, hc, rfl⟩
      refine ⟨fun p => r * c p, ?_, ?_⟩
      · intro p hp; exact hc p (right_ne_zero_of_mul hp)
      · simp [Finset.smul_sum, smul_smul]
  · rintro ⟨c, hc, rfl⟩
    apply Submodule.sum_mem
    intro p _
    by_cases hcp : c p = 0
    · simp [hcp]
    · exact Submodule.smul_mem _ (c p) (Submodule.subset_span ⟨p, hc p hcp, rfl⟩)

/-- Unitriangular expansion: the `2^(8t-14)` bounded ordered monomials are linearly independent. -/
lemma basisMonom_linearIndependent (t : ℕ) (ht : 2 ≤ t) :
    LinearIndependent k (basisMonom k t ht) := by
  have hbinom : ∀ (g : Q t ht) (m : ℕ),
      (MonoidAlgebra.single g (1 : k) - 1) ^ m =
        ∑ j ∈ Finset.range (m + 1), (m.choose j : k) • MonoidAlgebra.single (g ^ j) (1 : k) := by
    intro g m
    rw [char2_sub_eq_add]
    have hcomm : Commute (MonoidAlgebra.single g (1 : k)) (1 : MonoidAlgebra k (Q t ht)) :=
      Commute.one_right _
    rw [hcomm.add_pow m]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, MonoidAlgebra.single_pow, one_pow, ← nsmul_eq_mul',
      ← Nat.cast_smul_eq_nsmul k]
  let leIdx (q p : MonomIdx t) : Prop :=
    (∀ i : Fin 6, (q.1 i).val ≤ (p.1 i).val) ∧ q.2.1.val ≤ p.2.1.val ∧ q.2.2.val ≤ p.2.2.val
  have hcoeff : ∀ (p q : MonomIdx t),
      (¬ leIdx q p → (basisMonom k t ht p).coeff (normalForm t ht q) = 0) ∧
      (q = p → (basisMonom k t ht p).coeff (normalForm t ht q) = 1) := by
    intro p q
    classical
    have hexp : basisMonom k t ht p =
        ∑ r : MonomIdx t,
          (if leIdx r p then
            (((p.1 0).val.choose (r.1 0).val * (p.1 1).val.choose (r.1 1).val *
              (p.1 2).val.choose (r.1 2).val * (p.1 3).val.choose (r.1 3).val *
              (p.1 4).val.choose (r.1 4).val * (p.1 5).val.choose (r.1 5).val *
              p.2.1.val.choose r.2.1.val * p.2.2.val.choose r.2.2.val : ℕ) : k) •
              MonoidAlgebra.single (normalForm t ht r) (1 : k)
           else 0) := by
      have hsum_fin : ∀ {N : ℕ} (m : Fin N) (f : ℕ → MonoidAlgebra k (Q t ht)),
          ∑ j ∈ Finset.range (m.val + 1), (m.val.choose j : k) • f j =
          ∑ r : Fin N, (if r.val ≤ m.val then (m.val.choose r.val : k) • f r.val else 0) := by
        intro N m f
        rw [← Finset.sum_filter]
        refine Finset.sum_nbij' (fun j => if h : j < N then ⟨j, h⟩ else ⟨0, m.pos⟩)
          (fun r => r.val) ?_ ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_range] at hj
          have hjN : j < N := lt_of_lt_of_le hj m.isLt
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by simp [hjN, Nat.le_of_lt_succ hj]⟩
        · intro r hr
          rw [Finset.mem_filter] at hr
          rw [Finset.mem_range]; omega
        · intro j hj
          rw [Finset.mem_range] at hj
          have hjN : j < N := lt_of_lt_of_le hj m.isLt
          simp [hjN]
        · intro r _
          simp [r.isLt]
        · intro j hj
          rw [Finset.mem_range] at hj
          have hjN : j < N := lt_of_lt_of_le hj m.isLt
          simp [hjN]
      simp only [basisMonom, ordMonom, genElem, hbinom, hsum_fin]
      have hsingle_prod : ∀ r : MonomIdx t,
          MonoidAlgebra.single (zGen t ht 0 ^ (r.1 0).val) (1 : k) *
          MonoidAlgebra.single (zGen t ht 1 ^ (r.1 1).val) 1 *
          MonoidAlgebra.single (zGen t ht 2 ^ (r.1 2).val) 1 *
          MonoidAlgebra.single (zGen t ht 3 ^ (r.1 3).val) 1 *
          MonoidAlgebra.single (zGen t ht 4 ^ (r.1 4).val) 1 *
          MonoidAlgebra.single (zGen t ht 5 ^ (r.1 5).val) 1 *
          MonoidAlgebra.single (xGen t ht ^ r.2.1.val) 1 *
          MonoidAlgebra.single (yGen t ht ^ r.2.2.val) 1 =
          MonoidAlgebra.single (normalForm t ht r) 1 := by
        intro r
        simp [normalForm, MonoidAlgebra.single_mul_single]
      let eIdx : MonomIdx t ≃
          Fin (2 ^ (t - 2)) × Fin (2 ^ (t - 2)) × Fin (2 ^ (t - 2)) ×
          Fin (2 ^ (t - 2)) × Fin (2 ^ (t - 2)) × Fin (2 ^ (t - 2)) ×
          Fin (2 ^ (t - 1)) × Fin (2 ^ (t - 1)) :=
        { toFun := fun r => (r.1 0, r.1 1, r.1 2, r.1 3, r.1 4, r.1 5, r.2.1, r.2.2)
          invFun := fun ⟨r0, r1, r2, r3, r4, r5, ra, rb⟩ => (![r0, r1, r2, r3, r4, r5], ra, rb)
          left_inv := fun ⟨c, a, b⟩ => by
            refine Prod.ext (funext fun i => ?_) rfl
            fin_cases i <;> rfl
          right_inv := fun ⟨r0, r1, r2, r3, r4, r5, ra, rb⟩ => rfl }
      rw [← Equiv.sum_comp eIdx.symm]
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
        Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r0 _ => ?_
      conv_lhs => enter [1, 1, 1, 1, 1, 1]; rw [Finset.mul_sum]
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
        Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r1 _ => ?_
      conv_lhs => enter [1, 1, 1, 1, 1]; rw [Finset.mul_sum]
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r2 _ => ?_
      conv_lhs => enter [1, 1, 1, 1]; rw [Finset.mul_sum]
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r3 _ => ?_
      conv_lhs => enter [1, 1, 1]; rw [Finset.mul_sum]
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r4 _ => ?_
      conv_lhs => enter [1, 1]; rw [Finset.mul_sum]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r5 _ => ?_
      conv_lhs => enter [1]; rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ra _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun rb _ => ?_
      have hcond : leIdx (eIdx.symm (r0, r1, r2, r3, r4, r5, ra, rb)) p ↔
          r0.val ≤ (p.1 0).val ∧ r1.val ≤ (p.1 1).val ∧ r2.val ≤ (p.1 2).val ∧
          r3.val ≤ (p.1 3).val ∧ r4.val ≤ (p.1 4).val ∧ r5.val ≤ (p.1 5).val ∧
          ra.val ≤ p.2.1.val ∧ rb.val ≤ p.2.2.val := by
        constructor
        · rintro ⟨hc, ha, hb⟩
          exact ⟨hc 0, hc 1, hc 2, hc 3, hc 4, hc 5, ha, hb⟩
        · rintro ⟨h0, h1, h2, h3, h4, h5, ha, hb⟩
          refine ⟨fun i => ?_, ha, hb⟩
          fin_cases i <;> assumption
      simp only [hcond]
      by_cases hall : r0.val ≤ (p.1 0).val ∧ r1.val ≤ (p.1 1).val ∧ r2.val ≤ (p.1 2).val ∧
          r3.val ≤ (p.1 3).val ∧ r4.val ≤ (p.1 4).val ∧ r5.val ≤ (p.1 5).val ∧
          ra.val ≤ p.2.1.val ∧ rb.val ≤ p.2.2.val
      · obtain ⟨h0, h1, h2, h3, h4, h5, ha, hb⟩ := hall
        simp only [h0, h1, h2, h3, h4, h5, ha, hb, ↓reduceIte, and_self,
          smul_mul_assoc, mul_smul_comm, smul_smul, Nat.cast_mul, eIdx, Equiv.coe_fn_symm_mk]
        rw [show MonoidAlgebra.single (zGen t ht 0 ^ r0.val) (1 : k) *
              MonoidAlgebra.single (zGen t ht 1 ^ r1.val) 1 *
              MonoidAlgebra.single (zGen t ht 2 ^ r2.val) 1 *
              MonoidAlgebra.single (zGen t ht 3 ^ r3.val) 1 *
              MonoidAlgebra.single (zGen t ht 4 ^ r4.val) 1 *
              MonoidAlgebra.single (zGen t ht 5 ^ r5.val) 1 *
              MonoidAlgebra.single (xGen t ht ^ ra.val) 1 *
              MonoidAlgebra.single (yGen t ht ^ rb.val) 1 =
              MonoidAlgebra.single (normalForm t ht (![r0, r1, r2, r3, r4, r5], ra, rb)) 1 from
          hsingle_prod (![r0, r1, r2, r3, r4, r5], ra, rb)]
        congr 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one,
          Matrix.cons_val]
        ring
      · rw [if_neg hall]
        by_cases h0 : r0.val ≤ (p.1 0).val
        · by_cases h1 : r1.val ≤ (p.1 1).val
          · by_cases h2 : r2.val ≤ (p.1 2).val
            · by_cases h3 : r3.val ≤ (p.1 3).val
              · by_cases h4 : r4.val ≤ (p.1 4).val
                · by_cases h5 : r5.val ≤ (p.1 5).val
                  · by_cases ha : ra.val ≤ p.2.1.val
                    · have hb : ¬ rb.val ≤ p.2.2.val := fun hb =>
                        hall ⟨h0, h1, h2, h3, h4, h5, ha, hb⟩
                      simp [hb]
                    · simp [ha]
                  · simp [h5]
                · simp [h4]
              · simp [h3]
            · simp [h2]
          · simp [h1]
        · simp [h0]
    rw [hexp, MonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
    have hsingle_val : ∀ r : MonomIdx t,
        (MonoidAlgebra.single (normalForm t ht r) (1 : k)).coeff (normalForm t ht q) =
          if r = q then 1 else 0 := by
      intro r
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hrq : r = q
      · subst hrq; simp
      · rw [if_neg (fun h => hrq ((normalForm_bijective t ht).1 h)), if_neg hrq]
    rw [Finset.sum_eq_single q]
    · constructor
      · intro hnot; rw [if_neg hnot]; rfl
      · rintro rfl
        have hle : leIdx q q := ⟨fun _ => le_rfl, le_rfl, le_rfl⟩
        rw [if_pos hle, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, hsingle_val q, if_pos rfl]
        simp [Nat.choose_self]
    · intro r _ hrq
      split_ifs
      · rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, hsingle_val r, if_neg hrq, smul_zero]
      · rfl
    · intro hnot; exact absurd (Finset.mem_univ q) hnot
  rw [linearIndependent_iff']
  intro s f hsum p hp
  by_contra hfp
  classical
  let supp := s.filter fun q => f q ≠ 0
  have hsupp_ne : supp.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨hp, hfp⟩⟩
  let deg (q : MonomIdx t) : ℕ :=
    (q.1 0).val + (q.1 1).val + (q.1 2).val + (q.1 3).val + (q.1 4).val + (q.1 5).val +
      q.2.1.val + q.2.2.val
  obtain ⟨q₀, hq₀_mem, hq₀_max⟩ := Finset.exists_max_image supp deg hsupp_ne
  have hq₀_s : q₀ ∈ s := (Finset.mem_filter.mp hq₀_mem).1
  have hfq₀ : f q₀ ≠ 0 := (Finset.mem_filter.mp hq₀_mem).2
  have heval := congrArg (fun u : MonoidAlgebra k (Q t ht) => u.coeff (normalForm t ht q₀)) hsum
  rw [MonoidAlgebra.coeff_zero, Finsupp.zero_apply, MonoidAlgebra.coeff_sum,
    Finsupp.finset_sum_apply] at heval
  have hterm : ∀ q ∈ s, q ≠ q₀ → (f q • basisMonom k t ht q).coeff (normalForm t ht q₀) = 0 := by
    intro q hqs hne
    by_cases hfq : f q = 0
    · simp [hfq]
    · have hle_deg : deg q ≤ deg q₀ := hq₀_max q (Finset.mem_filter.mpr ⟨hqs, hfq⟩)
      have hnot_le : ¬ leIdx q₀ q := by
        intro hle
        have hlt : deg q₀ < deg q ∨ q₀ = q := by
          by_cases heq : q₀ = q
          · right; exact heq
          · left
            have h1 := hle.1 0; have h2 := hle.1 1; have h3 := hle.1 2
            have h4 := hle.1 3; have h5 := hle.1 4; have h6 := hle.1 5
            have ha := hle.2.1; have hb := hle.2.2
            have hstrict : (q₀.1 0).val < (q.1 0).val ∨ (q₀.1 1).val < (q.1 1).val ∨
                (q₀.1 2).val < (q.1 2).val ∨ (q₀.1 3).val < (q.1 3).val ∨
                (q₀.1 4).val < (q.1 4).val ∨ (q₀.1 5).val < (q.1 5).val ∨
                q₀.2.1.val < q.2.1.val ∨ q₀.2.2.val < q.2.2.val := by
              by_contra hall
              push Not at hall
              apply heq
              refine Prod.ext (funext fun i => Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
              · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
              · omega
              · omega
            dsimp only [deg]
            rcases hstrict with h | h | h | h | h | h | h | h <;> omega
        rcases hlt with hlt | rfl
        · omega
        · exact hne rfl
      rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, (hcoeff q q₀).1 hnot_le, smul_zero]
  rw [Finset.sum_eq_single q₀ hterm (fun h => absurd hq₀_s h),
    MonoidAlgebra.coeff_smul, Finsupp.smul_apply, (hcoeff q₀ q₀).2 rfl, smul_eq_mul, mul_one] at heval
  exact hfq₀ heval

/-! ### 3. Congruence-kernel elements in `F`, generator commutators, and `F_s = E_s` -/

/-- If `g ∈ ker(redQ r t)` (`2 ≤ r ≤ t`), then `single g 1 - 1 ∈ F (2 ^ (r - 1))`. -/
lemma single_sub_one_mem_F_of_redQ_eq_one {r t : ℕ} (hr : 2 ≤ r) (hrt : r ≤ t)
    (g : Q t (hr.trans hrt)) (hg : redQ hr hrt g = 1) :
    MonoidAlgebra.single g (1 : k) - 1 ∈ F k t (hr.trans hrt) (2 ^ (r - 1)) := by
  have ht : 2 ≤ t := hr.trans hrt
  obtain ⟨⟨c, a, b⟩, rfl⟩ := (normalForm_bijective t ht).2 g
  obtain ⟨hc, ha, hb⟩ := normalForm_dvd_of_redQ_eq_one hr hrt c a b hg
  have hfactor : ∀ (u : MonoidAlgebra k (Q t ht)) (m : ℕ),
      u ∈ F k t ht (2 ^ (r - 1)) → (1 + u) ^ m - 1 ∈ F k t ht (2 ^ (r - 1)) := by
    intro u m hu
    induction m with
    | zero => simp
    | succ m ih =>
      have hdecomp : (1 + u) ^ (m + 1) - 1 = ((1 + u) ^ m - 1) * (1 + u) + u := by
        rw [pow_succ]; noncomm_ring
      rw [hdecomp]
      exact Submodule.add_mem _ (F_mul_right_ideal k t ht ih (1 + u)) hu
  have hprod_sub : ∀ (x y : MonoidAlgebra k (Q t ht)),
      x - 1 ∈ F k t ht (2 ^ (r - 1)) → y - 1 ∈ F k t ht (2 ^ (r - 1)) →
      x * y - 1 ∈ F k t ht (2 ^ (r - 1)) := by
    intro x y hx hy
    have hdecomp : x * y - 1 = (x - 1) * y + (y - 1) := by noncomm_ring
    rw [hdecomp]
    exact Submodule.add_mem _ (F_mul_right_ideal k t ht hx y) hy
  have hpow_single : ∀ (x : Q t ht) (n : ℕ),
      MonoidAlgebra.single (x ^ n) (1 : k) = (MonoidAlgebra.single x (1 : k)) ^ n := fun x n => by
    rw [MonoidAlgebra.single_pow, one_pow]
  have hz_mem : ∀ i : Fin 6,
      MonoidAlgebra.single (zGen t ht i ^ (c i).val) (1 : k) - 1 ∈ F k t ht (2 ^ (r - 1)) := by
    intro i
    obtain ⟨m, hm⟩ := hc i
    rw [hm, pow_mul]
    have h1 : MonoidAlgebra.single ((zGen t ht i ^ (2 ^ (r - 2))) ^ m) (1 : k) =
        (1 + genElem k t ht i.castSucc.castSucc ^ (2 ^ (r - 2))) ^ m := by
      have hbase : MonoidAlgebra.single (zGen t ht i) (1 : k) =
          1 + genElem k t ht i.castSucc.castSucc := by
        fin_cases i <;> simp [genElem]
      rw [hpow_single, hpow_single, hbase, char2_one_add_pow_two_pow]
    rw [h1]
    apply hfactor
    have hw : 2 ^ (r - 1) ≤ (List.replicate (2 ^ (r - 2)) i.castSucc.castSucc |>.map genWeight).sum := by
      simp only [List.map_replicate, List.sum_replicate, smul_eq_mul]
      have hgi : genWeight i.castSucc.castSucc = 2 := by fin_cases i <;> rfl
      rw [hgi, mul_comm, ← pow_succ']
      exact le_of_eq (congrArg (2 ^ ·) (by omega))
    have hprod_eq : (List.replicate (2 ^ (r - 2)) i.castSucc.castSucc |>.map (genElem k t ht)).prod =
        genElem k t ht i.castSucc.castSucc ^ (2 ^ (r - 2)) := by simp
    rw [← hprod_eq]
    exact word_mem_F k t ht _ hw
  have hx_mem : MonoidAlgebra.single (xGen t ht ^ a.val) (1 : k) - 1 ∈ F k t ht (2 ^ (r - 1)) := by
    obtain ⟨m, hm⟩ := ha
    rw [hm, pow_mul]
    have h1 : MonoidAlgebra.single ((xGen t ht ^ (2 ^ (r - 1))) ^ m) (1 : k) =
        (1 + genElem k t ht 6 ^ (2 ^ (r - 1))) ^ m := by
      have hbase : MonoidAlgebra.single (xGen t ht) (1 : k) = 1 + genElem k t ht 6 := by simp [genElem]
      rw [hpow_single, hpow_single, hbase, char2_one_add_pow_two_pow]
    rw [h1]
    apply hfactor
    have hprod_eq : (List.replicate (2 ^ (r - 1)) (6 : Fin 8) |>.map (genElem k t ht)).prod =
        genElem k t ht 6 ^ (2 ^ (r - 1)) := by simp
    rw [← hprod_eq]
    exact word_mem_F k t ht _ (by simp [genWeight])
  have hy_mem : MonoidAlgebra.single (yGen t ht ^ b.val) (1 : k) - 1 ∈ F k t ht (2 ^ (r - 1)) := by
    obtain ⟨m, hm⟩ := hb
    rw [hm, pow_mul]
    have h1 : MonoidAlgebra.single ((yGen t ht ^ (2 ^ (r - 1))) ^ m) (1 : k) =
        (1 + genElem k t ht 7 ^ (2 ^ (r - 1))) ^ m := by
      have hbase : MonoidAlgebra.single (yGen t ht) (1 : k) = 1 + genElem k t ht 7 := by simp [genElem]
      rw [hpow_single, hpow_single, hbase, char2_one_add_pow_two_pow]
    rw [h1]
    apply hfactor
    have hprod_eq : (List.replicate (2 ^ (r - 1)) (7 : Fin 8) |>.map (genElem k t ht)).prod =
        genElem k t ht 7 ^ (2 ^ (r - 1)) := by simp
    rw [← hprod_eq]
    exact word_mem_F k t ht _ (by simp [genWeight])
  have hnf_single : MonoidAlgebra.single (normalForm t ht (c, a, b)) (1 : k) =
      MonoidAlgebra.single (zGen t ht 0 ^ (c 0).val) 1 *
      MonoidAlgebra.single (zGen t ht 1 ^ (c 1).val) 1 *
      MonoidAlgebra.single (zGen t ht 2 ^ (c 2).val) 1 *
      MonoidAlgebra.single (zGen t ht 3 ^ (c 3).val) 1 *
      MonoidAlgebra.single (zGen t ht 4 ^ (c 4).val) 1 *
      MonoidAlgebra.single (zGen t ht 5 ^ (c 5).val) 1 *
      MonoidAlgebra.single (xGen t ht ^ a.val) 1 *
      MonoidAlgebra.single (yGen t ht ^ b.val) 1 := by
    simp [normalForm, MonoidAlgebra.single_mul_single]
  rw [hnf_single]
  exact hprod_sub _ _ (hprod_sub _ _ (hprod_sub _ _ (hprod_sub _ _ (hprod_sub _ _
    (hprod_sub _ _ (hprod_sub _ _ (hz_mem 0) (hz_mem 1)) (hz_mem 2)) (hz_mem 3)) (hz_mem 4))
    (hz_mem 5)) hx_mem) hy_mem

private lemma zGen_sub_one_dvd_four (t : ℕ) (ht : 2 ≤ t) (i : Fin 6) (r s : Fin 3) :
    (2 ^ 2 : ℕ) ∣ ((zGen t ht i).1.1 r s - (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ t))) r s).val := by
  have hred : redSL3 ht (zGen t ht i).1 = 1 := by
    have h4 : redQ le_rfl ht (zGen t ht i) = zGen 2 le_rfl i := redQ_zGen le_rfl ht i
    have hz2 : zGen 2 le_rfl i = 1 := by simpa using zGen_pow_eq_one 2 le_rfl i
    rw [hz2] at h4
    exact congrArg Subtype.val h4
  have hsub0 : ZMod.castHom (pow_dvd_pow 2 ht) (ZMod (2 ^ 2))
      ((zGen t ht i).1.1 r s - (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ t))) r s) = 0 := by
    rw [map_sub]
    have h1 : ZMod.castHom (pow_dvd_pow 2 ht) (ZMod (2 ^ 2)) ((zGen t ht i).1.1 r s) =
        (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ 2))) r s := by
      have := congrArg (fun X : Matrix.SpecialLinearGroup (Fin 3) (ZMod (2 ^ 2)) => X.1 r s) hred
      simpa [redSL3, Matrix.SpecialLinearGroup.map_apply_coe] using this
    have h2 : ZMod.castHom (pow_dvd_pow 2 ht) (ZMod (2 ^ 2))
        ((1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ t))) r s) =
        (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ 2))) r s := by
      by_cases hrs : r = s
      · subst hrs; simp only [Matrix.one_apply_eq, map_one]
      · simp only [Matrix.one_apply_ne hrs, map_zero]
    rw [h1, h2, sub_self]
  rw [← ZMod.natCast_eq_zero_iff]
  simpa [ZMod.castHom_apply, ZMod.cast_natCast (pow_dvd_pow 2 ht)] using hsub0

private lemma Q_sub_one_dvd_two (t : ℕ) (ht : 2 ≤ t) (g : Q t ht) (r s : Fin 3) :
    (2 ^ 1 : ℕ) ∣ (g.1.1 r s - (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ t))) r s).val := by
  have hsub0 : ZMod.castHom (pow_dvd_pow 2 (by omega : 1 ≤ t)) (ZMod (2 ^ 1))
      (g.1.1 r s - (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ t))) r s) = 0 := by
    have hcomp : ZMod.castHom (pow_dvd_pow 2 (by omega : 1 ≤ t)) (ZMod (2 ^ 1)) =
        (ZMod.castHom (pow_dvd_pow 2 (by decide : 1 ≤ 2)) (ZMod (2 ^ 1))).comp
          (ZMod.castHom (pow_dvd_pow 2 ht) (ZMod (2 ^ 2))) := (ZMod.castHom_comp _ _).symm
    rw [hcomp, RingHom.comp_apply, map_sub]
    have h2 : ZMod.castHom (pow_dvd_pow 2 ht) (ZMod (2 ^ 2))
        ((1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ t))) r s) =
        (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ 2))) r s := by
      by_cases hrs : r = s
      · subst hrs; simp only [Matrix.one_apply_eq, map_one]
      · simp only [Matrix.one_apply_ne hrs, map_zero]
    rw [h2]
    have hg4 : ZMod.castHom (pow_dvd_pow 2 ht) (ZMod (2 ^ 2)) (g.1.1 r s) = (redSL3 ht g.1).1 r s := rfl
    rw [hg4]
    rcases g.2 with h0 | h1 | h2 | h3
    · rw [h0]; fin_cases r <;> fin_cases s <;> decide
    · rw [h1]; fin_cases r <;> fin_cases s <;> decide
    · rw [h2]; fin_cases r <;> fin_cases s <;> decide
    · rw [h3]; fin_cases r <;> fin_cases s <;> decide
  rw [← ZMod.natCast_eq_zero_iff]
  simpa [ZMod.castHom_apply, ZMod.cast_natCast (pow_dvd_pow 2 (by omega : 1 ≤ t))] using hsub0

private lemma gen_comm_of_commutator (t : ℕ) (ht : 2 ≤ t) (g h : Q t ht) {s : ℕ}
    (hcomm : MonoidAlgebra.single (g⁻¹ * h⁻¹ * g * h) (1 : k) - 1 ∈ F k t ht s) :
    (MonoidAlgebra.single g (1 : k) - 1) * (MonoidAlgebra.single h 1 - 1) -
    (MonoidAlgebra.single h 1 - 1) * (MonoidAlgebra.single g 1 - 1) ∈ F k t ht s := by
  have hid :
      (MonoidAlgebra.single g (1 : k) - 1) * (MonoidAlgebra.single h 1 - 1) -
      (MonoidAlgebra.single h 1 - 1) * (MonoidAlgebra.single g 1 - 1) =
      MonoidAlgebra.single (h * g) (1 : k) *
        (MonoidAlgebra.single (g⁻¹ * h⁻¹ * g * h) 1 - 1) := by
    have hmul1 : MonoidAlgebra.single (h * g) (1 : k) *
        MonoidAlgebra.single (g⁻¹ * h⁻¹ * g * h) 1 = MonoidAlgebra.single (g * h) 1 := by
      rw [MonoidAlgebra.single_mul_single, mul_one]; congr 1; group
    have hmul2 : MonoidAlgebra.single g (1 : k) * MonoidAlgebra.single h 1 =
        MonoidAlgebra.single (g * h) 1 := by rw [MonoidAlgebra.single_mul_single, mul_one]
    have hmul3 : MonoidAlgebra.single h (1 : k) * MonoidAlgebra.single g 1 =
        MonoidAlgebra.single (h * g) 1 := by rw [MonoidAlgebra.single_mul_single, mul_one]
    conv_rhs => rw [mul_sub, mul_one, hmul1]
    calc (MonoidAlgebra.single g (1 : k) - 1) * (MonoidAlgebra.single h 1 - 1) -
            (MonoidAlgebra.single h 1 - 1) * (MonoidAlgebra.single g 1 - 1)
        = MonoidAlgebra.single g 1 * MonoidAlgebra.single h 1 -
          MonoidAlgebra.single h 1 * MonoidAlgebra.single g 1 := by noncomm_ring
      _ = MonoidAlgebra.single (g * h) 1 - MonoidAlgebra.single (h * g) 1 := by rw [hmul2, hmul3]
  rw [hid]
  exact F_mul_left_ideal k t ht _ hcomm

/-- All `Z_j Z_i - Z_i Z_j ∈ F 5`, `X Z_i - Z_i X ∈ F 4`, `Y Z_i - Z_i Y ∈ F 4`. -/
lemma gen_comm_mem_F (t : ℕ) (ht : 2 ≤ t) (i j : Fin 8) (hij : i < j)
    (hnotYX : ¬ (i = 6 ∧ j = 7)) :
    genElem k t ht j * genElem k t ht i - genElem k t ht i * genElem k t ht j ∈
      F k t ht (genWeight j + genWeight i + 1) := by
  have hker_of_pq : ∀ (p q r₀ : ℕ) (hr₀ : 2 ≤ r₀) (_ : r₀ ≤ p + q) (g h : Q t ht),
      (∀ a b : Fin 3, (2 ^ p : ℕ) ∣ (g.1.1 a b - (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ t))) a b).val) →
      (∀ a b : Fin 3, (2 ^ q : ℕ) ∣ (h.1.1 a b - (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ t))) a b).val) →
      MonoidAlgebra.single (g⁻¹ * h⁻¹ * g * h) (1 : k) - 1 ∈ F k t ht (2 ^ (r₀ - 1)) := by
    intro p q r₀ hr₀ hpq g h hg hh
    have hinv_dvd : ∀ (u : Q t ht) (d : ℕ),
        (∀ a b : Fin 3, (2 ^ d : ℕ) ∣ (u.1.1 a b - (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ t))) a b).val) →
        ∀ a b : Fin 3, (2 ^ d : ℕ) ∣ ((u⁻¹).1.1 a b - (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ t))) a b).val := by
      intro u d hu a b
      have hsub : (u⁻¹).1.1 - 1 = -(u⁻¹).1.1 * (u.1.1 - 1) := by
        have hmul : (u⁻¹).1.1 * u.1.1 = 1 := congrArg (fun x : Q t ht => x.1.1) (inv_mul_cancel u)
        calc (u⁻¹).1.1 - 1 = (u⁻¹).1.1 - (u⁻¹).1.1 * u.1.1 := by rw [hmul]
          _ = -(u⁻¹).1.1 * (u.1.1 - 1) := by noncomm_ring
      by_cases hdt : d ≤ t
      · have hcast : ∀ a' b' : Fin 3,
            ZMod.castHom (pow_dvd_pow 2 hdt) (ZMod (2 ^ d)) ((u.1.1 - 1) a' b') = 0 := by
          intro a' b'
          have h0 : (((u.1.1 a' b' - (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ t))) a' b').val : ℕ) :
              ZMod (2 ^ d)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (hu a' b')
          simpa [ZMod.castHom_apply, ZMod.cast_natCast (pow_dvd_pow 2 hdt)] using h0
        have h0 : ZMod.castHom (pow_dvd_pow 2 hdt) (ZMod (2 ^ d)) (((u⁻¹).1.1 - 1) a b) = 0 := by
          rw [hsub, Matrix.mul_apply, map_sum]
          apply Finset.sum_eq_zero
          intro c _
          rw [map_mul, hcast c b, mul_zero]
        rw [← ZMod.natCast_eq_zero_iff]
        simpa [ZMod.castHom_apply, ZMod.cast_natCast (pow_dvd_pow 2 hdt)] using h0
      · have hu1 : u.1.1 - 1 = 0 := by
          ext a' b'
          have hdvd := dvd_trans (pow_dvd_pow 2 (by omega : t ≤ d)) (hu a' b')
          have h0 : (((u.1.1 a' b' - (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ t))) a' b').val : ℕ) :
              ZMod (2 ^ t)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
          simpa [ZMod.natCast_zmod_val] using h0
        have hzero : ((u⁻¹).1.1 - 1) a b = 0 := by rw [hsub, hu1, mul_zero]; rfl
        rw [Matrix.sub_apply] at hzero
        rw [hzero]; simp
    have hgi := hinv_dvd g p hg
    have hhi := hinv_dvd h q hh
    by_cases htr : r₀ ≤ t
    · have hker := commutator_mem_ker_redQ ht hr₀ htr hpq g⁻¹ h⁻¹ hgi hhi
      have hcomm_eq : g⁻¹ * h⁻¹ * (g⁻¹)⁻¹ * (h⁻¹)⁻¹ = g⁻¹ * h⁻¹ * g * h := by group
      rw [hcomm_eq] at hker
      exact single_sub_one_mem_F_of_redQ_eq_one k hr₀ htr _ hker
    · have hker := commutator_mem_ker_redQ ht ht le_rfl (by omega) g⁻¹ h⁻¹ hgi hhi
      have hcomm_eq : g⁻¹ * h⁻¹ * (g⁻¹)⁻¹ * (h⁻¹)⁻¹ = g⁻¹ * h⁻¹ * g * h := by group
      rw [hcomm_eq] at hker
      have h1 : g⁻¹ * h⁻¹ * g * h = 1 := by
        apply Subtype.ext; apply Subtype.ext; ext a b
        have := congrArg (fun X : Q t ht => X.1.1 a b) hker
        simpa [redQ, redSL3, Matrix.SpecialLinearGroup.map_apply_coe] using this
      rw [h1]
      change (1 : MonoidAlgebra k (Q t ht)) - 1 ∈ _
      rw [sub_self]
      exact Submodule.zero_mem _
  fin_cases i <;> fin_cases j <;>
    try (exfalso; exact absurd hij (by decide))
  all_goals try (exfalso; exact hnotYX ⟨rfl, rfl⟩)
  all_goals
    first
    | (apply F_antitone k t ht (show genWeight _ + genWeight _ + 1 ≤ 2 ^ (4 - 1) by decide);
       exact gen_comm_of_commutator k t ht _ _
         (hker_of_pq 2 2 4 (by decide) (by decide) _ _ (zGen_sub_one_dvd_four t ht _) (zGen_sub_one_dvd_four t ht _)))
    | (apply F_antitone k t ht (show genWeight _ + genWeight _ + 1 ≤ 2 ^ (3 - 1) by decide);
       exact gen_comm_of_commutator k t ht _ _
         (hker_of_pq 1 2 3 (by decide) (by decide) _ _ (Q_sub_one_dvd_two t ht _) (zGen_sub_one_dvd_four t ht _)))

/-- Key Ore relation in `k[Q_t]`: `Y * X - (X * Y + X^2) ∈ F 3`. -/
lemma Y_X_comm_mem_F (t : ℕ) (ht : 2 ≤ t) :
    genElem k t ht 7 * genElem k t ht 6 -
      (genElem k t ht 6 * genElem k t ht 7 + genElem k t ht 6 ^ 2) ∈ F k t ht 3 := by
  set X : MonoidAlgebra k (Q t ht) := genElem k t ht 6
  set Y : MonoidAlgebra k (Q t ht) := genElem k t ht 7
  set N := 2 ^ (t - 1)
  have hXN : X ^ N = 0 := (genElem_pow_zero k t ht).2.1
  have hN2 : 2 ≤ N := by
    have : 1 ≤ t - 1 := by omega
    exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) this)
  have hx_eq : MonoidAlgebra.single (xGen t ht) (1 : k) = 1 + X := by simp [X, genElem]
  have hy_eq : MonoidAlgebra.single (yGen t ht) (1 : k) = 1 + Y := by simp [Y, genElem]
  have hxinv_eq : MonoidAlgebra.single (xGen t ht)⁻¹ (1 : k) =
      ∑ j ∈ Finset.range N, X ^ j := by
    have hprod : (1 + X) * (∑ j ∈ Finset.range N, X ^ j) = 1 := by
      have hgeom : ∀ m : ℕ, (1 + X) * (∑ j ∈ Finset.range m, X ^ j) = 1 + X ^ m := by
        intro m
        induction m with
        | zero => rw [Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero, char2_add_self]
        | succ m ih =>
          rw [Finset.sum_range_succ, mul_add, ih, add_mul, one_mul, ← pow_succ']
          rw [add_assoc, ← add_assoc (X ^ m), char2_add_self, zero_add]
      rw [hgeom N, hXN, add_zero]
    have hinv_mul : MonoidAlgebra.single (xGen t ht)⁻¹ (1 : k) * (1 + X) = 1 := by
      rw [← hx_eq, MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one]; rfl
    calc MonoidAlgebra.single (xGen t ht)⁻¹ (1 : k)
        = MonoidAlgebra.single (xGen t ht)⁻¹ 1 * ((1 + X) * ∑ j ∈ Finset.range N, X ^ j) := by
          rw [hprod, mul_one]
      _ = (MonoidAlgebra.single (xGen t ht)⁻¹ 1 * (1 + X)) * ∑ j ∈ Finset.range N, X ^ j := by
          rw [mul_assoc]
      _ = ∑ j ∈ Finset.range N, X ^ j := by rw [hinv_mul, one_mul]
  have hyx : (1 + Y) * (1 + X) = (∑ j ∈ Finset.range N, X ^ j) * (1 + Y) := by
    rw [← hy_eq, ← hx_eq, ← hxinv_eq, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, yGen_mul_xGen]
  have hsum_split : ∑ j ∈ Finset.range N, X ^ j =
      1 + X + ∑ j ∈ Finset.range (N - 2), X ^ (j + 2) := by
    have hN_eq : N = (N - 2) + 2 := by omega
    conv_lhs => rw [hN_eq, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [pow_zero, Nat.zero_add, pow_one]
    have hcongr : ∑ x ∈ Finset.range (N - 2), X ^ (x + 1 + 1) =
        ∑ x ∈ Finset.range (N - 2), X ^ (x + 2) := Finset.sum_congr rfl fun _ _ => rfl
    rw [hcongr]
    abel
  set tail := ∑ j ∈ Finset.range (N - 2), X ^ (j + 2)
  have hYX_alg : ∀ (a b c : MonoidAlgebra k (Q t ht)),
      (1 + b) * (1 + a) = (1 + a + c) * (1 + b) →
      b * a - (a * b + a ^ 2) = c * b + (c - a ^ 2) := by
    intro a b c hrel
    have h1 : 1 + a + b + b * a = 1 + a + c + b + a * b + c * b := by
      calc 1 + a + b + b * a = (1 + b) * (1 + a) := by noncomm_ring
        _ = (1 + a + c) * (1 + b) := hrel
        _ = 1 + a + c + b + a * b + c * b := by noncomm_ring
    have h2 : b * a = c + a * b + c * b := by
      calc b * a = (1 + a + b + b * a) - (1 + a + b) := by abel
        _ = (1 + a + c + b + a * b + c * b) - (1 + a + b) := by rw [h1]
        _ = c + a * b + c * b := by abel
    rw [h2, char2_sub_eq_add, char2_sub_eq_add]
    have hab : a * b + a * b = 0 := char2_add_self _
    calc c + a * b + c * b + (a * b + a ^ 2)
        = c * b + (c + a ^ 2) + (a * b + a * b) := by abel
      _ = c * b + (c + a ^ 2) := by rw [hab, add_zero]
  have hYX_eq : Y * X - (X * Y + X ^ 2) = tail * Y + (tail - X ^ 2) :=
    hYX_alg X Y tail (by rwa [hsum_split] at hyx)
  rw [hYX_eq]
  have hXpow : ∀ m : ℕ, X ^ m ∈ F k t ht m := fun m => by
    have hprod_eq : (List.map (genElem k t ht) (List.replicate m (6 : Fin 8))).prod = X ^ m := by
      rw [List.map_replicate, List.prod_replicate]
    rw [← hprod_eq]
    exact word_mem_F k t ht _ (by simp [genWeight])
  have htail2 : tail ∈ F k t ht 2 := by
    apply Submodule.sum_mem
    intro j _
    exact F_antitone k t ht (by omega) (hXpow (j + 2))
  have hY1 : Y ∈ F k t ht 1 := by
    simpa using word_mem_F k t ht [7] (by simp [genWeight] : 1 ≤ ([7].map genWeight).sum)
  have htailY : tail * Y ∈ F k t ht 3 :=
    F_antitone k t ht (by omega) (F_mul_mem k t ht htail2 hY1)
  have htail3 : tail - X ^ 2 ∈ F k t ht 3 := by
    by_cases hN2' : N = 2
    · have htail0 : tail = 0 := by simp [tail, hN2']
      have hX20 : X ^ 2 = 0 := by
        calc X ^ 2 = X ^ N := by rw [hN2']
          _ = 0 := hXN
      rw [htail0, hX20, sub_self]; exact Submodule.zero_mem _
    · have hN3 : 3 ≤ N := by omega
      have hsplit3 : tail = X ^ 2 + ∑ j ∈ Finset.range (N - 3), X ^ (j + 3) := by
        have hN_eq : N - 2 = (N - 3) + 1 := by omega
        dsimp only [tail]
        rw [hN_eq, Finset.sum_range_succ']
        simp only [Nat.zero_add]
        have hcongr : ∑ x ∈ Finset.range (N - 3), X ^ (x + 1 + 2) =
            ∑ x ∈ Finset.range (N - 3), X ^ (x + 3) := Finset.sum_congr rfl fun _ _ => rfl
        rw [hcongr, add_comm]
      rw [hsplit3, add_sub_cancel_left]
      apply Submodule.sum_mem
      intro j _
      exact F_antitone k t ht (by omega) (hXpow (j + 3))
  exact Submodule.add_mem _ htailY htail3

/-- Inversion count of a generator word in `Fin 8`. -/
private def invCount : List (Fin 8) → ℕ
  | [] => 0
  | a :: tl => (tl.filter fun b => decide (b < a)).length + invCount tl

/-- Bubble-sort modulo `F (W + 1)`: every generator word of weight `W` lies in `E W ⊔ F (W + 1)`. -/
lemma word_mem_E_sup_F (t : ℕ) (ht : 2 ≤ t) (l : List (Fin 8)) :
    (l.map (genElem k t ht)).prod ∈
      E k t ht (l.map genWeight).sum ⊔ F k t ht ((l.map genWeight).sum + 1) := by
  let numY (u : List (Fin 8)) : ℕ := u.count 7
  have main : ∀ m : ℕ, ∀ u : List (Fin 8), numY u = m →
      (u.map (genElem k t ht)).prod ∈
        E k t ht (u.map genWeight).sum ⊔ F k t ht ((u.map genWeight).sum + 1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
      have inner : ∀ inv : ℕ, ∀ u : List (Fin 8), numY u = m → invCount u = inv →
          (u.map (genElem k t ht)).prod ∈
            E k t ht (u.map genWeight).sum ⊔ F k t ht ((u.map genWeight).sum + 1) := by
        intro inv
        induction inv using Nat.strong_induction_on with
        | h inv ihinv =>
          intro u hnum hinv
          have hadj : (∃ p q : List (Fin 8), ∃ a b : Fin 8, b < a ∧ u = p ++ a :: b :: q) ∨
              u.Pairwise (· ≤ ·) := by
            clear hnum hinv ihm ihinv
            induction u with
            | nil => right; exact List.Pairwise.nil
            | cons a tl ih =>
              rcases ih with ⟨p, q, x, y, hxy, rfl⟩ | hpw
              · left; exact ⟨a :: p, q, x, y, hxy, rfl⟩
              · cases tl with
                | nil => right; simp
                | cons b tl' =>
                  by_cases hba : b < a
                  · left; exact ⟨[], tl', a, b, hba, rfl⟩
                  · right
                    have hab : a ≤ b := not_lt.mp hba
                    rw [List.pairwise_cons] at hpw ⊢
                    exact ⟨fun z hz => by
                      rcases List.mem_cons.mp hz with rfl | hz'
                      · exact hab
                      · exact hab.trans (hpw.1 z hz'),
                      List.pairwise_cons.mpr hpw⟩
          rcases hadj with ⟨p, q, a, b, hba, rfl⟩ | hsorted
          · let u₁ := p ++ b :: a :: q
            have hw_u₁ : (u₁.map genWeight).sum = ((p ++ a :: b :: q).map genWeight).sum := by
              simp only [u₁, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
              ring
            have hnum_u₁ : numY u₁ = m := by
              rw [← hnum]
              simp only [numY, u₁, List.count_append, List.count_cons]
              ring
            have hinv_u₁ : invCount u₁ < inv := by
              rw [← hinv]
              have hinv_swap : ∀ (p q : List (Fin 8)) (a b : Fin 8), b < a →
                  invCount (p ++ b :: a :: q) + 1 = invCount (p ++ a :: b :: q) := by
                intro p q a b hba
                induction p with
                | nil =>
                  simp only [List.nil_append, invCount]
                  have hlt1 : decide (b < a) = true := decide_eq_true hba
                  have hlt2 : decide (a < b) = false := decide_eq_false (not_lt.mpr (le_of_lt hba))
                  simp only [List.filter_cons, hlt1, hlt2, ↓reduceIte, Bool.false_eq_true,
                    List.length_cons]
                  omega
                | cons c tl ihp =>
                  simp only [List.cons_append, invCount]
                  have hfilt : ((tl ++ b :: a :: q).filter fun x => decide (x < c)).length =
                      ((tl ++ a :: b :: q).filter fun x => decide (x < c)).length := by
                    simp only [List.filter_append, List.filter_cons, List.length_append]
                    cases hbc : decide (b < c) <;> cases hac : decide (a < c) <;>
                      simp [hbc, hac] <;> omega
                  omega
              have := hinv_swap p q a b hba
              dsimp only [u₁]
              omega
            have hmem_u₁ : (u₁.map (genElem k t ht)).prod ∈
                E k t ht ((p ++ a :: b :: q).map genWeight).sum ⊔
                F k t ht (((p ++ a :: b :: q).map genWeight).sum + 1) := by
              rw [← hw_u₁]
              exact ihinv (invCount u₁) hinv_u₁ u₁ hnum_u₁ rfl
            by_cases hYX : b = 6 ∧ a = 7
            · obtain ⟨rfl, rfl⟩ := hYX
              let u₂ := p ++ 6 :: 6 :: q
              have hw_u₂ : (u₂.map genWeight).sum = ((p ++ 7 :: 6 :: q).map genWeight).sum := by
                simp only [u₂, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
                  genWeight]
              have hnum_u₂ : numY u₂ < m := by
                rw [← hnum]
                have h67 : (6 : Fin 8) ≠ 7 := by decide
                simp only [numY, u₂, List.count_append, List.count_cons, beq_self_eq_true,
                  beq_iff_eq, h67, ↓reduceIte]
                omega
              have hmem_u₂ : (u₂.map (genElem k t ht)).prod ∈
                  E k t ht ((p ++ 7 :: 6 :: q).map genWeight).sum ⊔
                  F k t ht (((p ++ 7 :: 6 :: q).map genWeight).sum + 1) := by
                rw [← hw_u₂]
                exact ihm (numY u₂) hnum_u₂ u₂ rfl
              have herr : (p.map (genElem k t ht)).prod *
                  (genElem k t ht 7 * genElem k t ht 6 -
                    (genElem k t ht 6 * genElem k t ht 7 + genElem k t ht 6 ^ 2)) *
                  (q.map (genElem k t ht)).prod ∈
                  F k t ht (((p ++ 7 :: 6 :: q).map genWeight).sum + 1) := by
                have hpF := word_mem_F k t ht p le_rfl
                have hqF := word_mem_F k t ht q le_rfl
                have hmid := Y_X_comm_mem_F k t ht
                have hprod := F_mul_mem k t ht (F_mul_mem k t ht hpF hmid) hqF
                refine F_antitone k t ht ?_ hprod
                simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, genWeight]
                omega
              have hdecomp : ((p ++ 7 :: 6 :: q).map (genElem k t ht)).prod =
                  (u₁.map (genElem k t ht)).prod + (u₂.map (genElem k t ht)).prod +
                  (p.map (genElem k t ht)).prod *
                    (genElem k t ht 7 * genElem k t ht 6 -
                      (genElem k t ht 6 * genElem k t ht 7 + genElem k t ht 6 ^ 2)) *
                    (q.map (genElem k t ht)).prod := by
                simp only [u₁, u₂, List.map_append, List.map_cons, List.prod_append, List.prod_cons, sq]
                noncomm_ring
              rw [hdecomp]
              exact Submodule.add_mem _ (Submodule.add_mem _ hmem_u₁ hmem_u₂)
                (Submodule.mem_sup_right herr)
            · have herr : (p.map (genElem k t ht)).prod *
                  (genElem k t ht a * genElem k t ht b - genElem k t ht b * genElem k t ht a) *
                  (q.map (genElem k t ht)).prod ∈
                  F k t ht (((p ++ a :: b :: q).map genWeight).sum + 1) := by
                have hpF := word_mem_F k t ht p le_rfl
                have hqF := word_mem_F k t ht q le_rfl
                have hmid := gen_comm_mem_F k t ht b a hba hYX
                have hprod := F_mul_mem k t ht (F_mul_mem k t ht hpF hmid) hqF
                refine F_antitone k t ht ?_ hprod
                simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
                omega
              have hdecomp : ((p ++ a :: b :: q).map (genElem k t ht)).prod =
                  (u₁.map (genElem k t ht)).prod +
                  (p.map (genElem k t ht)).prod *
                    (genElem k t ht a * genElem k t ht b - genElem k t ht b * genElem k t ht a) *
                    (q.map (genElem k t ht)).prod := by
                simp only [u₁, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
                noncomm_ring
              rw [hdecomp]
              exact Submodule.add_mem _ hmem_u₁ (Submodule.mem_sup_right herr)
          · have hsorted_eq : u =
                List.replicate (u.count 0) 0 ++ List.replicate (u.count 1) 1 ++
                List.replicate (u.count 2) 2 ++ List.replicate (u.count 3) 3 ++
                List.replicate (u.count 4) 4 ++ List.replicate (u.count 5) 5 ++
                List.replicate (u.count 6) 6 ++ List.replicate (u.count 7) 7 := by
              have haux : ∀ (d : ℕ) (v : List (Fin 8)), v.Pairwise (· ≤ ·) →
                  (∀ x ∈ v, d ≤ x.val) →
                  v = ((List.range (8 - d)).map fun j =>
                    if h : d + j < 8 then List.replicate (v.count ⟨d + j, h⟩) ⟨d + j, h⟩ else []).flatten := by
                intro d
                induction hrem : 8 - d generalizing d with
                | zero =>
                  intro v _ hv
                  cases v with
                  | nil => simp
                  | cons x _ => have := hv x (by simp); have := x.isLt; omega
                | succ rem ih =>
                  intro v hpw hv
                  have hd8 : d < 8 := by omega
                  let a : Fin 8 := ⟨d, hd8⟩
                  have hsplit : v = List.replicate (v.count a) a ++ v.dropWhile (· == a) := by
                    clear ih hrem
                    induction v with
                    | nil => simp
                    | cons x tl ihv =>
                      rw [List.pairwise_cons] at hpw
                      have hxge : a ≤ x := hv x (by simp)
                      by_cases hxa : x = a
                      · subst hxa
                        simp only [List.count_cons_self, List.replicate_succ, List.dropWhile_cons,
                          beq_self_eq_true, ↓reduceIte, List.cons_append]
                        congr 1
                        exact ihv hpw.2 fun y hy => hv y (List.mem_cons_of_mem _ hy)
                      · have hlt : a < x := lt_of_le_of_ne hxge (Ne.symm hxa)
                        have hnotmem : a ∉ x :: tl := by
                          intro hmem
                          rcases List.mem_cons.mp hmem with rfl | hmem'
                          · exact hxa rfl
                          · exact not_le.mpr hlt (hpw.1 a hmem')
                        have hcnt0 : (x :: tl).count a = 0 := List.count_eq_zero.mpr hnotmem
                        have hbeq : (x == a) = false := beq_false_of_ne hxa
                        simp [hcnt0, hbeq]
                  have hdrop_ne : ∀ (w : List (Fin 8)) (y : Fin 8) (ys : List (Fin 8)),
                      w.dropWhile (· == a) = y :: ys → y ≠ a := by
                    intro w y ys
                    induction w with
                    | nil => simp
                    | cons z zs ihz =>
                      simp only [List.dropWhile_cons]
                      split_ifs with hza
                      · exact ihz
                      · intro hcons
                        have hyz : z = y := (List.cons.inj hcons).1
                        subst hyz
                        simpa using hza
                  have hrest_pw : (v.dropWhile (· == a)).Pairwise (· ≤ ·) :=
                    hpw.sublist (List.dropWhile_suffix _).sublist
                  have hrest_gt : ∀ x ∈ v.dropWhile (· == a), d + 1 ≤ x.val := by
                    intro x hx
                    have hxv : x ∈ v := (List.dropWhile_suffix _).subset hx
                    have hxge : d ≤ x.val := hv x hxv
                    have hxne : x ≠ a := by
                      cases hrest : v.dropWhile (· == a) with
                      | nil => rw [hrest] at hx; simp at hx
                      | cons y ys =>
                        have hy_ne : y ≠ a := hdrop_ne v y ys hrest
                        have hyge : d ≤ y.val := hv y ((List.dropWhile_suffix _).subset (by rw [hrest]; simp))
                        have hylt : a < y := lt_of_le_of_ne hyge (Ne.symm hy_ne)
                        rw [hrest] at hx hrest_pw
                        rcases List.mem_cons.mp hx with rfl | hx'
                        · exact hy_ne
                        · exact ne_of_gt (lt_of_lt_of_le hylt ((List.pairwise_cons.mp hrest_pw).1 x hx'))
                    have : x.val ≠ d := fun h => hxne (Fin.ext h)
                    omega
                  have hrest_eq := ih (d + 1) (by omega) (v.dropWhile (· == a)) hrest_pw hrest_gt
                  have hcnt_rest : ∀ b : Fin 8, b ≠ a → (v.dropWhile (· == a)).count b = v.count b := by
                    intro b hb
                    conv_rhs => rw [hsplit]
                    rw [List.count_append, List.count_replicate]
                    have hba' : (a == b) = false := beq_false_of_ne hb.symm
                    simp [hba']
                  have hrange_succ : ∀ n : ℕ,
                      List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
                    intro n
                    induction n with
                    | zero => rfl
                    | succ n ihn =>
                      conv_lhs => rw [List.range_succ, ihn]
                      conv_rhs => rw [List.range_succ, List.map_append]
                      rfl
                  conv_lhs => rw [hsplit, hrest_eq]
                  rw [hrange_succ, List.map_cons, List.flatten_cons]
                  have hhead : (if h : d + 0 < 8 then
                      List.replicate (v.count ⟨d + 0, h⟩) ⟨d + 0, h⟩ else []) =
                      List.replicate (v.count a) a := dif_pos hd8
                  rw [hhead]
                  congr 1
                  simp only [List.map_map]
                  congr 1
                  refine List.map_congr_left fun j _ => ?_
                  simp only [Function.comp_apply]
                  have heq_idx : d + (j + 1) = d + 1 + j := by omega
                  simp only [heq_idx]
                  split_ifs with h8
                  · rw [hcnt_rest ⟨d + 1 + j, h8⟩ (fun h => by
                      have := congrArg Fin.val h; dsimp [a] at this; omega)]
                  · rfl
              have h0 := haux 0 u hsorted (fun _ _ => Nat.zero_le _)
              simpa [List.range_succ, List.append_assoc] using h0
            have hprod_eq : (u.map (genElem k t ht)).prod =
                ordMonom k t ht (fun i => u.count i.castSucc.castSucc) (u.count 6) (u.count 7) := by
              conv_lhs => rw [hsorted_eq]
              simp [ordMonom, mul_assoc]
            have hw_eq : (u.map genWeight).sum =
                monomWeight (fun i => u.count i.castSucc.castSucc) (u.count 6) (u.count 7) := by
              conv_lhs => rw [hsorted_eq]
              have hc : (0 : Fin 6).castSucc.castSucc = (0 : Fin 8) ∧
                  (1 : Fin 6).castSucc.castSucc = (1 : Fin 8) ∧
                  (2 : Fin 6).castSucc.castSucc = (2 : Fin 8) ∧
                  (3 : Fin 6).castSucc.castSucc = (3 : Fin 8) ∧
                  (4 : Fin 6).castSucc.castSucc = (4 : Fin 8) ∧
                  (5 : Fin 6).castSucc.castSucc = (5 : Fin 8) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
              simp only [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
                smul_eq_mul, genWeight, monomWeight, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1,
                hc.2.2.2.2.1, hc.2.2.2.2.2]
              ring
            rw [hprod_eq, hw_eq]
            by_cases hbound : (∀ i : Fin 6, u.count i.castSucc.castSucc < 2 ^ (t - 2)) ∧
                u.count 6 < 2 ^ (t - 1) ∧ u.count 7 < 2 ^ (t - 1)
            · obtain ⟨hc, ha, hb⟩ := hbound
              let p : MonomIdx t := (fun i => ⟨u.count i.castSucc.castSucc, hc i⟩,
                ⟨u.count 6, ha⟩, ⟨u.count 7, hb⟩)
              exact Submodule.mem_sup_left (Submodule.subset_span ⟨p, le_rfl, rfl⟩)
            · have hzero : ordMonom k t ht (fun i => u.count i.castSucc.castSucc) (u.count 6) (u.count 7) = 0 := by
                obtain ⟨hz0, hx0, hy0⟩ := genElem_pow_zero k t ht
                have hpow0 : ∀ (x : MonoidAlgebra k (Q t ht)) (m n : ℕ), x ^ m = 0 → m ≤ n → x ^ n = 0 := by
                  intro x m n hx hmn
                  rw [← Nat.add_sub_of_le hmn, pow_add, hx, zero_mul]
                push Not at hbound
                by_cases hc : ∀ i : Fin 6, u.count i.castSucc.castSucc < 2 ^ (t - 2)
                · by_cases ha : u.count 6 < 2 ^ (t - 1)
                  · have hb := hbound hc ha
                    simp [ordMonom, hpow0 _ _ _ hy0 hb]
                  · simp [ordMonom, hpow0 _ _ _ hx0 (not_lt.mp ha)]
                · push Not at hc
                  obtain ⟨i, hi⟩ := hc
                  have hile : 2 ^ (t - 2) ≤ u.count i.castSucc.castSucc := hi
                  fin_cases i
                  · have h0 : genElem k t ht 0 ^ u.count (0 : Fin 6).castSucc.castSucc = 0 :=
                      hpow0 _ _ _ (hz0 0) hile
                    rw [ordMonom, h0]; simp
                  · have h1 : genElem k t ht 1 ^ u.count (1 : Fin 6).castSucc.castSucc = 0 :=
                      hpow0 _ _ _ (hz0 1) hile
                    rw [ordMonom, h1]; simp
                  · have h2 : genElem k t ht 2 ^ u.count (2 : Fin 6).castSucc.castSucc = 0 :=
                      hpow0 _ _ _ (hz0 2) hile
                    rw [ordMonom, h2]; simp
                  · have h3 : genElem k t ht 3 ^ u.count (3 : Fin 6).castSucc.castSucc = 0 :=
                      hpow0 _ _ _ (hz0 3) hile
                    rw [ordMonom, h3]; simp
                  · have h4 : genElem k t ht 4 ^ u.count (4 : Fin 6).castSucc.castSucc = 0 :=
                      hpow0 _ _ _ (hz0 4) hile
                    rw [ordMonom, h4]; simp
                  · have h5 : genElem k t ht 5 ^ u.count (5 : Fin 6).castSucc.castSucc = 0 :=
                      hpow0 _ _ _ (hz0 5) hile
                    rw [ordMonom, h5]; simp
              rw [hzero]
              exact Submodule.zero_mem _
      exact fun u hnum => inner (invCount u) u hnum rfl
  exact main (numY l) l rfl

/-- **Main filtration theorem**: `F k t ht s = E k t ht s` for all `s : ℕ`. -/
theorem F_eq_E (t : ℕ) (ht : 2 ≤ t) (s : ℕ) : F k t ht s = E k t ht s := by
  obtain ⟨S, hS⟩ := F_exists_eq_bot k t ht
  have hle : ∀ d : ℕ, F k t ht (S - d) ≤ E k t ht (S - d) := by
    intro d
    induction d with
    | zero => rw [Nat.sub_zero, hS]; exact bot_le
    | succ d ih =>
      by_cases hSd : S ≤ d
      · have : S - (d + 1) = S - d := by omega
        rw [this]; exact ih
      · have hsucc : S - (d + 1) + 1 = S - d := by omega
        rw [F, Submodule.span_le]
        rintro _ ⟨l, hl, rfl⟩
        have hmem := word_mem_E_sup_F k t ht l
        have h1 : E k t ht (l.map genWeight).sum ≤ E k t ht (S - (d + 1)) :=
          E_antitone k t ht hl
        have h2 : F k t ht ((l.map genWeight).sum + 1) ≤ E k t ht (S - (d + 1)) := by
          calc F k t ht ((l.map genWeight).sum + 1)
              ≤ F k t ht (S - (d + 1) + 1) := F_antitone k t ht (Nat.add_le_add_right hl 1)
            _ = F k t ht (S - d) := by rw [hsucc]
            _ ≤ E k t ht (S - d) := ih
            _ ≤ E k t ht (S - (d + 1)) := E_antitone k t ht (by omega)
        exact (sup_le h1 h2) hmem
  apply le_antisymm
  · by_cases hsS : s ≤ S
    · have := hle (S - s)
      rwa [Nat.sub_sub_self hsS] at this
    · exact le_trans (F_antitone k t ht (by omega)) (hS ▸ bot_le)
  · exact E_le_F k t ht s

/-! ### 4. Graded comparison with `OrePoly k` below weight `2^(t-1)` -/

/-- Exponent vector in `Fin 7 →₀ ℕ` corresponding to `p : MonomIdx t`. -/
noncomputable def idxToExp {t : ℕ} (p : MonomIdx t) : Fin 7 →₀ ℕ :=
  Finsupp.single (0 : Fin 7) (p.1 0).val + Finsupp.single 1 (p.1 1).val +
  Finsupp.single 2 (p.1 2).val + Finsupp.single 3 (p.1 3).val +
  Finsupp.single 4 (p.1 4).val + Finsupp.single 5 (p.1 5).val +
  Finsupp.single 6 p.2.1.val

lemma idxToExp_apply {t : ℕ} (p : MonomIdx t) :
    (∀ i : Fin 6, idxToExp p i.castSucc = (p.1 i).val) ∧ idxToExp p 6 = p.2.1.val := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [idxToExp]
  · simp [idxToExp]

lemma idxToExp_weight {t : ℕ} (p : MonomIdx t) :
    polyWeight (idxToExp p) + p.2.2.val = idxWeight p := by
  simp [polyWeight, idxWeight, monomWeight, idxToExp]

/-- The monomial in `OrePoly k` corresponding to `p : MonomIdx t`. -/
noncomputable def idxToOre {t : ℕ} (p : MonomIdx t) : OrePoly k :=
  Polynomial.monomial p.2.2.val (MvPolynomial.monomial (idxToExp p) 1)

lemma isWeightedHomog_idxToOre {t : ℕ} (p : MonomIdx t) :
    IsWeightedHomog k (idxWeight p) (idxToOre k p) := by
  intro j e he
  rw [MvPolynomial.mem_support_iff] at he
  by_cases hjb : j = p.2.2.val
  · subst hjb
    simp only [idxToOre, Polynomial.coeff_monomial, ↓reduceIte, MvPolynomial.coeff_monomial] at he
    have heq : idxToExp p = e := by by_contra hne; exact he (if_neg hne)
    rw [← heq, idxToExp_weight]
  · simp [idxToOre, Polynomial.coeff_monomial, Ne.symm hjb] at he

/-- Linear evaluation map `BasePoly k →ₗ[k] k[Q_t]`. -/
noncomputable def evalBase (t : ℕ) (ht : 2 ≤ t) : BasePoly k →ₗ[k] MonoidAlgebra k (Q t ht) where
  toFun P := ∑ e ∈ P.support, P.coeff e •
    ordMonom k t ht (fun i => e i.castSucc) (e 6) 0
  map_add' P Q := by
    have h1 : P.support ⊆ P.support ∪ Q.support := Finset.subset_union_left
    have h2 : Q.support ⊆ P.support ∪ Q.support := Finset.subset_union_right
    have h3 : (P + Q).support ⊆ P.support ∪ Q.support := MvPolynomial.support_add
    rw [Finset.sum_subset h3 (fun e _ he => by rw [MvPolynomial.notMem_support_iff.mp he, zero_smul]),
      Finset.sum_subset h1 (fun e _ he => by rw [MvPolynomial.notMem_support_iff.mp he, zero_smul]),
      Finset.sum_subset h2 (fun e _ he => by rw [MvPolynomial.notMem_support_iff.mp he, zero_smul]),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul]
  map_smul' r P := by
    rw [RingHom.id_apply, Finset.smul_sum]
    have hsub : (r • P).support ⊆ P.support := by
      intro e he
      rw [MvPolynomial.mem_support_iff] at he ⊢
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply] at he
      exact fun h => he (by rw [h, smul_zero])
    rw [Finset.sum_subset hsub (fun e _ he => by rw [MvPolynomial.notMem_support_iff.mp he, zero_smul])]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, smul_smul]

lemma evalBase_monomial (t : ℕ) (ht : 2 ≤ t) (e : Fin 7 →₀ ℕ) (c : k) :
    evalBase k t ht (MvPolynomial.monomial e c) =
      c • ordMonom k t ht (fun i => e i.castSucc) (e 6) 0 := by
  change ∑ e' ∈ (MvPolynomial.monomial e c).support,
      (MvPolynomial.monomial e c).coeff e' •
        ordMonom k t ht (fun i => e' i.castSucc) (e' 6) 0 = _
  by_cases hc : c = 0
  · subst hc; simp
  · have hsupp : (MvPolynomial.monomial e c).support = {e} :=
      Finsupp.support_single_ne_zero e hc
    rw [hsupp, Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]

noncomputable def evalOre (t : ℕ) (ht : 2 ≤ t) : OrePoly k →ₗ[k] MonoidAlgebra k (Q t ht) where
  toFun P := P.sum fun b a => evalBase k t ht a * genElem k t ht 7 ^ b
  map_add' P Q := by
    rw [Polynomial.sum_add_index]
    · intro _; simp
    · intro _ _ _; rw [map_add, add_mul]
  map_smul' c P := by
    rw [Polynomial.sum_def, Polynomial.sum_def, RingHom.id_apply, Finset.smul_sum]
    have hsub : (c • P).support ⊆ P.support := by
      intro b hb
      rw [Polynomial.mem_support_iff] at hb ⊢
      rw [Polynomial.coeff_smul] at hb
      exact fun h => hb (by rw [h, smul_zero])
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Polynomial.coeff_smul, map_smul, smul_mul_assoc]
    · intro b _ hb
      rw [Polynomial.notMem_support_iff.mp hb, map_zero, zero_mul]

private lemma orePoly_eq_sum (P : OrePoly k) :
    P = ∑ b ∈ P.support, ∑ e ∈ (P.coeff b).support,
      Polynomial.monomial b (MvPolynomial.monomial e ((P.coeff b).coeff e)) := by
  ext b e
  rw [Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
  by_cases hb : b ∈ P.support
  · rw [Finset.sum_eq_single b]
    · rw [Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
      by_cases he : e ∈ (P.coeff b).support
      · rw [Finset.sum_eq_single e]
        · simp [Polynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        · intro e' _ hne; simp [Polynomial.coeff_monomial, MvPolynomial.coeff_monomial, hne]
        · intro h; exact absurd he h
      · rw [MvPolynomial.notMem_support_iff.mp he, Finset.sum_eq_zero]
        intro e' he'
        simp [Polynomial.coeff_monomial, MvPolynomial.coeff_monomial,
          ne_of_mem_of_not_mem he' he]
    · intro b' _ hne; simp [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hne]
    · intro h; exact absurd hb h
  · rw [Polynomial.notMem_support_iff.mp hb, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      Finset.sum_eq_zero]
    intro b' hb'
    simp [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, ne_of_mem_of_not_mem hb' hb]

lemma evalOre_monomial_term (t : ℕ) (ht : 2 ≤ t) (e : Fin 7 →₀ ℕ) (c : k) (b : ℕ) :
    evalOre k t ht (Polynomial.monomial b (MvPolynomial.monomial e c)) =
      c • ordMonom k t ht (fun i => e i.castSucc) (e 6) b := by
  change ∑ b' ∈ (Polynomial.monomial b (MvPolynomial.monomial e c)).support,
      evalBase k t ht ((Polynomial.monomial b (MvPolynomial.monomial e c)).coeff b') *
        genElem k t ht 7 ^ b' = _
  by_cases hc : c = 0
  · subst hc; simp
  · have hne : MvPolynomial.monomial e c ≠ (0 : BasePoly k) := fun h =>
      hc (by simpa [MvPolynomial.coeff_monomial] using congrArg (fun p : BasePoly k => p.coeff e) h)
    rw [Polynomial.support_monomial b hne, Finset.sum_singleton, Polynomial.coeff_monomial,
      if_pos rfl, evalBase_monomial, smul_mul_assoc]
    congr 1; simp [ordMonom]

lemma evalOre_idxToOre (t : ℕ) (ht : 2 ≤ t) (p : MonomIdx t) :
    evalOre k t ht (idxToOre k p) = basisMonom k t ht p := by
  rw [idxToOre, evalOre_monomial_term, one_smul]
  simp only [basisMonom, (idxToExp_apply p).1, (idxToExp_apply p).2]

/-- Below the truncation threshold `d < 2^(t-1)`, `evalOre` is injective modulo `E (d + 1)`. -/
theorem evalOre_eq_zero_of_mem_E_succ (t : ℕ) (ht : 2 ≤ t) {d : ℕ} (hd : d < 2 ^ (t - 1))
    {P : OrePoly k} (hP : IsWeightedHomog k d P) (hmem : evalOre k t ht P ∈ E k t ht (d + 1)) :
    P = 0 := by
  let f (p : MonomIdx t) : k := (P.coeff p.2.2.val).coeff (idxToExp p)
  have hP_eq : P = ∑ p : MonomIdx t, f p • idxToOre k p := by
    ext b e
    rw [Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
    by_cases hbound : (∀ i : Fin 6, e i.castSucc < 2 ^ (t - 2)) ∧ e 6 < 2 ^ (t - 1) ∧ b < 2 ^ (t - 1)
    · obtain ⟨hc, ha, hb⟩ := hbound
      let p₀ : MonomIdx t := (fun i => ⟨e i.castSucc, hc i⟩, ⟨e 6, ha⟩, ⟨b, hb⟩)
      have hp₀_exp : idxToExp p₀ = e := by ext j; fin_cases j <;> simp [idxToExp, p₀]
      rw [Finset.sum_eq_single p₀]
      · simp [idxToOre, p₀, hp₀_exp, f, Polynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      · intro p _ hne
        simp only [Polynomial.coeff_smul, idxToOre, Polynomial.coeff_monomial,
          AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]
        by_cases hjb : p.2.2.val = b
        · rw [if_pos hjb]
          change f p • (MvPolynomial.monomial (idxToExp p) (1 : k)).coeff e = 0
          rw [MvPolynomial.coeff_monomial]
          have hne_exp : idxToExp p ≠ e := by
            intro hexp; apply hne
            refine Prod.ext (funext fun i => Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext hjb))
            · rw [← (idxToExp_apply p).1 i, hexp]
            · rw [← (idxToExp_apply p).2, hexp]
          rw [if_neg hne_exp, smul_zero]
        · rw [if_neg hjb, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, smul_zero]
      · intro h; exact absurd (Finset.mem_univ p₀) h
    · have hzero_lhs : (P.coeff b).coeff e = 0 := by
        by_contra hne
        have hw := hP b e (MvPolynomial.mem_support_iff.mpr hne)
        have h2pow : 2 * 2 ^ (t - 2) = 2 ^ (t - 1) := by rw [← pow_succ']; congr 1; omega
        apply hbound
        refine ⟨fun i => ?_, ?_, ?_⟩
        · dsimp only [polyWeight] at hw
          fin_cases i
          · exact (by omega : e 0 < 2 ^ (t - 2))
          · exact (by omega : e 1 < 2 ^ (t - 2))
          · exact (by omega : e 2 < 2 ^ (t - 2))
          · exact (by omega : e 3 < 2 ^ (t - 2))
          · exact (by omega : e 4 < 2 ^ (t - 2))
          · exact (by omega : e 5 < 2 ^ (t - 2))
        · dsimp only [polyWeight] at hw; omega
        · dsimp only [polyWeight] at hw; omega
      rw [hzero_lhs, Finset.sum_eq_zero]
      intro p _
      simp only [Polynomial.coeff_smul, idxToOre, Polynomial.coeff_monomial,
        AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]
      by_cases hjb : p.2.2.val = b
      · rw [if_pos hjb]
        change f p • (MvPolynomial.monomial (idxToExp p) (1 : k)).coeff e = 0
        rw [MvPolynomial.coeff_monomial]
        have hne_exp : idxToExp p ≠ e := by
          intro hexp; apply hbound
          refine ⟨fun i => ?_, ?_, hjb ▸ p.2.2.isLt⟩
          · rw [← hexp, (idxToExp_apply p).1 i]; exact (p.1 i).isLt
          · rw [← hexp, (idxToExp_apply p).2]; exact p.2.1.isLt
        rw [if_neg hne_exp, smul_zero]
      · rw [if_neg hjb, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, smul_zero]
  have hevalP : evalOre k t ht P = ∑ p : MonomIdx t, f p • basisMonom k t ht p := by
    conv_lhs => rw [hP_eq]
    simp [map_sum, map_smul, evalOre_idxToOre]
  obtain ⟨g, hg, hmem_eq⟩ := (mem_E_iff k t ht (d + 1) _).mp hmem
  have hdiff : ∑ p : MonomIdx t, (f p - g p) • basisMonom k t ht p = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← hevalP, ← hmem_eq, sub_self]
  have hfg : ∀ p : MonomIdx t, f p = g p := fun p =>
    sub_eq_zero.mp ((linearIndependent_iff'.mp (basisMonom_linearIndependent k t ht))
      Finset.univ (fun p => f p - g p) hdiff p (Finset.mem_univ p))
  have hf0 : ∀ p : MonomIdx t, f p = 0 := by
    intro p
    by_contra hfp
    have hw1 : idxWeight p = d := by
      rw [← idxToExp_weight p]
      exact hP p.2.2.val (idxToExp p) (MvPolynomial.mem_support_iff.mpr hfp)
    have hw2 : d + 1 ≤ idxWeight p := hg p (hfg p ▸ hfp)
    omega
  rw [hP_eq]
  simp [hf0]

/-- Every `u ∈ E d` has a weighted-homogeneous leading symbol `P` of weight `d` modulo `E (d + 1)`. -/
lemma exists_leading_ore (t : ℕ) (ht : 2 ≤ t) (d : ℕ) {u : MonoidAlgebra k (Q t ht)}
    (hu : u ∈ E k t ht d) :
    ∃ P : OrePoly k, IsWeightedHomog k d P ∧ u - evalOre k t ht P ∈ E k t ht (d + 1) := by
  classical
  obtain ⟨c, hc, rfl⟩ := (mem_E_iff k t ht d u).mp hu
  let P : OrePoly k :=
    ∑ p ∈ Finset.univ.filter (fun p : MonomIdx t => idxWeight p = d), c p • idxToOre k p
  refine ⟨P, ?_, ?_⟩
  · have hsum_hom : ∀ s : Finset (MonomIdx t),
        (∀ p ∈ s, idxWeight p = d) →
        IsWeightedHomog k d (∑ p ∈ s, c p • idxToOre k p) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simpa using isWeightedHomog_zero k d
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        apply isWeightedHomog_add
        · apply isWeightedHomog_smul
          rw [← hs a (Finset.mem_insert_self a s)]
          exact isWeightedHomog_idxToOre k a
        · exact ih fun p hp => hs p (Finset.mem_insert_of_mem hp)
    exact hsum_hom _ fun p hp => (Finset.mem_filter.mp hp).2
  · have heval : evalOre k t ht P =
        ∑ p ∈ Finset.univ.filter (fun p : MonomIdx t => idxWeight p = d), c p • basisMonom k t ht p := by
      simp [P, map_sum, map_smul, evalOre_idxToOre]
    rw [heval]
    have hsub : (∑ p : MonomIdx t, c p • basisMonom k t ht p) -
        ∑ p ∈ Finset.univ.filter (fun p : MonomIdx t => idxWeight p = d), c p • basisMonom k t ht p =
        ∑ p ∈ Finset.univ.filter (fun p : MonomIdx t => idxWeight p ≠ d), c p • basisMonom k t ht p := by
      have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : MonomIdx t => idxWeight p = d) (fun p => c p • basisMonom k t ht p))
      rw [← hpart]; abel
    rw [hsub]
    apply Submodule.sum_mem
    intro p hp
    by_cases hcp : c p = 0
    · simp [hcp]
    · have hge : d ≤ idxWeight p := hc p hcp
      have hne : idxWeight p ≠ d := (Finset.mem_filter.mp hp).2
      exact Submodule.smul_mem _ (c p) (Submodule.subset_span ⟨p, by omega, rfl⟩)

/-- Power commutator helper: `g_j ^ m * g_i ^ n - g_i ^ n * g_j ^ m ∈ F (w_j*m + w_i*n + 1)`. -/
private lemma gen_pow_comm_mem_F (t : ℕ) (ht : 2 ≤ t) (i j : Fin 8) (hij : i < j)
    (hnotYX : ¬ (i = 6 ∧ j = 7)) (m n : ℕ) :
    genElem k t ht j ^ m * genElem k t ht i ^ n -
    genElem k t ht i ^ n * genElem k t ht j ^ m ∈
      F k t ht (genWeight j * m + genWeight i * n + 1) := by
  have hpowF : ∀ (r : Fin 8) (a : ℕ), genElem k t ht r ^ a ∈ F k t ht (genWeight r * a) := by
    intro r a
    have hprod : (List.replicate a r |>.map (genElem k t ht)).prod = genElem k t ht r ^ a := by simp
    rw [← hprod]
    exact word_mem_F k t ht _ (by simp [mul_comm])
  have h1 : ∀ n : ℕ, genElem k t ht j * genElem k t ht i ^ n -
      genElem k t ht i ^ n * genElem k t ht j ∈ F k t ht (genWeight j + genWeight i * n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hdecomp : genElem k t ht j * genElem k t ht i ^ (n + 1) -
          genElem k t ht i ^ (n + 1) * genElem k t ht j =
          (genElem k t ht j * genElem k t ht i ^ n - genElem k t ht i ^ n * genElem k t ht j) *
            genElem k t ht i +
          genElem k t ht i ^ n *
            (genElem k t ht j * genElem k t ht i - genElem k t ht i * genElem k t ht j) := by
        rw [pow_succ]; noncomm_ring
      rw [hdecomp]
      apply Submodule.add_mem
      · have h1i : genElem k t ht i ∈ F k t ht (genWeight i) := by
          simpa using hpowF i 1
        refine F_antitone k t ht (by rw [mul_add, mul_one]; omega)
          (F_mul_mem k t ht ih h1i)
      · refine F_antitone k t ht (by rw [mul_add, mul_one]; omega)
          (F_mul_mem k t ht (hpowF i n) (gen_comm_mem_F k t ht i j hij hnotYX))
  induction m with
  | zero => simp
  | succ m ih =>
    have hdecomp : genElem k t ht j ^ (m + 1) * genElem k t ht i ^ n -
        genElem k t ht i ^ n * genElem k t ht j ^ (m + 1) =
        genElem k t ht j ^ m *
          (genElem k t ht j * genElem k t ht i ^ n - genElem k t ht i ^ n * genElem k t ht j) +
        (genElem k t ht j ^ m * genElem k t ht i ^ n - genElem k t ht i ^ n * genElem k t ht j ^ m) *
          genElem k t ht j := by
      rw [pow_succ]; noncomm_ring
    rw [hdecomp]
    apply Submodule.add_mem
    · refine F_antitone k t ht (by rw [mul_add, mul_one]; omega)
        (F_mul_mem k t ht (hpowF j m) (h1 n))
    · have h1j : genElem k t ht j ∈ F k t ht (genWeight j) := by
        simpa using hpowF j 1
      refine F_antitone k t ht (by rw [mul_add, mul_one]; omega)
        (F_mul_mem k t ht ih h1j)

/-- Key `Y * X^a` commutator modulo `F (a + 2)`:
`Y * X^a - (X^a * Y + (if a % 2 = 1 then X^(a+1) else 0)) ∈ F (a + 2)`. -/
private lemma Y_mul_X_pow_mem_F (t : ℕ) (ht : 2 ≤ t) (a : ℕ) :
    genElem k t ht 7 * genElem k t ht 6 ^ a -
      (genElem k t ht 6 ^ a * genElem k t ht 7 +
        if a % 2 = 1 then genElem k t ht 6 ^ (a + 1) else 0) ∈ F k t ht (a + 2) := by
  set X := genElem k t ht 6
  set Y := genElem k t ht 7
  have hXpow : ∀ m : ℕ, X ^ m ∈ F k t ht m := fun m => by
    have hprod : (List.map (genElem k t ht) (List.replicate m (6 : Fin 8))).prod = X ^ m := by
      rw [List.map_replicate, List.prod_replicate]
    rw [← hprod]; exact word_mem_F k t ht _ (by simp [genWeight])
  induction a with
  | zero => simp
  | succ a ih =>
    have hX1 : X ∈ F k t ht 1 := by simpa using hXpow 1
    have hstep1 : (Y * X ^ a - (X ^ a * Y + if a % 2 = 1 then X ^ (a + 1) else 0)) * X ∈
        F k t ht (a + 3) :=
      F_antitone k t ht (by omega) (F_mul_mem k t ht ih hX1)
    have hstep2 : X ^ a * (Y * X - (X * Y + X ^ 2)) ∈ F k t ht (a + 3) :=
      F_mul_mem k t ht (hXpow a) (Y_X_comm_mem_F k t ht)
    have hsum := Submodule.add_mem _ hstep1 hstep2
    have heq :
        (Y * X ^ a - (X ^ a * Y + if a % 2 = 1 then X ^ (a + 1) else 0)) * X +
          X ^ a * (Y * X - (X * Y + X ^ 2)) =
        Y * X ^ (a + 1) -
          (X ^ (a + 1) * Y + if (a + 1) % 2 = 1 then X ^ (a + 2) else 0) := by
      by_cases ha : a % 2 = 1
      · have ha1 : (a + 1) % 2 ≠ 1 := by omega
        rw [if_pos ha, if_neg ha1, add_zero]
        have hX2 : X ^ (a + 2) + X ^ (a + 2) = 0 := char2_add_self _
        calc (Y * X ^ a - (X ^ a * Y + X ^ (a + 1))) * X + X ^ a * (Y * X - (X * Y + X ^ 2))
            = Y * (X ^ a * X) - (X ^ a * X) * Y - (X ^ (a + 1) * X + X ^ a * X ^ 2) := by
              noncomm_ring
          _ = Y * X ^ (a + 1) - X ^ (a + 1) * Y - (X ^ (a + 2) + X ^ (a + 2)) := by
              rw [← pow_succ, ← pow_succ, ← pow_add]
          _ = Y * X ^ (a + 1) - X ^ (a + 1) * Y := by rw [hX2, sub_zero]
      · have ha1 : (a + 1) % 2 = 1 := by omega
        rw [if_neg ha, if_pos ha1, add_zero]
        calc (Y * X ^ a - X ^ a * Y) * X + X ^ a * (Y * X - (X * Y + X ^ 2))
            = Y * (X ^ a * X) - ((X ^ a * X) * Y + X ^ a * X ^ 2) := by noncomm_ring
          _ = Y * X ^ (a + 1) - (X ^ (a + 1) * Y + X ^ (a + 2)) := by
              rw [← pow_succ, ← pow_add]
    rw [← heq]; exact hsum

/-- Left multiplication by `Y` matches `leftMulY` modulo `F (d + 2)`. -/
private lemma Y_mul_evalOre_sub_mem_F (t : ℕ) (ht : 2 ≤ t) {d : ℕ} {R : OrePoly k}
    (hR : IsWeightedHomog k d R) :
    genElem k t ht 7 * evalOre k t ht R - evalOre k t ht (leftMulY k R) ∈ F k t ht (d + 2) := by
  have hterm : ∀ (b : ℕ) (e : Fin 7 →₀ ℕ) (c : k), polyWeight e + b = d →
      genElem k t ht 7 * evalOre k t ht (Polynomial.monomial b (MvPolynomial.monomial e c)) -
        evalOre k t ht (leftMulY k (Polynomial.monomial b (MvPolynomial.monomial e c))) ∈
      F k t ht (d + 2) := by
    intro b e c hw
    have hlm : leftMulY k (Polynomial.monomial b (MvPolynomial.monomial e c)) =
        Polynomial.monomial (b + 1) (MvPolynomial.monomial e c) +
        Polynomial.monomial b (deltaX k (MvPolynomial.monomial e c)) := by
      ext j
      rw [leftMulY_coeff, Polynomial.coeff_add, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
      cases j with
      | zero =>
        by_cases hb : b = 0
        · subst hb; simp [Polynomial.coeff_monomial]
        · simp [Polynomial.coeff_monomial, hb, map_zero]
      | succ j' =>
        by_cases hb1 : b = j' + 1
        · subst hb1; simp [Polynomial.coeff_monomial]
        · by_cases hb0 : b = j'
          · subst hb0; simp [Polynomial.coeff_monomial, map_zero]
          · simp [Polynomial.coeff_monomial, hb1, hb0, map_zero]
    rw [hlm, map_add, evalOre_monomial_term, evalOre_monomial_term, deltaX_monomial]
    have hdelta_eval :
        evalOre k t ht (Polynomial.monomial b
          (if e 6 % 2 = 1 then MvPolynomial.monomial (e + Finsupp.single (6 : Fin 7) 1) c else 0)) =
        c • (if e 6 % 2 = 1 then ordMonom k t ht (fun i => e i.castSucc) (e 6 + 1) b else 0) := by
      split_ifs with hodd
      · have he1 : (fun i : Fin 6 => (e + Finsupp.single (6 : Fin 7) (1 : ℕ)) i.castSucc) =
            (fun i : Fin 6 => e i.castSucc) := funext fun i => by fin_cases i <;> simp
        have he6 : (e + Finsupp.single (6 : Fin 7) (1 : ℕ)) 6 = e 6 + 1 := by simp
        rw [evalOre_monomial_term, he1, he6]
      · rw [Polynomial.monomial_zero_right, map_zero, smul_zero]
    rw [hdelta_eval, mul_smul_comm, ← smul_add, ← smul_sub]
    apply Submodule.smul_mem
    -- Slide `Y` past `Z_0^{e 0} ⋯ Z_5^{e 5}`, then past `X^{e 6}`.
    set Zprod := genElem k t ht 0 ^ e 0 * genElem k t ht 1 ^ e 1 * genElem k t ht 2 ^ e 2 *
      genElem k t ht 3 ^ e 3 * genElem k t ht 4 ^ e 4 * genElem k t ht 5 ^ e 5
    have hZprodF : Zprod ∈ F k t ht (2 * (e 0 + e 1 + e 2 + e 3 + e 4 + e 5)) := by
      simpa [Zprod, ordMonom, monomWeight] using
        ordMonom_mem_F k t ht (fun i => e i.castSucc) 0 0 le_rfl
    have hYbF : genElem k t ht 7 ^ b ∈ F k t ht b := by
      have : (List.replicate b (7 : Fin 8) |>.map (genElem k t ht)).prod = genElem k t ht 7 ^ b := by simp
      rw [← this]; exact word_mem_F k t ht _ (by simp [genWeight])
    have hXaYbF : genElem k t ht 6 ^ e 6 * genElem k t ht 7 ^ b ∈ F k t ht (e 6 + b) := by
      have hXa : genElem k t ht 6 ^ e 6 ∈ F k t ht (e 6) := by
        have : (List.replicate (e 6) (6 : Fin 8) |>.map (genElem k t ht)).prod = genElem k t ht 6 ^ e 6 := by simp
        rw [← this]; exact word_mem_F k t ht _ (by simp [genWeight])
      exact F_mul_mem k t ht hXa hYbF
    -- Commute `Y` past `Zprod` modulo `F (2 ∑ e_i + 2)`.
    have hYZ : genElem k t ht 7 * Zprod - Zprod * genElem k t ht 7 ∈
        F k t ht (2 * (e 0 + e 1 + e 2 + e 3 + e 4 + e 5) + 2) := by
      have hstep : ∀ (i : Fin 6), genElem k t ht 7 * genElem k t ht i.castSucc.castSucc ^ e i.castSucc -
          genElem k t ht i.castSucc.castSucc ^ e i.castSucc * genElem k t ht 7 ∈
          F k t ht (2 * e i.castSucc + 2) := fun i => by
        have hc := gen_pow_comm_mem_F k t ht i.castSucc.castSucc 7
          (by fin_cases i <;> decide) (by fin_cases i <;> decide) 1 (e i.castSucc)
        have hwi : genWeight i.castSucc.castSucc = 2 := by fin_cases i <;> rfl
        have hw7 : genWeight 7 = 1 := rfl
        rw [hwi, hw7, mul_one, pow_one] at hc
        exact F_antitone k t ht (by omega) hc
      have hpowF : ∀ (i : Fin 6), genElem k t ht i.castSucc.castSucc ^ e i.castSucc ∈
          F k t ht (2 * e i.castSucc) := fun i => by
        have : (List.replicate (e i.castSucc) i.castSucc.castSucc |>.map (genElem k t ht)).prod =
            genElem k t ht i.castSucc.castSucc ^ e i.castSucc := by simp
        rw [← this]
        have hwi : genWeight i.castSucc.castSucc = 2 := by fin_cases i <;> rfl
        exact word_mem_F k t ht _ (by simp [hwi, mul_comm])
      have hcomb : ∀ {A B : MonoidAlgebra k (Q t ht)} {wA wB : ℕ},
          A ∈ F k t ht wA → B ∈ F k t ht wB →
          genElem k t ht 7 * A - A * genElem k t ht 7 ∈ F k t ht (wA + 2) →
          genElem k t ht 7 * B - B * genElem k t ht 7 ∈ F k t ht (wB + 2) →
          genElem k t ht 7 * (A * B) - (A * B) * genElem k t ht 7 ∈ F k t ht (wA + wB + 2) := by
        intro A B wA wB hA hB hYA hYB
        have hid : genElem k t ht 7 * (A * B) - (A * B) * genElem k t ht 7 =
            (genElem k t ht 7 * A - A * genElem k t ht 7) * B +
            A * (genElem k t ht 7 * B - B * genElem k t ht 7) := by noncomm_ring
        rw [hid]
        exact Submodule.add_mem _
          (F_antitone k t ht (by omega) (F_mul_mem k t ht hYA hB))
          (F_antitone k t ht (by omega) (F_mul_mem k t ht hA hYB))
      have h01 := hcomb (hpowF 0) (hpowF 1) (hstep 0) (hstep 1)
      have h012 := hcomb (F_mul_mem k t ht (hpowF 0) (hpowF 1)) (hpowF 2) h01 (hstep 2)
      have h0123 := hcomb (F_mul_mem k t ht (F_mul_mem k t ht (hpowF 0) (hpowF 1)) (hpowF 2))
        (hpowF 3) h012 (hstep 3)
      have h01234 := hcomb (F_mul_mem k t ht (F_mul_mem k t ht (F_mul_mem k t ht (hpowF 0) (hpowF 1))
        (hpowF 2)) (hpowF 3)) (hpowF 4) h0123 (hstep 4)
      have h012345 := hcomb (F_mul_mem k t ht (F_mul_mem k t ht (F_mul_mem k t ht
        (F_mul_mem k t ht (hpowF 0) (hpowF 1)) (hpowF 2)) (hpowF 3)) (hpowF 4))
        (hpowF 5) h01234 (hstep 5)
      have hcs : (0 : Fin 6).castSucc = (0 : Fin 7) ∧ (1 : Fin 6).castSucc = (1 : Fin 7) ∧
          (2 : Fin 6).castSucc = (2 : Fin 7) ∧ (3 : Fin 6).castSucc = (3 : Fin 7) ∧
          (4 : Fin 6).castSucc = (4 : Fin 7) ∧ (5 : Fin 6).castSucc = (5 : Fin 7) :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      simp only [hcs.1, hcs.2.1, hcs.2.2.1, hcs.2.2.2.1, hcs.2.2.2.2.1, hcs.2.2.2.2.2] at h012345
      exact F_antitone k t ht (by omega) h012345
    have hpart1 : (genElem k t ht 7 * Zprod - Zprod * genElem k t ht 7) *
        (genElem k t ht 6 ^ e 6 * genElem k t ht 7 ^ b) ∈ F k t ht (d + 2) := by
      refine F_antitone k t ht ?_ (F_mul_mem k t ht hYZ hXaYbF)
      dsimp only [polyWeight] at hw; omega
    have hpart2 : Zprod * ((genElem k t ht 7 * genElem k t ht 6 ^ e 6 -
        (genElem k t ht 6 ^ e 6 * genElem k t ht 7 +
          if e 6 % 2 = 1 then genElem k t ht 6 ^ (e 6 + 1) else 0)) *
        genElem k t ht 7 ^ b) ∈ F k t ht (d + 2) := by
      refine F_antitone k t ht ?_ (F_mul_mem k t ht hZprodF
        (F_mul_mem k t ht (Y_mul_X_pow_mem_F k t ht (e 6)) hYbF))
      dsimp only [polyWeight] at hw; omega
    have htotal : genElem k t ht 7 * ordMonom k t ht (fun i => e i.castSucc) (e 6) b -
        (ordMonom k t ht (fun i => e i.castSucc) (e 6) (b + 1) +
          if e 6 % 2 = 1 then ordMonom k t ht (fun i => e i.castSucc) (e 6 + 1) b else 0) =
        (genElem k t ht 7 * Zprod - Zprod * genElem k t ht 7) *
          (genElem k t ht 6 ^ e 6 * genElem k t ht 7 ^ b) +
        Zprod * ((genElem k t ht 7 * genElem k t ht 6 ^ e 6 -
          (genElem k t ht 6 ^ e 6 * genElem k t ht 7 +
            if e 6 % 2 = 1 then genElem k t ht 6 ^ (e 6 + 1) else 0)) *
          genElem k t ht 7 ^ b) := by
      have hord : ∀ a' b', ordMonom k t ht (fun i => e i.castSucc) a' b' =
          Zprod * genElem k t ht 6 ^ a' * genElem k t ht 7 ^ b' := fun _ _ => rfl
      have h_alg : ∀ (y z xa xa1 yb : MonoidAlgebra k (Q t ht)),
          y * (z * xa * yb) - (z * xa * (y * yb) + z * xa1 * yb) =
          (y * z - z * y) * (xa * yb) + z * ((y * xa - (xa * y + xa1)) * yb) := by
        intros; noncomm_ring
      simp only [hord, pow_succ']
      split_ifs
      · exact h_alg _ _ _ _ _
      · simpa using h_alg (genElem k t ht 7) Zprod (genElem k t ht 6 ^ e 6) 0 (genElem k t ht 7 ^ b)
    rw [htotal]
    exact Submodule.add_mem _ hpart1 hpart2
  conv_rhs => rw [orePoly_eq_sum k R]
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro b _
  apply Submodule.sum_mem
  intro e he
  exact hterm b e _ (hR b e he)

/-- Left multiplication by `Z^c X^a` matches `Polynomial.C (monomial e 1) * R` modulo `F (w + d + 1)`. -/
private lemma base_mul_evalOre_sub_mem_F (t : ℕ) (ht : 2 ≤ t) (e : Fin 7 →₀ ℕ) {d : ℕ}
    {R : OrePoly k} (hR : IsWeightedHomog k d R) :
    ordMonom k t ht (fun i => e i.castSucc) (e 6) 0 * evalOre k t ht R -
      evalOre k t ht (Polynomial.C (MvPolynomial.monomial e 1) * R) ∈
    F k t ht (polyWeight e + d + 1) := by
  -- Helper: single generator `g_j ^ m` (`j < 7`) multiplied on left of `ordMonom c' a' b'`.
  have hgen_slide : ∀ (j : Fin 7) (m : ℕ) (e' : Fin 7 →₀ ℕ) (b' : ℕ),
      genElem k t ht j.castSucc ^ m * ordMonom k t ht (fun i => e' i.castSucc) (e' 6) b' -
        ordMonom k t ht (fun i => (e' + Finsupp.single j m) i.castSucc)
          ((e' + Finsupp.single j m) 6) b' ∈
      F k t ht (genWeight j.castSucc * m + (polyWeight e' + b') + 1) := by
    intro j m e' b'
    have hpowF : ∀ (r : Fin 8) (a : ℕ), genElem k t ht r ^ a ∈ F k t ht (genWeight r * a) := by
      intro r a
      have : (List.replicate a r |>.map (genElem k t ht)).prod = genElem k t ht r ^ a := by simp
      rw [← this]; exact word_mem_F k t ht _ (by simp [mul_comm])
    -- Slide `g_j^m` past all `g_i^{e' i}` with `i < j`.
    have hslide_lt : ∀ (r : Fin 7) (e' : Fin 7 →₀ ℕ) (b' : ℕ),
        (∀ i : Fin 7, i < r → True) →
        genElem k t ht r.castSucc ^ m * ordMonom k t ht (fun i => e' i.castSucc) (e' 6) b' -
          ordMonom k t ht (fun i => (e' + Finsupp.single r m) i.castSucc)
            ((e' + Finsupp.single r m) 6) b' ∈
        F k t ht (genWeight r.castSucc * m + (polyWeight e' + b') + 1) := by
      intro r e' b' _
      have hcomm : ∀ (i : Fin 7), i < r →
          genElem k t ht r.castSucc ^ m * genElem k t ht i.castSucc ^ e' i -
            genElem k t ht i.castSucc ^ e' i * genElem k t ht r.castSucc ^ m ∈
          F k t ht (genWeight r.castSucc * m + genWeight i.castSucc * e' i + 1) := fun i hir =>
        gen_pow_comm_mem_F k t ht i.castSucc r.castSucc hir
          (fun h => by
            have hval : r.val = 7 := by simpa [Fin.val_castSucc] using congrArg Fin.val h.2
            have := r.isLt; omega)
          m (e' i)
      -- Helper to commute `g_r^m` past a prefix product `P` of weight `wP` and suffix `S` of weight `wS`.
      have hstep : ∀ {P S : MonoidAlgebra k (Q t ht)} {wP wS : ℕ},
          genElem k t ht r.castSucc ^ m * P - P * genElem k t ht r.castSucc ^ m ∈
            F k t ht (genWeight r.castSucc * m + wP + 1) →
          S ∈ F k t ht wS →
          (genElem k t ht r.castSucc ^ m * P - P * genElem k t ht r.castSucc ^ m) * S ∈
            F k t ht (genWeight r.castSucc * m + wP + wS + 1) := fun hP hS =>
        F_antitone k t ht (by omega) (F_mul_mem k t ht hP hS)
      have hcomb : ∀ {A B : MonoidAlgebra k (Q t ht)} {wA wB : ℕ},
          A ∈ F k t ht wA → B ∈ F k t ht wB →
          genElem k t ht r.castSucc ^ m * A - A * genElem k t ht r.castSucc ^ m ∈
            F k t ht (genWeight r.castSucc * m + wA + 1) →
          genElem k t ht r.castSucc ^ m * B - B * genElem k t ht r.castSucc ^ m ∈
            F k t ht (genWeight r.castSucc * m + wB + 1) →
          genElem k t ht r.castSucc ^ m * (A * B) - (A * B) * genElem k t ht r.castSucc ^ m ∈
            F k t ht (genWeight r.castSucc * m + (wA + wB) + 1) := by
        intro A B wA wB hA hB hRA hRB
        have hid : genElem k t ht r.castSucc ^ m * (A * B) - (A * B) * genElem k t ht r.castSucc ^ m =
            (genElem k t ht r.castSucc ^ m * A - A * genElem k t ht r.castSucc ^ m) * B +
            A * (genElem k t ht r.castSucc ^ m * B - B * genElem k t ht r.castSucc ^ m) := by noncomm_ring
        rw [hid]
        exact Submodule.add_mem _
          (F_antitone k t ht (by omega) (F_mul_mem k t ht hRA hB))
          (F_antitone k t ht (by omega) (F_mul_mem k t ht hA hRB))
      have hcs6 : (0 : Fin 6).castSucc = (0 : Fin 7) ∧ (1 : Fin 6).castSucc = (1 : Fin 7) ∧
          (2 : Fin 6).castSucc = (2 : Fin 7) ∧ (3 : Fin 6).castSucc = (3 : Fin 7) ∧
          (4 : Fin 6).castSucc = (4 : Fin 7) ∧ (5 : Fin 6).castSucc = (5 : Fin 7) :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hslide_alg : ∀ (R P S : MonoidAlgebra k (Q t ht)),
          R * (P * S) - P * (R * S) = (R * P - P * R) * S := by intros; noncomm_ring
      fin_cases r
      · -- `r = 0`: already at the front!
        change genElem k t ht 0 ^ m * ordMonom k t ht (fun i => e' i.castSucc) (e' 6) b' -
            ordMonom k t ht (fun i => (e' + Finsupp.single (0 : Fin 7) m) i.castSucc)
              ((e' + Finsupp.single (0 : Fin 7) m) 6) b' ∈
            F k t ht (genWeight 0 * m + (polyWeight e' + b') + 1)
        have heq : genElem k t ht 0 ^ m * ordMonom k t ht (fun i => e' i.castSucc) (e' 6) b' =
            ordMonom k t ht (fun i => (e' + Finsupp.single (0 : Fin 7) m) i.castSucc)
              ((e' + Finsupp.single (0 : Fin 7) m) 6) b' := by
          simp only [ordMonom, hcs6.1, hcs6.2.1, hcs6.2.2.1, hcs6.2.2.2.1, hcs6.2.2.2.2.1,
            hcs6.2.2.2.2.2, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
            add_zero]
          rw [show e' 0 + m = m + e' 0 by omega, pow_add]; simp only [mul_assoc]
        rw [heq, sub_self]; exact Submodule.zero_mem _
      · -- `r = 1`: slide past `g_0^{e' 0}`.
        change genElem k t ht 1 ^ m * ordMonom k t ht (fun i => e' i.castSucc) (e' 6) b' -
            ordMonom k t ht (fun i => (e' + Finsupp.single (1 : Fin 7) m) i.castSucc)
              ((e' + Finsupp.single (1 : Fin 7) m) 6) b' ∈
            F k t ht (genWeight 1 * m + (polyWeight e' + b') + 1)
        have h0 := hcomm 0 (by decide)
        have hS : genElem k t ht 1 ^ e' 1 * genElem k t ht 2 ^ e' 2 * genElem k t ht 3 ^ e' 3 *
            genElem k t ht 4 ^ e' 4 * genElem k t ht 5 ^ e' 5 * genElem k t ht 6 ^ e' 6 *
            genElem k t ht 7 ^ b' ∈
            F k t ht (2 * e' 1 + 2 * e' 2 + 2 * e' 3 + 2 * e' 4 + 2 * e' 5 + e' 6 + b') := by
          have := F_mul_mem k t ht (F_mul_mem k t ht (F_mul_mem k t ht (F_mul_mem k t ht
            (F_mul_mem k t ht (F_mul_mem k t ht (hpowF 1 (e' 1)) (hpowF 2 (e' 2))) (hpowF 3 (e' 3)))
            (hpowF 4 (e' 4))) (hpowF 5 (e' 5))) (hpowF 6 (e' 6))) (hpowF 7 b')
          exact F_antitone k t ht (by simp [genWeight]) this
        have hid : genElem k t ht 1 ^ m * ordMonom k t ht (fun i => e' i.castSucc) (e' 6) b' -
            ordMonom k t ht (fun i => (e' + Finsupp.single (1 : Fin 7) m) i.castSucc)
              ((e' + Finsupp.single (1 : Fin 7) m) 6) b' =
            (genElem k t ht 1 ^ m * genElem k t ht 0 ^ e' 0 -
              genElem k t ht 0 ^ e' 0 * genElem k t ht 1 ^ m) *
            (genElem k t ht 1 ^ e' 1 * genElem k t ht 2 ^ e' 2 * genElem k t ht 3 ^ e' 3 *
              genElem k t ht 4 ^ e' 4 * genElem k t ht 5 ^ e' 5 * genElem k t ht 6 ^ e' 6 *
              genElem k t ht 7 ^ b') := by
          simp only [ordMonom, hcs6.1, hcs6.2.1, hcs6.2.2.1, hcs6.2.2.2.1, hcs6.2.2.2.2.1,
            hcs6.2.2.2.2.2, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
            add_zero]
          rw [show e' 1 + m = m + e' 1 by omega, pow_add]
          simpa only [mul_assoc] using hslide_alg (genElem k t ht 1 ^ m) (genElem k t ht 0 ^ e' 0)
            (genElem k t ht 1 ^ e' 1 * genElem k t ht 2 ^ e' 2 * genElem k t ht 3 ^ e' 3 *
              genElem k t ht 4 ^ e' 4 * genElem k t ht 5 ^ e' 5 * genElem k t ht 6 ^ e' 6 *
              genElem k t ht 7 ^ b')
        rw [hid]; exact F_antitone k t ht (by simp [polyWeight, genWeight]; omega) (hstep h0 hS)
      · -- `r = 2`: slide past `g_0^{e' 0} * g_1^{e' 1}`.
        change genElem k t ht 2 ^ m * ordMonom k t ht (fun i => e' i.castSucc) (e' 6) b' -
            ordMonom k t ht (fun i => (e' + Finsupp.single (2 : Fin 7) m) i.castSucc)
              ((e' + Finsupp.single (2 : Fin 7) m) 6) b' ∈
            F k t ht (genWeight 2 * m + (polyWeight e' + b') + 1)
        have hP := hcomb (hpowF 0 (e' 0)) (hpowF 1 (e' 1)) (hcomm 0 (by decide)) (hcomm 1 (by decide))
        have hS : genElem k t ht 2 ^ e' 2 * genElem k t ht 3 ^ e' 3 * genElem k t ht 4 ^ e' 4 *
            genElem k t ht 5 ^ e' 5 * genElem k t ht 6 ^ e' 6 * genElem k t ht 7 ^ b' ∈
            F k t ht (2 * e' 2 + 2 * e' 3 + 2 * e' 4 + 2 * e' 5 + e' 6 + b') := by
          have := F_mul_mem k t ht (F_mul_mem k t ht (F_mul_mem k t ht (F_mul_mem k t ht
            (F_mul_mem k t ht (hpowF 2 (e' 2)) (hpowF 3 (e' 3))) (hpowF 4 (e' 4)))
            (hpowF 5 (e' 5))) (hpowF 6 (e' 6))) (hpowF 7 b')
          exact F_antitone k t ht (by simp [genWeight]) this
        have hid : genElem k t ht 2 ^ m * ordMonom k t ht (fun i => e' i.castSucc) (e' 6) b' -
            ordMonom k t ht (fun i => (e' + Finsupp.single (2 : Fin 7) m) i.castSucc)
              ((e' + Finsupp.single (2 : Fin 7) m) 6) b' =
            (genElem k t ht 2 ^ m * (genElem k t ht 0 ^ e' 0 * genElem k t ht 1 ^ e' 1) -
              (genElem k t ht 0 ^ e' 0 * genElem k t ht 1 ^ e' 1) * genElem k t ht 2 ^ m) *
            (genElem k t ht 2 ^ e' 2 * genElem k t ht 3 ^ e' 3 * genElem k t ht 4 ^ e' 4 *
              genElem k t ht 5 ^ e' 5 * genElem k t ht 6 ^ e' 6 * genElem k t ht 7 ^ b') := by
          simp only [ordMonom, hcs6.1, hcs6.2.1, hcs6.2.2.1, hcs6.2.2.2.1, hcs6.2.2.2.2.1,
            hcs6.2.2.2.2.2, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
            add_zero]
          rw [show e' 2 + m = m + e' 2 by omega, pow_add]
          simpa only [mul_assoc] using hslide_alg (genElem k t ht 2 ^ m)
            (genElem k t ht 0 ^ e' 0 * genElem k t ht 1 ^ e' 1)
            (genElem k t ht 2 ^ e' 2 * genElem k t ht 3 ^ e' 3 * genElem k t ht 4 ^ e' 4 *
              genElem k t ht 5 ^ e' 5 * genElem k t ht 6 ^ e' 6 * genElem k t ht 7 ^ b')
        rw [hid]; exact F_antitone k t ht (by simp [polyWeight, genWeight]; omega) (hstep hP hS)
      · -- `r = 3`
        change genElem k t ht 3 ^ m * ordMonom k t ht (fun i => e' i.castSucc) (e' 6) b' -
            ordMonom k t ht (fun i => (e' + Finsupp.single (3 : Fin 7) m) i.castSucc)
              ((e' + Finsupp.single (3 : Fin 7) m) 6) b' ∈
            F k t ht (genWeight 3 * m + (polyWeight e' + b') + 1)
        have h01 := hcomb (hpowF 0 (e' 0)) (hpowF 1 (e' 1)) (hcomm 0 (by decide)) (hcomm 1 (by decide))
        have hP := hcomb (F_mul_mem k t ht (hpowF 0 (e' 0)) (hpowF 1 (e' 1))) (hpowF 2 (e' 2)) h01 (hcomm 2 (by decide))
        have hS : genElem k t ht 3 ^ e' 3 * genElem k t ht 4 ^ e' 4 * genElem k t ht 5 ^ e' 5 *
            genElem k t ht 6 ^ e' 6 * genElem k t ht 7 ^ b' ∈
            F k t ht (2 * e' 3 + 2 * e' 4 + 2 * e' 5 + e' 6 + b') := by
          have := F_mul_mem k t ht (F_mul_mem k t ht (F_mul_mem k t ht
            (F_mul_mem k t ht (hpowF 3 (e' 3)) (hpowF 4 (e' 4))) (hpowF 5 (e' 5))) (hpowF 6 (e' 6))) (hpowF 7 b')
          exact F_antitone k t ht (by simp [genWeight]) this
        have hid : genElem k t ht 3 ^ m * ordMonom k t ht (fun i => e' i.castSucc) (e' 6) b' -
            ordMonom k t ht (fun i => (e' + Finsupp.single (3 : Fin 7) m) i.castSucc)
              ((e' + Finsupp.single (3 : Fin 7) m) 6) b' =
            (genElem k t ht 3 ^ m * (genElem k t ht 0 ^ e' 0 * genElem k t ht 1 ^ e' 1 * genElem k t ht 2 ^ e' 2) -
              (genElem k t ht 0 ^ e' 0 * genElem k t ht 1 ^ e' 1 * genElem k t ht 2 ^ e' 2) * genElem k t ht 3 ^ m) *
            (genElem k t ht 3 ^ e' 3 * genElem k t ht 4 ^ e' 4 * genElem k t ht 5 ^ e' 5 *
              genElem k t ht 6 ^ e' 6 * genElem k t ht 7 ^ b') := by
          simp only [ordMonom, hcs6.1, hcs6.2.1, hcs6.2.2.1, hcs6.2.2.2.1, hcs6.2.2.2.2.1,
            hcs6.2.2.2.2.2, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
            add_zero]
          rw [show e' 3 + m = m + e' 3 by omega, pow_add]
          simpa only [mul_assoc] using hslide_alg (genElem k t ht 3 ^ m)
            (genElem k t ht 0 ^ e' 0 * genElem k t ht 1 ^ e' 1 * genElem k t ht 2 ^ e' 2)
            (genElem k t ht 3 ^ e' 3 * genElem k t ht 4 ^ e' 4 * genElem k t ht 5 ^ e' 5 *
              genElem k t ht 6 ^ e' 6 * genElem k t ht 7 ^ b')
        rw [hid]; exact F_antitone k t ht (by simp [polyWeight, genWeight]; omega) (hstep hP hS)
      · -- `r = 4`
        change genElem k t ht 4 ^ m * ordMonom k t ht (fun i => e' i.castSucc) (e' 6) b' -
            ordMonom k t ht (fun i => (e' + Finsupp.single (4 : Fin 7) m) i.castSucc)
              ((e' + Finsupp.single (4 : Fin 7) m) 6) b' ∈
            F k t ht (genWeight 4 * m + (polyWeight e' + b') + 1)
        have h01 := hcomb (hpowF 0 (e' 0)) (hpowF 1 (e' 1)) (hcomm 0 (by decide)) (hcomm 1 (by decide))
        have h012 := hcomb (F_mul_mem k t ht (hpowF 0 (e' 0)) (hpowF 1 (e' 1))) (hpowF 2 (e' 2)) h01 (hcomm 2 (by decide))
        have hP := hcomb (F_mul_mem k t ht (F_mul_mem k t ht (hpowF 0 (e' 0)) (hpowF 1 (e' 1))) (hpowF 2 (e' 2)))
          (hpowF 3 (e' 3)) h012 (hcomm 3 (by decide))
        have hS : genElem k t ht 4 ^ e' 4 * genElem k t ht 5 ^ e' 5 * genElem k t ht 6 ^ e' 6 *
            genElem k t ht 7 ^ b' ∈ F k t ht (2 * e' 4 + 2 * e' 5 + e' 6 + b') := by
          have := F_mul_mem k t ht (F_mul_mem k t ht (F_mul_mem k t ht (hpowF 4 (e' 4)) (hpowF 5 (e' 5)))
            (hpowF 6 (e' 6))) (hpowF 7 b')
          exact F_antitone k t ht (by simp [genWeight]) this
        have hid : genElem k t ht 4 ^ m * ordMonom k t ht (fun i => e' i.castSucc) (e' 6) b' -
            ordMonom k t ht (fun i => (e' + Finsupp.single (4 : Fin 7) m) i.castSucc)
              ((e' + Finsupp.single (4 : Fin 7) m) 6) b' =
            (genElem k t ht 4 ^ m * (genElem k t ht 0 ^ e' 0 * genElem k t ht 1 ^ e' 1 *
                genElem k t ht 2 ^ e' 2 * genElem k t ht 3 ^ e' 3) -
              (genElem k t ht 0 ^ e' 0 * genElem k t ht 1 ^ e' 1 *
                genElem k t ht 2 ^ e' 2 * genElem k t ht 3 ^ e' 3) * genElem k t ht 4 ^ m) *
            (genElem k t ht 4 ^ e' 4 * genElem k t ht 5 ^ e' 5 * genElem k t ht 6 ^ e' 6 *
              genElem k t ht 7 ^ b') := by
          simp only [ordMonom, hcs6.1, hcs6.2.1, hcs6.2.2.1, hcs6.2.2.2.1, hcs6.2.2.2.2.1,
            hcs6.2.2.2.2.2, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
            add_zero]
          rw [show e' 4 + m = m + e' 4 by omega, pow_add]
          simpa only [mul_assoc] using hslide_alg (genElem k t ht 4 ^ m)
            (genElem k t ht 0 ^ e' 0 * genElem k t ht 1 ^ e' 1 *
              genElem k t ht 2 ^ e' 2 * genElem k t ht 3 ^ e' 3)
            (genElem k t ht 4 ^ e' 4 * genElem k t ht 5 ^ e' 5 * genElem k t ht 6 ^ e' 6 *
              genElem k t ht 7 ^ b')
        rw [hid]; exact F_antitone k t ht (by simp [polyWeight, genWeight]; omega) (hstep hP hS)
      · -- `r = 5`
        change genElem k t ht 5 ^ m * ordMonom k t ht (fun i => e' i.castSucc) (e' 6) b' -
            ordMonom k t ht (fun i => (e' + Finsupp.single (5 : Fin 7) m) i.castSucc)
              ((e' + Finsupp.single (5 : Fin 7) m) 6) b' ∈
            F k t ht (genWeight 5 * m + (polyWeight e' + b') + 1)
        have h01 := hcomb (hpowF 0 (e' 0)) (hpowF 1 (e' 1)) (hcomm 0 (by decide)) (hcomm 1 (by decide))
        have h012 := hcomb (F_mul_mem k t ht (hpowF 0 (e' 0)) (hpowF 1 (e' 1))) (hpowF 2 (e' 2)) h01 (hcomm 2 (by decide))
        have h0123 := hcomb (F_mul_mem k t ht (F_mul_mem k t ht (hpowF 0 (e' 0)) (hpowF 1 (e' 1))) (hpowF 2 (e' 2)))
          (hpowF 3 (e' 3)) h012 (hcomm 3 (by decide))
        have hP := hcomb (F_mul_mem k t ht (F_mul_mem k t ht (F_mul_mem k t ht (hpowF 0 (e' 0)) (hpowF 1 (e' 1)))
          (hpowF 2 (e' 2))) (hpowF 3 (e' 3))) (hpowF 4 (e' 4)) h0123 (hcomm 4 (by decide))
        have hS : genElem k t ht 5 ^ e' 5 * genElem k t ht 6 ^ e' 6 * genElem k t ht 7 ^ b' ∈
            F k t ht (2 * e' 5 + e' 6 + b') := by
          have := F_mul_mem k t ht (F_mul_mem k t ht (hpowF 5 (e' 5)) (hpowF 6 (e' 6))) (hpowF 7 b')
          exact F_antitone k t ht (by simp [genWeight]) this
        have hid : genElem k t ht 5 ^ m * ordMonom k t ht (fun i => e' i.castSucc) (e' 6) b' -
            ordMonom k t ht (fun i => (e' + Finsupp.single (5 : Fin 7) m) i.castSucc)
              ((e' + Finsupp.single (5 : Fin 7) m) 6) b' =
            (genElem k t ht 5 ^ m * (genElem k t ht 0 ^ e' 0 * genElem k t ht 1 ^ e' 1 *
                genElem k t ht 2 ^ e' 2 * genElem k t ht 3 ^ e' 3 * genElem k t ht 4 ^ e' 4) -
              (genElem k t ht 0 ^ e' 0 * genElem k t ht 1 ^ e' 1 *
                genElem k t ht 2 ^ e' 2 * genElem k t ht 3 ^ e' 3 * genElem k t ht 4 ^ e' 4) *
                genElem k t ht 5 ^ m) *
            (genElem k t ht 5 ^ e' 5 * genElem k t ht 6 ^ e' 6 * genElem k t ht 7 ^ b') := by
          simp only [ordMonom, hcs6.1, hcs6.2.1, hcs6.2.2.1, hcs6.2.2.2.1, hcs6.2.2.2.2.1,
            hcs6.2.2.2.2.2, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
            add_zero]
          rw [show e' 5 + m = m + e' 5 by omega, pow_add]
          simpa only [mul_assoc] using hslide_alg (genElem k t ht 5 ^ m)
            (genElem k t ht 0 ^ e' 0 * genElem k t ht 1 ^ e' 1 *
              genElem k t ht 2 ^ e' 2 * genElem k t ht 3 ^ e' 3 * genElem k t ht 4 ^ e' 4)
            (genElem k t ht 5 ^ e' 5 * genElem k t ht 6 ^ e' 6 * genElem k t ht 7 ^ b')
        rw [hid]; exact F_antitone k t ht (by simp [polyWeight, genWeight]; omega) (hstep hP hS)
      · -- `r = 6` (`X^m`)
        change genElem k t ht 6 ^ m * ordMonom k t ht (fun i => e' i.castSucc) (e' 6) b' -
            ordMonom k t ht (fun i => (e' + Finsupp.single (6 : Fin 7) m) i.castSucc)
              ((e' + Finsupp.single (6 : Fin 7) m) 6) b' ∈
            F k t ht (genWeight 6 * m + (polyWeight e' + b') + 1)
        have h01 := hcomb (hpowF 0 (e' 0)) (hpowF 1 (e' 1)) (hcomm 0 (by decide)) (hcomm 1 (by decide))
        have h012 := hcomb (F_mul_mem k t ht (hpowF 0 (e' 0)) (hpowF 1 (e' 1))) (hpowF 2 (e' 2)) h01 (hcomm 2 (by decide))
        have h0123 := hcomb (F_mul_mem k t ht (F_mul_mem k t ht (hpowF 0 (e' 0)) (hpowF 1 (e' 1))) (hpowF 2 (e' 2)))
          (hpowF 3 (e' 3)) h012 (hcomm 3 (by decide))
        have h01234 := hcomb (F_mul_mem k t ht (F_mul_mem k t ht (F_mul_mem k t ht (hpowF 0 (e' 0)) (hpowF 1 (e' 1)))
          (hpowF 2 (e' 2))) (hpowF 3 (e' 3))) (hpowF 4 (e' 4)) h0123 (hcomm 4 (by decide))
        have hP := hcomb (F_mul_mem k t ht (F_mul_mem k t ht (F_mul_mem k t ht (F_mul_mem k t ht (hpowF 0 (e' 0))
          (hpowF 1 (e' 1))) (hpowF 2 (e' 2))) (hpowF 3 (e' 3))) (hpowF 4 (e' 4))) (hpowF 5 (e' 5)) h01234 (hcomm 5 (by decide))
        have hS : genElem k t ht 6 ^ e' 6 * genElem k t ht 7 ^ b' ∈ F k t ht (e' 6 + b') := by
          exact F_antitone k t ht (by simp [genWeight]) (F_mul_mem k t ht (hpowF 6 (e' 6)) (hpowF 7 b'))
        have hid : genElem k t ht 6 ^ m * ordMonom k t ht (fun i => e' i.castSucc) (e' 6) b' -
            ordMonom k t ht (fun i => (e' + Finsupp.single (6 : Fin 7) m) i.castSucc)
              ((e' + Finsupp.single (6 : Fin 7) m) 6) b' =
            (genElem k t ht 6 ^ m * (genElem k t ht 0 ^ e' 0 * genElem k t ht 1 ^ e' 1 *
                genElem k t ht 2 ^ e' 2 * genElem k t ht 3 ^ e' 3 * genElem k t ht 4 ^ e' 4 *
                genElem k t ht 5 ^ e' 5) -
              (genElem k t ht 0 ^ e' 0 * genElem k t ht 1 ^ e' 1 *
                genElem k t ht 2 ^ e' 2 * genElem k t ht 3 ^ e' 3 * genElem k t ht 4 ^ e' 4 *
                genElem k t ht 5 ^ e' 5) * genElem k t ht 6 ^ m) *
            (genElem k t ht 6 ^ e' 6 * genElem k t ht 7 ^ b') := by
          simp only [ordMonom, hcs6.1, hcs6.2.1, hcs6.2.2.1, hcs6.2.2.2.1, hcs6.2.2.2.2.1,
            hcs6.2.2.2.2.2, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
            add_zero]
          rw [show e' 6 + m = m + e' 6 by omega, pow_add]
          simpa only [mul_assoc] using hslide_alg (genElem k t ht 6 ^ m)
            (genElem k t ht 0 ^ e' 0 * genElem k t ht 1 ^ e' 1 *
              genElem k t ht 2 ^ e' 2 * genElem k t ht 3 ^ e' 3 * genElem k t ht 4 ^ e' 4 *
              genElem k t ht 5 ^ e' 5)
            (genElem k t ht 6 ^ e' 6 * genElem k t ht 7 ^ b')
        rw [hid]; exact F_antitone k t ht (by simp [polyWeight, genWeight]; omega) (hstep hP hS)
    exact hslide_lt j e' b' (fun _ _ => trivial)
  -- Apply `hgen_slide` sequentially for `6, 5, 4, 3, 2, 1, 0` on each term of `R`.
  have hterm : ∀ (b' : ℕ) (e' : Fin 7 →₀ ℕ) (c' : k), polyWeight e' + b' = d →
      ordMonom k t ht (fun i => e i.castSucc) (e 6) 0 *
        evalOre k t ht (Polynomial.monomial b' (MvPolynomial.monomial e' c')) -
      evalOre k t ht (Polynomial.C (MvPolynomial.monomial e 1) *
        Polynomial.monomial b' (MvPolynomial.monomial e' c')) ∈
      F k t ht (polyWeight e + d + 1) := by
    intro b' e' c' hw'
    have hmul_poly : Polynomial.C (MvPolynomial.monomial e (1 : k)) *
        Polynomial.monomial b' (MvPolynomial.monomial e' c') =
        Polynomial.monomial b' (MvPolynomial.monomial (e' + e) c') := by
      rw [Polynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, add_comm]
    rw [hmul_poly, evalOre_monomial_term, evalOre_monomial_term, mul_smul_comm, ← smul_sub]
    apply Submodule.smul_mem
    have hpowF : ∀ (r : Fin 8) (a : ℕ), genElem k t ht r ^ a ∈ F k t ht (genWeight r * a) := by
      intro r a
      have : (List.replicate a r |>.map (genElem k t ht)).prod = genElem k t ht r ^ a := by simp
      rw [← this]; exact word_mem_F k t ht _ (by simp [mul_comm])
    let e6 := e' + Finsupp.single (6 : Fin 7) (e 6)
    let e5 := e6 + Finsupp.single (5 : Fin 7) (e 5)
    let e4 := e5 + Finsupp.single (4 : Fin 7) (e 4)
    let e3 := e4 + Finsupp.single (3 : Fin 7) (e 3)
    let e2 := e3 + Finsupp.single (2 : Fin 7) (e 2)
    let e1 := e2 + Finsupp.single (1 : Fin 7) (e 1)
    let e0 := e1 + Finsupp.single (0 : Fin 7) (e 0)
    have he0 : e0 = e' + e := by
      ext j; fin_cases j <;> simp [e0, e1, e2, e3, e4, e5, e6]
    have hs6 := hgen_slide 6 (e 6) e' b'
    have hs5 := hgen_slide 5 (e 5) e6 b'
    have hs4 := hgen_slide 4 (e 4) e5 b'
    have hs3 := hgen_slide 3 (e 3) e4 b'
    have hs2 := hgen_slide 2 (e 2) e3 b'
    have hs1 := hgen_slide 1 (e 1) e2 b'
    have hs0 := hgen_slide 0 (e 0) e1 b'
    -- Telescope the 7 steps!
    dsimp only [polyWeight] at hw'
    have ht0 : genElem k t ht 0 ^ e 0 * ordMonom k t ht (fun i => e1 i.castSucc) (e1 6) b' -
        ordMonom k t ht (fun i => e0 i.castSucc) (e0 6) b' ∈ F k t ht (polyWeight e + d + 1) :=
      F_antitone k t ht (by simp [e1, e2, e3, e4, e5, e6, polyWeight, genWeight]; omega) hs0
    have ht1 : genElem k t ht 0 ^ e 0 * (genElem k t ht 1 ^ e 1 * ordMonom k t ht (fun i => e2 i.castSucc) (e2 6) b' -
        ordMonom k t ht (fun i => e1 i.castSucc) (e1 6) b') ∈ F k t ht (polyWeight e + d + 1) :=
      F_antitone k t ht (by simp [e2, e3, e4, e5, e6, polyWeight, genWeight]; omega)
        (F_mul_mem k t ht (hpowF 0 (e 0)) hs1)
    have ht2 : (genElem k t ht 0 ^ e 0 * genElem k t ht 1 ^ e 1) *
        (genElem k t ht 2 ^ e 2 * ordMonom k t ht (fun i => e3 i.castSucc) (e3 6) b' -
          ordMonom k t ht (fun i => e2 i.castSucc) (e2 6) b') ∈ F k t ht (polyWeight e + d + 1) :=
      F_antitone k t ht (by simp [e3, e4, e5, e6, polyWeight, genWeight]; omega)
        (F_mul_mem k t ht (F_mul_mem k t ht (hpowF 0 (e 0)) (hpowF 1 (e 1))) hs2)
    have ht3 : (genElem k t ht 0 ^ e 0 * genElem k t ht 1 ^ e 1 * genElem k t ht 2 ^ e 2) *
        (genElem k t ht 3 ^ e 3 * ordMonom k t ht (fun i => e4 i.castSucc) (e4 6) b' -
          ordMonom k t ht (fun i => e3 i.castSucc) (e3 6) b') ∈ F k t ht (polyWeight e + d + 1) :=
      F_antitone k t ht (by simp [e4, e5, e6, polyWeight, genWeight]; omega)
        (F_mul_mem k t ht (F_mul_mem k t ht (F_mul_mem k t ht (hpowF 0 (e 0)) (hpowF 1 (e 1)))
          (hpowF 2 (e 2))) hs3)
    have ht4 : (genElem k t ht 0 ^ e 0 * genElem k t ht 1 ^ e 1 * genElem k t ht 2 ^ e 2 *
          genElem k t ht 3 ^ e 3) *
        (genElem k t ht 4 ^ e 4 * ordMonom k t ht (fun i => e5 i.castSucc) (e5 6) b' -
          ordMonom k t ht (fun i => e4 i.castSucc) (e4 6) b') ∈ F k t ht (polyWeight e + d + 1) :=
      F_antitone k t ht (by simp [e5, e6, polyWeight, genWeight]; omega)
        (F_mul_mem k t ht (F_mul_mem k t ht (F_mul_mem k t ht (F_mul_mem k t ht (hpowF 0 (e 0))
          (hpowF 1 (e 1))) (hpowF 2 (e 2))) (hpowF 3 (e 3))) hs4)
    have ht5 : (genElem k t ht 0 ^ e 0 * genElem k t ht 1 ^ e 1 * genElem k t ht 2 ^ e 2 *
          genElem k t ht 3 ^ e 3 * genElem k t ht 4 ^ e 4) *
        (genElem k t ht 5 ^ e 5 * ordMonom k t ht (fun i => e6 i.castSucc) (e6 6) b' -
          ordMonom k t ht (fun i => e5 i.castSucc) (e5 6) b') ∈ F k t ht (polyWeight e + d + 1) :=
      F_antitone k t ht (by simp [e6, polyWeight, genWeight]; omega)
        (F_mul_mem k t ht (F_mul_mem k t ht (F_mul_mem k t ht (F_mul_mem k t ht (F_mul_mem k t ht
          (hpowF 0 (e 0)) (hpowF 1 (e 1))) (hpowF 2 (e 2))) (hpowF 3 (e 3))) (hpowF 4 (e 4))) hs5)
    have ht6 : (genElem k t ht 0 ^ e 0 * genElem k t ht 1 ^ e 1 * genElem k t ht 2 ^ e 2 *
          genElem k t ht 3 ^ e 3 * genElem k t ht 4 ^ e 4 * genElem k t ht 5 ^ e 5) *
        (genElem k t ht 6 ^ e 6 * ordMonom k t ht (fun i => e' i.castSucc) (e' 6) b' -
          ordMonom k t ht (fun i => e6 i.castSucc) (e6 6) b') ∈ F k t ht (polyWeight e + d + 1) :=
      F_antitone k t ht (by simp [polyWeight, genWeight]; omega)
        (F_mul_mem k t ht (F_mul_mem k t ht (F_mul_mem k t ht (F_mul_mem k t ht (F_mul_mem k t ht
          (F_mul_mem k t ht (hpowF 0 (e 0)) (hpowF 1 (e 1))) (hpowF 2 (e 2))) (hpowF 3 (e 3)))
          (hpowF 4 (e 4))) (hpowF 5 (e 5))) hs6)
    have htele : ordMonom k t ht (fun i => e i.castSucc) (e 6) 0 *
          ordMonom k t ht (fun i => e' i.castSucc) (e' 6) b' -
        ordMonom k t ht (fun i => (e' + e) i.castSucc) ((e' + e) 6) b' =
        (genElem k t ht 0 ^ e 0 * ordMonom k t ht (fun i => e1 i.castSucc) (e1 6) b' -
          ordMonom k t ht (fun i => e0 i.castSucc) (e0 6) b') +
        genElem k t ht 0 ^ e 0 * (genElem k t ht 1 ^ e 1 * ordMonom k t ht (fun i => e2 i.castSucc) (e2 6) b' -
          ordMonom k t ht (fun i => e1 i.castSucc) (e1 6) b') +
        (genElem k t ht 0 ^ e 0 * genElem k t ht 1 ^ e 1) *
          (genElem k t ht 2 ^ e 2 * ordMonom k t ht (fun i => e3 i.castSucc) (e3 6) b' -
            ordMonom k t ht (fun i => e2 i.castSucc) (e2 6) b') +
        (genElem k t ht 0 ^ e 0 * genElem k t ht 1 ^ e 1 * genElem k t ht 2 ^ e 2) *
          (genElem k t ht 3 ^ e 3 * ordMonom k t ht (fun i => e4 i.castSucc) (e4 6) b' -
            ordMonom k t ht (fun i => e3 i.castSucc) (e3 6) b') +
        (genElem k t ht 0 ^ e 0 * genElem k t ht 1 ^ e 1 * genElem k t ht 2 ^ e 2 *
            genElem k t ht 3 ^ e 3) *
          (genElem k t ht 4 ^ e 4 * ordMonom k t ht (fun i => e5 i.castSucc) (e5 6) b' -
            ordMonom k t ht (fun i => e4 i.castSucc) (e4 6) b') +
        (genElem k t ht 0 ^ e 0 * genElem k t ht 1 ^ e 1 * genElem k t ht 2 ^ e 2 *
            genElem k t ht 3 ^ e 3 * genElem k t ht 4 ^ e 4) *
          (genElem k t ht 5 ^ e 5 * ordMonom k t ht (fun i => e6 i.castSucc) (e6 6) b' -
            ordMonom k t ht (fun i => e5 i.castSucc) (e5 6) b') +
        (genElem k t ht 0 ^ e 0 * genElem k t ht 1 ^ e 1 * genElem k t ht 2 ^ e 2 *
            genElem k t ht 3 ^ e 3 * genElem k t ht 4 ^ e 4 * genElem k t ht 5 ^ e 5) *
          (genElem k t ht 6 ^ e 6 * ordMonom k t ht (fun i => e' i.castSucc) (e' 6) b' -
            ordMonom k t ht (fun i => e6 i.castSucc) (e6 6) b') := by
      have htele_alg : ∀ (a0 a1 a2 a3 a4 a5 a6 m0 m1 m2 m3 m4 m5 m6 m' : MonoidAlgebra k (Q t ht)),
          (a0 * a1 * a2 * a3 * a4 * a5 * a6) * m' - m0 =
          (a0 * m1 - m0) +
          a0 * (a1 * m2 - m1) +
          (a0 * a1) * (a2 * m3 - m2) +
          (a0 * a1 * a2) * (a3 * m4 - m3) +
          (a0 * a1 * a2 * a3) * (a4 * m5 - m4) +
          (a0 * a1 * a2 * a3 * a4) * (a5 * m6 - m5) +
          (a0 * a1 * a2 * a3 * a4 * a5) * (a6 * m' - m6) := by
        intros; noncomm_ring
      have hcs6 : (0 : Fin 6).castSucc = (0 : Fin 7) ∧ (1 : Fin 6).castSucc = (1 : Fin 7) ∧
          (2 : Fin 6).castSucc = (2 : Fin 7) ∧ (3 : Fin 6).castSucc = (3 : Fin 7) ∧
          (4 : Fin 6).castSucc = (4 : Fin 7) ∧ (5 : Fin 6).castSucc = (5 : Fin 7) :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      rw [← he0]
      have hlhs : ordMonom k t ht (fun i => e i.castSucc) (e 6) 0 =
          genElem k t ht 0 ^ e 0 * genElem k t ht 1 ^ e 1 * genElem k t ht 2 ^ e 2 *
          genElem k t ht 3 ^ e 3 * genElem k t ht 4 ^ e 4 * genElem k t ht 5 ^ e 5 *
          genElem k t ht 6 ^ e 6 := by
        simp only [ordMonom, hcs6.1, hcs6.2.1, hcs6.2.2.1, hcs6.2.2.2.1, hcs6.2.2.2.2.1,
          hcs6.2.2.2.2.2, pow_zero, mul_one]
      rw [hlhs]
      exact htele_alg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rw [htele]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.add_mem _ ht0 ht1) ht2) ht3) ht4) ht5) ht6
  conv_rhs => rw [orePoly_eq_sum k R]
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro b' _
  apply Submodule.sum_mem
  intro e' he'
  exact hterm b' e' _ (hR b' e' he')

/-- **Multiplicativity of `evalOre` modulo `F (d₁ + d₂ + 1)`**. -/
theorem evalOre_mul_sub_mem_F (t : ℕ) (ht : 2 ≤ t) {d₁ d₂ : ℕ} {P Q : OrePoly k}
    (hP : IsWeightedHomog k d₁ P) (hQ : IsWeightedHomog k d₂ Q) :
    evalOre k t ht P * evalOre k t ht Q - evalOre k t ht (oreMul k P Q) ∈
      F k t ht (d₁ + d₂ + 1) := by
  have hYpow : ∀ b : ℕ, genElem k t ht 7 ^ b * evalOre k t ht Q -
      evalOre k t ht ((leftMulY k)^[b] Q) ∈ F k t ht (b + d₂ + 1) := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [pow_succ', Function.iterate_succ_apply']
      have hid : genElem k t ht 7 * genElem k t ht 7 ^ b * evalOre k t ht Q -
          evalOre k t ht (leftMulY k ((leftMulY k)^[b] Q)) =
          genElem k t ht 7 * (genElem k t ht 7 ^ b * evalOre k t ht Q -
            evalOre k t ht ((leftMulY k)^[b] Q)) +
          (genElem k t ht 7 * evalOre k t ht ((leftMulY k)^[b] Q) -
            evalOre k t ht (leftMulY k ((leftMulY k)^[b] Q))) := by noncomm_ring
      rw [hid]
      apply Submodule.add_mem
      · have hY1 : genElem k t ht 7 ∈ F k t ht 1 := by
          simpa using word_mem_F k t ht [7] (by simp [genWeight] : 1 ≤ ([7].map genWeight).sum)
        exact F_antitone k t ht (by omega) (F_mul_mem k t ht hY1 ih)
      · exact F_antitone k t ht (by omega)
          (Y_mul_evalOre_sub_mem_F k t ht (isWeightedHomog_leftMulY_iter k b hQ))
  have hterm : ∀ (b : ℕ) (e : Fin 7 →₀ ℕ) (c : k), polyWeight e + b = d₁ →
      evalOre k t ht (Polynomial.monomial b (MvPolynomial.monomial e c)) * evalOre k t ht Q -
        evalOre k t ht (oreMul k (Polynomial.monomial b (MvPolynomial.monomial e c)) Q) ∈
      F k t ht (d₁ + d₂ + 1) := by
    intro b e c hw
    rw [evalOre_monomial_term, oreMul_monomial_left]
    have hCsmul : Polynomial.C (MvPolynomial.monomial e c) =
        c • Polynomial.C (MvPolynomial.monomial e (1 : k)) := by
      ext j
      by_cases hj : j = 0
      · subst hj; simp [MvPolynomial.smul_monomial]
      · simp [Polynomial.coeff_C, hj]
    rw [hCsmul, smul_mul_assoc, smul_mul_assoc, map_smul, ← smul_sub]
    apply Submodule.smul_mem
    have hsplit : ordMonom k t ht (fun i => e i.castSucc) (e 6) b =
        ordMonom k t ht (fun i => e i.castSucc) (e 6) 0 * genElem k t ht 7 ^ b := by
      simp [ordMonom]
    rw [hsplit, mul_assoc]
    have hid : ordMonom k t ht (fun i => e i.castSucc) (e 6) 0 *
          (genElem k t ht 7 ^ b * evalOre k t ht Q) -
        evalOre k t ht (Polynomial.C (MvPolynomial.monomial e (1 : k)) * (leftMulY k)^[b] Q) =
        ordMonom k t ht (fun i => e i.castSucc) (e 6) 0 *
          (genElem k t ht 7 ^ b * evalOre k t ht Q - evalOre k t ht ((leftMulY k)^[b] Q)) +
        (ordMonom k t ht (fun i => e i.castSucc) (e 6) 0 * evalOre k t ht ((leftMulY k)^[b] Q) -
          evalOre k t ht (Polynomial.C (MvPolynomial.monomial e (1 : k)) * (leftMulY k)^[b] Q)) := by
      noncomm_ring
    rw [hid]
    apply Submodule.add_mem
    · have hbaseF : ordMonom k t ht (fun i => e i.castSucc) (e 6) 0 ∈ F k t ht (polyWeight e) :=
        ordMonom_mem_F k t ht _ _ _ (by simp [monomWeight, polyWeight])
      exact F_antitone k t ht (by omega) (F_mul_mem k t ht hbaseF (hYpow b))
    · exact F_antitone k t ht (by omega)
        (base_mul_evalOre_sub_mem_F k t ht e (isWeightedHomog_leftMulY_iter k b hQ))
  have hore_sum : ∀ (S : Finset ℕ) (f : ℕ → OrePoly k),
      oreMul k (∑ b ∈ S, f b) Q = ∑ b ∈ S, oreMul k (f b) Q := by
    intro S f
    induction S using Finset.cons_induction with
    | empty => simp [oreMul]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, oreMul_add_left, ih]
  have hore_sum2 : ∀ (S : Finset (Fin 7 →₀ ℕ)) (f : (Fin 7 →₀ ℕ) → OrePoly k),
      oreMul k (∑ e ∈ S, f e) Q = ∑ e ∈ S, oreMul k (f e) Q := by
    intro S f
    induction S using Finset.cons_induction with
    | empty => simp [oreMul]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, oreMul_add_left, ih]
  conv_rhs => rw [orePoly_eq_sum k P]
  rw [hore_sum]
  simp_rw [hore_sum2]
  simp only [map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro b _
  apply Submodule.sum_mem
  intro e he
  exact hterm b e _ (hP b e he)

/-! ### 5. Level-`t` zero-divisor freedom for `k[H0Padic]` and `k[H₀]` -/

/-- For any finite subset `S ⊆ H0Padic`, there is `t ≥ 2` where `padicToQ t` is injective on `S`. -/
private lemma exists_level_injOn (S : Finset H0Padic) :
    ∃ t : ℕ, ∃ ht : 2 ≤ t, Set.InjOn (padicToQ t ht) (S : Set H0Padic) := by
  classical
  -- For each distinct pair `(g, h) ∈ S × S`, pick a level `t_{g, h}` separating them.
  have hpair : ∀ g h : H0Padic, g ≠ h → ∃ t : ℕ, ∃ ht : 2 ≤ t,
      padicToQ t ht g ≠ padicToQ t ht h := by
    intro g h hne
    have hmat : g.1.1 ≠ h.1.1 := fun hm => hne (Subtype.ext (Subtype.ext hm))
    have hex : ∃ i j : Fin 3, g.1.1 i j ≠ h.1.1 i j := by
      by_contra hall; push Not at hall
      exact hmat (Matrix.ext fun i j => hall i j)
    obtain ⟨i, j, hij⟩ := hex
    set d := g.1.1 i j - h.1.1 i j
    have hd : d ≠ 0 := sub_ne_zero.mpr hij
    let t := max 2 (d.valuation + 1)
    refine ⟨t, le_max_left _ _, fun heq => ?_⟩
    have hmod : PadicInt.toZModPow t (g.1.1 i j) = PadicInt.toZModPow t (h.1.1 i j) := by
      have := congrArg (fun X : Q t (le_max_left _ _) => X.1.1 i j) heq
      simpa [padicToQ, modPow2PadicHom, Matrix.SpecialLinearGroup.map_apply_coe] using this
    have hd0 : PadicInt.toZModPow t d = 0 := by rw [map_sub, hmod, sub_self]
    have hdvd : (2 : ℤ_[2]) ^ t ∣ d := by
      have hker := PadicInt.ker_toZModPow (p := 2) t
      have hmem : d ∈ RingHom.ker (PadicInt.toZModPow t : ℤ_[2] →+* ZMod (2 ^ t)) := hd0
      rw [hker, Ideal.mem_span_singleton] at hmem
      exact hmem
    set v := d.valuation
    have hdvd1 : (2 : ℤ_[2]) ^ (v + 1) ∣ d :=
      dvd_trans (pow_dvd_pow (2 : ℤ_[2]) (le_max_right _ _)) hdvd
    have hspec : d = (PadicInt.unitCoeff hd : ℤ_[2]) * (2 : ℤ_[2]) ^ v :=
      PadicInt.unitCoeff_spec hd
    rw [hspec, pow_succ] at hdvd1
    obtain ⟨c, hc⟩ := hdvd1
    have h2ne : (2 : ℤ_[2]) ^ v ≠ 0 := pow_ne_zero _ (by norm_num)
    have hu : (PadicInt.unitCoeff hd : ℤ_[2]) = 2 * c := by
      apply mul_right_cancel₀ h2ne
      calc (PadicInt.unitCoeff hd : ℤ_[2]) * (2 : ℤ_[2]) ^ v
          = (2 : ℤ_[2]) ^ v * 2 * c := hc
        _ = (2 * c) * (2 : ℤ_[2]) ^ v := by ring
    have hu_unit : IsUnit (PadicInt.toZModPow 1 (PadicInt.unitCoeff hd : ℤ_[2])) :=
      (PadicInt.unitCoeff hd).isUnit.map (PadicInt.toZModPow 1)
    have h0 : PadicInt.toZModPow 1 (PadicInt.unitCoeff hd : ℤ_[2]) = 0 := by
      rw [hu, map_mul]
      have h20 : PadicInt.toZModPow 1 (2 : ℤ_[2]) = 0 := by
        have hker := PadicInt.ker_toZModPow (p := 2) 1
        have hmem : (2 : ℤ_[2]) ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ 1} := by
          rw [pow_one, Nat.cast_ofNat]; exact Ideal.subset_span (Set.mem_singleton _)
        rw [← hker, RingHom.mem_ker] at hmem
        exact hmem
      rw [h20, zero_mul]
    rw [h0] at hu_unit
    have : Nontrivial (ZMod (2 ^ 1)) := ⟨⟨0, 1, by decide⟩⟩
    exact not_isUnit_zero hu_unit
  let pairs := (S ×ˢ S).filter fun p => p.1 ≠ p.2
  let tMax := pairs.sup fun p =>
    if h : p.1 ≠ p.2 then Classical.choose (hpair p.1 p.2 h) else 2
  let t := max 2 tMax
  refine ⟨t, le_max_left _ _, fun g hg h hh hq => ?_⟩
  by_contra hne
  have hmem : (g, h) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hg, hh⟩, hne⟩
  let t₀ := Classical.choose (hpair g h hne)
  obtain ⟨ht₀_ge, ht₀_ne⟩ := Classical.choose_spec (hpair g h hne)
  have ht₀_le : t₀ ≤ t := by
    have hle1 : t₀ ≤ tMax := by
      dsimp only [tMax]
      refine le_trans ?_ (Finset.le_sup hmem)
      simp [hne, t₀]
    exact le_trans hle1 (le_max_right _ _)
  have hred := congrArg (redQ ht₀_ge ht₀_le) hq
  rw [redQ_padicToQ ht₀_ge ht₀_le g, redQ_padicToQ ht₀_ge ht₀_le h] at hred
  exact ht₀_ne hred

/-- Abstract nonvanishing of `MonoidAlgebra.mapDomainAlgHom` when the map is injective on support. -/
private lemma mapDomainAlgHom_ne_zero_of_injOn {G H : Type*} [Monoid G] [Monoid H]
    (f : G →* H) (x : MonoidAlgebra k G)
    (hx_ne : x.coeff.support.Nonempty)
    (hx_inj : Set.InjOn f (x.coeff.support : Set G)) :
    MonoidAlgebra.mapDomainAlgHom k k f x ≠ 0 := by
  classical
  intro h0
  obtain ⟨g, hg⟩ := hx_ne
  have hcoeff : (Finsupp.mapDomain f x.coeff) (f g) = 0 := by
    have := congrArg (fun u : MonoidAlgebra k H => u.coeff (f g)) h0
    simpa [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain] using this
  have hsum0 : ∑ a' ∈ x.coeff.support with f a' = f g, x.coeff a' = 0 := by
    rw [← hcoeff, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a' _ => ?_
    simp [Finsupp.single_apply, eq_comm]
  have hsingle : ∑ a' ∈ x.coeff.support with f a' = f g, x.coeff a' = x.coeff g := by
    rw [Finset.sum_eq_single g]
    · intro a' ha' hne'
      exfalso
      rw [Finset.mem_filter] at ha'
      exact hne' (hx_inj ha'.1 hg ha'.2)
    · intro hnot; exact False.elim (hnot (Finset.mem_filter.mpr ⟨hg, rfl⟩))
  rw [hsingle] at hsum0
  exact Finsupp.mem_support_iff.mp hg hsum0

/-- **Characteristic-`2` zero-divisor freedom for `H0Padic`**. -/
theorem h0Padic_noZeroDivisors_char2_proved (k : Type*) [Field k] [CharP k 2] :
    NoZeroDivisors (MonoidAlgebra k H0Padic) := by
  classical
  refine ⟨fun {a b} hab => ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨ha, hb⟩ := hne
  have ha_supp : a.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h => ha (MonoidAlgebra.ext h)
  have hb_supp : b.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h => hb (MonoidAlgebra.ext h)
  obtain ⟨t₀, ht₀, hinj⟩ := exists_level_injOn (a.coeff.support ∪ b.coeff.support)
  let π (t : ℕ) (ht : 2 ≤ t) : MonoidAlgebra k H0Padic →ₐ[k] MonoidAlgebra k (Q t ht) :=
    MonoidAlgebra.mapDomainAlgHom k k (padicToQ t ht)
  have ha₀ : π t₀ ht₀ a ≠ 0 :=
    mapDomainAlgHom_ne_zero_of_injOn k (padicToQ t₀ ht₀) a ha_supp
      (hinj.mono fun x hx => Finset.mem_union_left _ hx)
  have hb₀ : π t₀ ht₀ b ≠ 0 :=
    mapDomainAlgHom_ne_zero_of_injOn k (padicToQ t₀ ht₀) b hb_supp
      (hinj.mono fun x hx => Finset.mem_union_right _ hx)
  -- Define filtration degree `v(u)` of a nonzero element `u ∈ k[Q_t]`: `u ∈ F v` and `u ∉ F (v + 1)`.
  have exists_deg : ∀ (t : ℕ) (ht : 2 ≤ t) (u : MonoidAlgebra k (Q t ht)), u ≠ 0 →
      ∃ d : ℕ, u ∈ F k t ht d ∧ u ∉ F k t ht (d + 1) := by
    intro t ht u hu
    obtain ⟨S, hS⟩ := F_exists_eq_bot k t ht
    have hex : ∃ s : ℕ, u ∉ F k t ht s := ⟨S, by rw [hS, Submodule.mem_bot]; exact hu⟩
    let s₁ := Nat.find hex
    have hs₁_not : u ∉ F k t ht s₁ := Nat.find_spec hex
    have hs₁_pos : 1 ≤ s₁ := by
      by_contra h0
      have hs0 : s₁ = 0 := by omega
      rw [hs0, F_zero_eq_top] at hs₁_not
      exact hs₁_not trivial
    refine ⟨s₁ - 1, ?_, ?_⟩
    · by_contra hnot
      exact Nat.find_min hex (show s₁ - 1 < s₁ by omega) hnot
    · have : s₁ - 1 + 1 = s₁ := by omega
      rwa [this]
  obtain ⟨Da, _, hDa_not⟩ := exists_deg t₀ ht₀ (π t₀ ht₀ a) ha₀
  obtain ⟨Db, _, hDb_not⟩ := exists_deg t₀ ht₀ (π t₀ ht₀ b) hb₀
  -- Pick a single level `t ≥ t₀` with `Da + Db < 2 ^ (t - 1)`.
  let t := max t₀ (Da + Db + 2)
  have ht_ge_t₀ : t₀ ≤ t := le_max_left _ _
  have ht : 2 ≤ t := ht₀.trans ht_ge_t₀
  have hbound : Da + Db < 2 ^ (t - 1) := by
    have h1 : Da + Db + 1 ≤ t - 1 := by omega
    calc Da + Db < Da + Db + 1 := Nat.lt_succ_self _
      _ ≤ t - 1 := h1
      _ < 2 ^ (t - 1) := Nat.lt_two_pow_self
  have hcomp_red : ∀ x : MonoidAlgebra k H0Padic,
      MonoidAlgebra.mapDomainAlgHom k k (redQ ht₀ ht_ge_t₀) (π t ht x) = π t₀ ht₀ x := by
    intro x
    refine monoidAlgebra_induction k (p := fun x =>
        MonoidAlgebra.mapDomainAlgHom k k (redQ ht₀ ht_ge_t₀) (π t ht x) = π t₀ ht₀ x) x
      (by simp)
      (fun u v hu hv => by rw [map_add, map_add, map_add, hu, hv])
      (fun g c => by
        simp only [π, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
          redQ_padicToQ])
  have hat_ne : π t ht a ≠ 0 := fun h => ha₀ (by rw [← hcomp_red a, h, map_zero])
  have hbt_ne : π t ht b ≠ 0 := fun h => hb₀ (by rw [← hcomp_red b, h, map_zero])
  obtain ⟨da, hda_mem, hda_not⟩ := exists_deg t ht (π t ht a) hat_ne
  obtain ⟨db, hdb_mem, hdb_not⟩ := exists_deg t ht (π t ht b) hbt_ne
  -- Monotonicity: `da ≤ Da` and `db ≤ Db`.
  have hda_le : da ≤ Da := by
    by_contra hgt
    have hmem0 : π t₀ ht₀ a ∈ F k t₀ ht₀ (Da + 1) := by
      rw [← hcomp_red a]
      exact mapDomain_F_le k ht₀ ht_ge_t₀ (Da + 1)
        ⟨π t ht a, F_antitone k t ht (by omega) hda_mem, rfl⟩
    exact hDa_not hmem0
  have hdb_le : db ≤ Db := by
    by_contra hgt
    have hmem0 : π t₀ ht₀ b ∈ F k t₀ ht₀ (Db + 1) := by
      rw [← hcomp_red b]
      exact mapDomain_F_le k ht₀ ht_ge_t₀ (Db + 1)
        ⟨π t ht b, F_antitone k t ht (by omega) hdb_mem, rfl⟩
    exact hDb_not hmem0
  have hsum_lt : da + db < 2 ^ (t - 1) := by omega
  -- Extract nonzero leading symbols `P ∈ OrePoly_{da}` and `Q ∈ OrePoly_{db}`.
  rw [F_eq_E] at hda_mem hdb_mem hda_not hdb_not
  obtain ⟨P, hP_hom, hPa_rem⟩ := exists_leading_ore k t ht da hda_mem
  obtain ⟨Q, hQ_hom, hQb_rem⟩ := exists_leading_ore k t ht db hdb_mem
  have hP_ne : P ≠ 0 := by
    intro hP0; rw [hP0, map_zero, sub_zero] at hPa_rem; exact hda_not hPa_rem
  have hQ_ne : Q ≠ 0 := by
    intro hQ0; rw [hQ0, map_zero, sub_zero] at hQb_rem; exact hdb_not hQb_rem
  -- Multiply in `OrePoly k` and compare in `k[Q_t]` modulo `F (da + db + 1) = E (da + db + 1)`.
  have hPQ_ne : oreMul k P Q ≠ 0 := oreMul_ne_zero k hP_ne hQ_ne
  have hPQ_hom : IsWeightedHomog k (da + db) (oreMul k P Q) := isWeightedHomog_oreMul k hP_hom hQ_hom
  have hPQ_not_E : evalOre k t ht (oreMul k P Q) ∉ E k t ht (da + db + 1) := fun hmem =>
    hPQ_ne (evalOre_eq_zero_of_mem_E_succ k t ht hsum_lt hPQ_hom hmem)
  -- `π_t(a * b) - evalOre (oreMul P Q) ∈ F (da + db + 1)`.
  have hdiff_F : π t ht (a * b) - evalOre k t ht (oreMul k P Q) ∈ F k t ht (da + db + 1) := by
    rw [map_mul]
    set ra := π t ht a - evalOre k t ht P
    set rb := π t ht b - evalOre k t ht Q
    have hra : ra ∈ F k t ht (da + 1) := (F_eq_E k t ht (da + 1)).symm ▸ hPa_rem
    have hrb : rb ∈ F k t ht (db + 1) := (F_eq_E k t ht (db + 1)).symm ▸ hQb_rem
    have hPaF : evalOre k t ht P ∈ F k t ht da := by
      have : evalOre k t ht P = π t ht a - ra := by dsimp only [ra]; abel
      rw [this]
      exact Submodule.sub_mem _ ((F_eq_E k t ht da).symm ▸ hda_mem) (F_antitone k t ht (by omega) hra)
    have hQbF : evalOre k t ht Q ∈ F k t ht db := by
      have : evalOre k t ht Q = π t ht b - rb := by dsimp only [rb]; abel
      rw [this]
      exact Submodule.sub_mem _ ((F_eq_E k t ht db).symm ▸ hdb_mem) (F_antitone k t ht (by omega) hrb)
    have hdecomp : π t ht a * π t ht b - evalOre k t ht (oreMul k P Q) =
        (evalOre k t ht P * evalOre k t ht Q - evalOre k t ht (oreMul k P Q)) +
        evalOre k t ht P * rb + ra * evalOre k t ht Q + ra * rb := by
      have ha_eq : π t ht a = evalOre k t ht P + ra := by dsimp only [ra]; abel
      have hb_eq : π t ht b = evalOre k t ht Q + rb := by dsimp only [rb]; abel
      rw [ha_eq, hb_eq]; noncomm_ring
    rw [hdecomp]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (evalOre_mul_sub_mem_F k t ht hP_hom hQ_hom)
      (F_antitone k t ht (by omega) (F_mul_mem k t ht hPaF hrb)))
      (F_antitone k t ht (by omega) (F_mul_mem k t ht hra hQbF)))
      (F_antitone k t ht (by omega) (F_mul_mem k t ht hra hrb))
  rw [hab, map_zero, zero_sub, neg_mem_iff, F_eq_E] at hdiff_F
  exact hPQ_not_E hdiff_F

/-- **Characteristic-`2` zero-divisor freedom for `H₀`** (via the embedding `H₀ ↪ H0Padic`). -/
theorem h0_noZeroDivisors_char2_proved (k : Type*) [Field k] [CharP k 2] :
    NoZeroDivisors (MonoidAlgebra k H0) := by
  have hpad := h0Padic_noZeroDivisors_char2_proved k
  let ι : MonoidAlgebra k H0 →ₐ[k] MonoidAlgebra k H0Padic :=
    MonoidAlgebra.mapDomainAlgHom k k h0ToPadic
  have hinj_zero : ∀ x : MonoidAlgebra k H0, ι x = 0 → x = 0 := by
    intro x hx
    by_contra hne
    have hsupp : x.coeff.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr fun h => hne (MonoidAlgebra.ext h)
    exact mapDomainAlgHom_ne_zero_of_injOn k h0ToPadic x hsupp
      (h0ToPadic_injective.injOn) hx
  refine ⟨fun {a b} hab => ?_⟩
  have h0 : ι a * ι b = 0 := by rw [← map_mul, hab, map_zero]
  rcases hpad.eq_zero_or_eq_zero_of_mul_eq_zero h0 with ha | hb
  · exact Or.inl (hinj_zero a ha)
  · exact Or.inr (hinj_zero b hb)

end LevelAlgebra

end H0Units.WeightedFiltration
