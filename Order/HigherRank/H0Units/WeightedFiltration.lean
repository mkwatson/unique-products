module

public import Order.HigherRank.H0Units.OreGraded
public import Order.HigherRank.H0Units.QLevel
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Weighted Ore-extension filtration on `k[Q_t]` and zero-divisor freedom in characteristic `2`

Proves `h0Padic_noZeroDivisors_char2_proved` and `h0_noZeroDivisors_char2_proved`: for every
field `k` of characteristic `2`, the group algebras `k[H0Padic]` and `k[H₀]` have no zero
divisors.

For each level `t ≥ 2`, the augmentation ideal of `k[Q_t]` is nilpotent and carries a weighted
two-sided filtration `F_s` with `w(Zᵢ) = 2` and `w(X) = w(Y) = 1`. Straightening generator words
modulo higher weight shows `F_s` equals the span `E_s` of bounded ordered monomials, whose
associated graded algebra below weight `2^(t-1)` agrees with the domain `OrePoly k` of
`Order.HigherRank.H0Units.OreGraded`. Choosing `t` large enough to separate the supports of two
nonzero elements `a, b ∈ k[H0Padic]` and exceed the sum of their filtration degrees detects
`a * b ≠ 0` in `k[Q_t]`.
-/

@[expose] public section

namespace H0Units.WeightedFiltration

open MonoidAlgebra MvPolynomial Polynomial H0Units.OreGraded H0Units.QLevel

/-! ### 1. Characteristic-`2` helpers and nilpotency of the augmentation ideal -/

section Char2Helpers

variable {R : Type*} [Ring R] [CharP R 2]

lemma char2_add_self (x : R) : x + x = 0 := by
  rw [← two_mul, show (2 : R) = ((2 : ℕ) : R) by norm_num, CharP.cast_eq_zero R 2, zero_mul]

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
  | succ m ih => rw [pow_succ, pow_mul, ih, char2_one_add_sq, ← pow_mul, ← pow_succ]

lemma char2_sub_one_pow_two_pow (x : R) (m : ℕ) : (x - 1) ^ (2 ^ m) = x ^ (2 ^ m) - 1 := by
  have hx : x = 1 + (x - 1) := by abel
  conv_rhs => rw [hx, char2_one_add_pow_two_pow]
  abel

end Char2Helpers

/-- The group algebra `k[G]` over a field of characteristic `2` has characteristic `2`. -/
private instance charP_monoidAlgebra_two (k : Type*) [Field k] [CharP k 2]
    (G : Type*) [Monoid G] : CharP k[G] 2 := by
  refine ⟨fun n => ?_⟩
  rw [← CharP.cast_eq_zero_iff k 2 n]
  constructor
  · intro h
    rw [← map_natCast (algebraMap k k[G])] at h
    simpa [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def] using
      congrArg (fun x : k[G] => x.coeff 1) h
  · intro h
    rw [← map_natCast (algebraMap k k[G]), h, map_zero]

section AugmentationNilpotent

variable (k : Type*) [Field k]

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
          augMap k H (MonoidAlgebra.mapDomainAlgHom k k f u) = augMap k G u := fun u => by
        refine monoidAlgebra_induction k
          (p := fun u => augMap k H (MonoidAlgebra.mapDomainAlgHom k k f u) = augMap k G u) u
          (by simp) (fun _ _ ha hb => by rw [map_add, map_add, map_add, ha, hb]) ?_
        intro g c
        simp [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single, augMap_single]
      rw [hcomp]; exact hx
    exact Submodule.subset_span ⟨_, hx', _, ih ⟨y, hy, rfl⟩, rfl⟩

private lemma mem_zpowers_iff_of_sq_eq_one {G : Type*} [Group G] {z : G} (hz : z ^ 2 = 1) (x : G) :
    x ∈ Subgroup.zpowers z ↔ x = 1 ∨ x = z := by
  have hzinv : z⁻¹ = z := inv_eq_of_mul_eq_one_right (by simpa [sq] using hz)
  have hnat : ∀ r : ℕ, z ^ r = 1 ∨ z ^ r = z := fun r => by
    induction r with
    | zero => exact Or.inl (pow_zero z)
    | succ r ih => rcases ih with h | h <;> simp [pow_succ, h, ← sq, hz]
  constructor
  · rintro ⟨m, rfl⟩
    cases m with
    | ofNat r => simpa using hnat r
    | negSucc r => rcases hnat (r + 1) with h | h <;> simp [zpow_negSucc, h, hzinv]
  · rintro (rfl | h)
    · exact Subgroup.one_mem _
    · rw [h]; exact Subgroup.mem_zpowers z

/-- The augmentation ideal of any finite `2`-group over a field of characteristic `2` is nilpotent. -/
theorem augPow_eq_bot_of_isPGroup2 [CharP k 2] :
    ∀ n : ℕ, ∀ (Q : Type*) [Group Q] [Finite Q], IsPGroup 2 Q → Nat.card Q ≤ n →
      ∃ N : ℕ, augPow k Q N = ⊥ := by
  intro n
  induction n with
  | zero => intro Q _ _ _ hcard; have := Nat.card_pos (α := Q); omega
  | succ n ih =>
    intro Q _ _ hQ hcard
    classical
    by_cases h1 : Nat.card Q ≤ 1
    · refine ⟨1, ?_⟩
      rw [eq_bot_iff, augPow, Submodule.span_le]
      rintro _ ⟨x, hx, y, _, rfl⟩
      have : Subsingleton Q := ⟨fun a b => by
        by_contra hne
        have := Finite.one_lt_card_iff_nontrivial.mpr ⟨⟨a, b, hne⟩⟩
        omega⟩
      have hx0 : x = 0 := by
        ext g
        have haug : ∀ u : MonoidAlgebra k Q, augMap k Q u = u.coeff.sum fun _ c => c := fun u => by
          refine monoidAlgebra_induction k
            (p := fun u => augMap k Q u = u.coeff.sum fun _ c => c) u (by simp)
            (fun a b ha hb => by
              rw [map_add, ha, hb]
              exact (Finsupp.sum_add_index (fun _ _ => rfl) (fun _ _ _ _ => rfl)).symm)
            (fun a c => by
              rw [augMap_single, MonoidAlgebra.coeff_single, Finsupp.sum_single_index rfl])
        have hsum : augMap k Q x = x.coeff g := by
          rw [haug x, Finsupp.sum_of_support_subset x.coeff
            (fun a _ => Finset.mem_singleton.mpr (Subsingleton.elim a g)) _ (fun _ _ => rfl),
            Finset.sum_singleton]
        rw [← hsum]; exact hx
      simp [hx0]
    · have : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      have : Fact (Nat.Prime 2) := ⟨by decide⟩
      have : Nontrivial (Subgroup.center Q) := hQ.center_nontrivial
      obtain ⟨⟨z, hz_cent⟩, hz_ne1⟩ := exists_ne (1 : Subgroup.center Q)
      have hz_ne : z ≠ 1 := fun h => hz_ne1 (Subtype.ext h)
      obtain ⟨m, hm⟩ := hQ z
      have hfind : ∃ j : ℕ, z ^ (2 ^ j) = 1 := ⟨m, hm⟩
      let j := Nat.find hfind
      have hj_spec : z ^ (2 ^ j) = 1 := Nat.find_spec hfind
      have hj_pos : 1 ≤ j := by
        by_contra h0; rw [show j = 0 by omega, pow_zero, pow_one] at hj_spec; exact hz_ne hj_spec
      let z₀ : Q := z ^ (2 ^ (j - 1))
      have hz₀_cent : z₀ ∈ Subgroup.center Q := Subgroup.pow_mem _ hz_cent _
      have hz₀_ne : z₀ ≠ 1 := Nat.find_min hfind (by omega)
      have hz₀_sq : z₀ ^ 2 = 1 := by
        rw [show z₀ ^ 2 = z ^ (2 ^ j) by rw [← pow_mul, ← pow_succ, show j - 1 + 1 = j by omega]]
        exact hj_spec
      let N : Subgroup Q := Subgroup.zpowers z₀
      have : N.Normal := Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr hz₀_cent)
      have hN_card : 2 ≤ Nat.card N :=
        Finite.one_lt_card_iff_nontrivial.mpr
          ⟨⟨⟨z₀, Subgroup.mem_zpowers z₀⟩, ⟨1, N.one_mem⟩, fun h => hz₀_ne (congrArg Subtype.val h)⟩⟩
      have hQ_quot_card : Nat.card (Q ⧸ N) ≤ n := by
        have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup N
        have hpos : 0 < Nat.card (Q ⧸ N) := Nat.card_pos
        nlinarith
      obtain ⟨M, hM⟩ := ih (Q ⧸ N) (hQ.to_quotient N) hQ_quot_card
      let q : MonoidAlgebra k Q →ₐ[k] MonoidAlgebra k (Q ⧸ N) :=
        MonoidAlgebra.mapDomainAlgHom k k (QuotientGroup.mk' N)
      let e : MonoidAlgebra k Q := MonoidAlgebra.single z₀ (1 : k) - 1
      have he_comm : ∀ r : MonoidAlgebra k Q, r * e = e * r := fun r => by
        refine monoidAlgebra_induction k (p := fun r => r * e = e * r) r (by simp)
          (fun _ _ ihu ihv => by rw [add_mul, mul_add, ihu, ihv])
          (fun g c => by
            simp only [e, mul_sub, sub_mul, mul_one, one_mul, MonoidAlgebra.single_mul_single]
            rw [Subgroup.mem_center_iff.mp hz₀_cent g])
      have he_sq : e * e = 0 := by
        have hsq : e ^ 2 = MonoidAlgebra.single (z₀ ^ 2) (1 : k) - 1 := by
          simpa [e, MonoidAlgebra.single_pow] using
            char2_sub_one_pow_two_pow (MonoidAlgebra.single z₀ (1 : k)) 1
        rw [← sq, hsq, hz₀_sq]; exact sub_self 1
      have hpre : ∀ a g : Q, QuotientGroup.mk' N a = QuotientGroup.mk' N g ↔ a = g ∨ a = g * z₀ := by
        intro a g
        rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
          mem_zpowers_iff_of_sq_eq_one hz₀_sq]
        have hzinv : z₀⁻¹ = z₀ := inv_eq_of_mul_eq_one_right (by simpa [sq] using hz₀_sq)
        constructor
        · rintro (h | h)
          · exact Or.inl (inv_mul_eq_one.mp h)
          · exact Or.inr (by calc a = a * (a⁻¹ * g * z₀⁻¹) := by rw [h, mul_inv_cancel, mul_one]
              _ = g * z₀ := by rw [hzinv]; group)
        · rintro (rfl | rfl)
          · exact Or.inl (inv_mul_cancel _)
          · exact Or.inr (by rw [show (g * z₀)⁻¹ * g = z₀⁻¹ by group, hzinv])
      have hker_mul : ∀ x : MonoidAlgebra k Q, q x = 0 → ∃ r : MonoidAlgebra k Q, x = r * e := by
        intro x hx
        have hpair : ∀ g : Q, x.coeff g + x.coeff (g * z₀) = 0 := by
          intro g
          have hq := congrArg (fun f : MonoidAlgebra k (Q ⧸ N) => f.coeff (QuotientGroup.mk' N g)) hx
          change (Finsupp.mapDomain (QuotientGroup.mk' N) x.coeff) (QuotientGroup.mk' N g) = 0 at hq
          have hq_sum : ∑ a ∈ x.coeff.support with QuotientGroup.mk' N a = QuotientGroup.mk' N g,
              x.coeff a = 0 := by
            rw [← hq, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.sum_filter]
            exact Finset.sum_congr rfl fun a _ => by simp [Finsupp.single_apply, eq_comm]
          have hne : g ≠ g * z₀ := fun h => hz₀_ne (by simpa using congrArg (g⁻¹ * ·) h.symm)
          have hfin : {a ∈ x.coeff.support | QuotientGroup.mk' N a = QuotientGroup.mk' N g} ⊆
              ({g, g * z₀} : Finset Q) := fun a ha => by
            rcases (hpre a g).mp (Finset.mem_filter.mp ha).2 with rfl | rfl <;> simp
          rw [← hq_sum, ← Finset.sum_pair hne]
          exact (Finset.sum_subset hfin fun a ha hnot => by
            by_cases hmem : a ∈ x.coeff.support
            · exact absurd (Finset.mem_filter.mpr ⟨hmem, (hpre a g).mpr (by simpa using ha)⟩) hnot
            · exact Finsupp.notMem_support_iff.mp hmem).symm
        let rep (c : Q ⧸ N) : Q := Quotient.out c
        let r : MonoidAlgebra k Q :=
          ∑ c ∈ (x.coeff.support.image (QuotientGroup.mk' N)),
            MonoidAlgebra.single (rep c) (x.coeff (rep c))
        refine ⟨r, ?_⟩
        ext g
        have hsingle_e : ∀ (h : Q) (v : k),
            (MonoidAlgebra.single h v * e).coeff g =
              (if h * z₀ = g then v else 0) + (if h = g then v else 0) := fun h v => by
          have h1 : MonoidAlgebra.single h v * e =
              MonoidAlgebra.single (h * z₀) v - MonoidAlgebra.single h v := by
            simp only [e, mul_sub, mul_one, MonoidAlgebra.single_mul_single]
          rw [h1, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, char2_sub_eq_add,
            MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
            Finsupp.single_apply, Finsupp.single_apply]
        simp only [r, Finset.sum_mul, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_sum]
        let c₀ : Q ⧸ N := QuotientGroup.mk' N g
        have hterm0 : ∀ c ∈ x.coeff.support.image (QuotientGroup.mk' N), c ≠ c₀ →
            (MonoidAlgebra.single (rep c) (x.coeff (rep c)) * e).coeff g = 0 := fun c _ hc => by
          rw [hsingle_e]
          have h1 : rep c ≠ g := fun h => hc (by simp [c₀, rep, ← h])
          have h2 : rep c * z₀ ≠ g := fun h => hc <| by
            have hmk : QuotientGroup.mk' N (rep c * z₀) = c := by
              rw [map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
                (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers z₀), mul_one]
              exact Quotient.out_eq c
            rw [← hmk, h]
          simp [h1, h2]
        by_cases hc₀ : c₀ ∈ x.coeff.support.image (QuotientGroup.mk' N)
        · rw [Finset.sum_eq_single c₀ hterm0 (fun h => absurd hc₀ h), hsingle_e]
          have hne : rep c₀ ≠ rep c₀ * z₀ :=
            fun h => hz₀_ne (by simpa using congrArg ((rep c₀)⁻¹ * ·) h.symm)
          have hrep : g = rep c₀ ∨ g = rep c₀ * z₀ := (hpre g (rep c₀)).mp (Quotient.out_eq c₀).symm
          rcases hrep with h1 | h2
          · rw [h1]; simp [hz₀_ne]
          · rw [h2]; simp only [↓reduceIte, hne, add_zero]
            have hp := hpair (rep c₀)
            rw [eq_neg_of_add_eq_zero_left hp, char2_neg_eq]
        · rw [Finset.sum_eq_zero fun c hc => hterm0 c hc (fun h => hc₀ (h ▸ hc))]
          by_contra hgx
          exact hc₀ (Finset.mem_image.mpr ⟨g, Finsupp.mem_support_iff.mpr hgx, rfl⟩)
      refine ⟨M + M, eq_bot_iff.mpr fun z hz => ?_⟩
      have hmul_bot : ∀ a b : MonoidAlgebra k Q, a ∈ augPow k Q M → b ∈ augPow k Q M → a * b = 0 := by
        intro a b ha hb
        obtain ⟨ra, rfl⟩ := hker_mul a <|
          (Submodule.mem_bot k).mp (hM ▸ augPow_map_le k (QuotientGroup.mk' N) M ⟨a, ha, rfl⟩)
        obtain ⟨rb, rfl⟩ := hker_mul b <|
          (Submodule.mem_bot k).mp (hM ▸ augPow_map_le k (QuotientGroup.mk' N) M ⟨b, hb, rfl⟩)
        calc (ra * e) * (rb * e) = ra * (e * rb) * e := by noncomm_ring
          _ = (ra * rb) * (e * e) := by rw [← he_comm rb]; noncomm_ring
          _ = 0 := by rw [he_sq, mul_zero]
      have hsplit : ∀ m : ℕ, augPow k Q (m + M) ≤
          Submodule.span k { w | ∃ a ∈ augPow k Q m, ∃ b ∈ augPow k Q M, w = a * b } := by
        intro m; induction m with
        | zero => exact fun u hu => Submodule.subset_span ⟨1, trivial, u, by simpa using hu, (one_mul u).symm⟩
        | succ m ihm =>
          rw [Nat.succ_add, augPow, Submodule.span_le]
          rintro _ ⟨x, hx, y, hy, rfl⟩
          refine Submodule.span_induction (p := fun y _ =>
              x * y ∈ Submodule.span k { w | ∃ a ∈ augPow k Q (m + 1), ∃ b ∈ augPow k Q M, w = a * b })
            ?_ (by rw [mul_zero]; exact Submodule.zero_mem _)
            (fun _ _ _ _ hu hv => by rw [mul_add]; exact Submodule.add_mem _ hu hv)
            (fun c _ _ hu => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu) (ihm hy)
          rintro _ ⟨a, ha, b, hb, rfl⟩
          rw [← mul_assoc]
          exact Submodule.subset_span ⟨x * a, Submodule.subset_span ⟨x, hx, a, ha, rfl⟩, b, hb, rfl⟩
      rw [Submodule.mem_bot]
      refine Submodule.span_induction (p := fun w _ => w = 0)
        (by rintro _ ⟨a, ha, b, hb, rfl⟩; exact hmul_bot a b ha hb) rfl
        (fun _ _ _ _ hu hv => by rw [hu, hv, add_zero]) (fun _ _ _ hu => by rw [hu, smul_zero])
        (hsplit M hz)

end AugmentationNilpotent

/-! ### 2. Weighted filtration `F_s`, ordered basis `E_s`, and `F_s = E_s` on `k[Q_t]` -/

section LevelAlgebra

variable (k : Type*) [Field k] [CharP k 2]

/-- The eight augmentation generators `Z₁, …, Z₆, X, Y` of `k[Q_t]`. -/
noncomputable def genElem (t : ℕ) (ht : 2 ≤ t) (j : Fin 8) : MonoidAlgebra k (Q t ht) :=
  MonoidAlgebra.single (qGen t ht j) 1 - 1

/-- Generator weights: `w(Zᵢ) = 2`, `w(X) = 1`, `w(Y) = 1`. -/
def genWeight : Fin 8 → ℕ
  | 6 | 7 => 1
  | _ => 2

lemma genWeight_le_two (j : Fin 8) : genWeight j ≤ 2 := by fin_cases j <;> decide

omit [CharP k 2] in
lemma genElem_mem_augSub (t : ℕ) (ht : 2 ≤ t) (j : Fin 8) :
    genElem k t ht j ∈ augSub k (Q t ht) :=
  single_sub_one_mem_augSub k _

omit [CharP k 2] in
lemma mapDomain_genElem {t₁ t₂ : ℕ} (h₁ : 2 ≤ t₁) (h₁₂ : t₁ ≤ t₂) (j : Fin 8) :
    MonoidAlgebra.mapDomainAlgHom k k (redQ h₁ h₁₂) (genElem k t₂ (h₁.trans h₁₂) j) =
      genElem k t₁ h₁ j := by
  simp [genElem, map_sub, map_one, redQ_qGen]

lemma genElem_pow_zero (t : ℕ) (ht : 2 ≤ t) (j : Fin 8) :
    genElem k t ht j ^ qGenExp t j = 0 := by
  have hexp : ∃ e, qGenExp t j = 2 ^ e := by
    fin_cases j <;> [exact ⟨t - 2, rfl⟩; exact ⟨t - 2, rfl⟩; exact ⟨t - 2, rfl⟩;
      exact ⟨t - 2, rfl⟩; exact ⟨t - 2, rfl⟩; exact ⟨t - 2, rfl⟩;
      exact ⟨t - 1, rfl⟩; exact ⟨t - 1, rfl⟩]
  obtain ⟨e, he⟩ := hexp
  rw [genElem, he, char2_sub_one_pow_two_pow, MonoidAlgebra.single_pow, one_pow,
    ← he, qGen_pow_eq_one]
  exact sub_self 1

/-- Weighted two-sided ideal filtration `F s`: span of unordered generator products of weight `≥ s`. -/
noncomputable def F (t : ℕ) (ht : 2 ≤ t) (s : ℕ) : Submodule k (MonoidAlgebra k (Q t ht)) :=
  Submodule.span k { u | ∃ l : List (Fin 8), s ≤ (l.map genWeight).sum ∧ u = (l.map (genElem k t ht)).prod }

omit [CharP k 2] in
lemma F_antitone (t : ℕ) (ht : 2 ≤ t) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    F k t ht s₂ ≤ F k t ht s₁ := by
  rw [F, Submodule.span_le]
  rintro _ ⟨l, hl, rfl⟩
  exact Submodule.subset_span ⟨l, h.trans hl, rfl⟩

omit [CharP k 2] in
lemma word_mem_F (t : ℕ) (ht : 2 ≤ t) (l : List (Fin 8)) {s : ℕ}
    (hs : s ≤ (l.map genWeight).sum) :
    (l.map (genElem k t ht)).prod ∈ F k t ht s :=
  Submodule.subset_span ⟨l, hs, rfl⟩

omit [CharP k 2] in
lemma genElem_pow_mem_F (t : ℕ) (ht : 2 ≤ t) (j : Fin 8) (m : ℕ) :
    genElem k t ht j ^ m ∈ F k t ht (genWeight j * m) := by
  have hprod : ((List.replicate m j).map (genElem k t ht)).prod = genElem k t ht j ^ m := by simp
  rw [← hprod]; exact word_mem_F k t ht _ (by simp [mul_comm])

omit [CharP k 2] in
lemma F_mul_mem (t : ℕ) (ht : 2 ≤ t) {r s : ℕ} {a b : MonoidAlgebra k (Q t ht)}
    (ha : a ∈ F k t ht r) (hb : b ∈ F k t ht s) :
    a * b ∈ F k t ht (r + s) := by
  refine Submodule.span_induction (p := fun a _ => a * b ∈ F k t ht (r + s)) ?_
    (by rw [zero_mul]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hu hv => by rw [add_mul]; exact Submodule.add_mem _ hu hv)
    (fun c _ _ hu => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu) ha
  rintro _ ⟨l₁, hl₁, rfl⟩
  refine Submodule.span_induction (p := fun b _ =>
      (l₁.map (genElem k t ht)).prod * b ∈ F k t ht (r + s)) ?_
    (by rw [mul_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hu hv => by rw [mul_add]; exact Submodule.add_mem _ hu hv)
    (fun c _ _ hu => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu) hb
  rintro _ ⟨l₂, hl₂, rfl⟩
  rw [← List.prod_append, ← List.map_append]
  exact word_mem_F k t ht (l₁ ++ l₂) (by rw [List.map_append, List.sum_append]; omega)

omit [CharP k 2] in
/-- Level transition preserves the filtration `F s`. -/
lemma mapDomain_F_le {t₁ t₂ : ℕ} (h₁ : 2 ≤ t₁) (h₁₂ : t₁ ≤ t₂) (s : ℕ) :
    (F k t₂ (h₁.trans h₁₂) s).map (MonoidAlgebra.mapDomainAlgHom k k (redQ h₁ h₁₂)).toLinearMap ≤
      F k t₁ h₁ s := by
  rw [Submodule.map_le_iff_le_comap, F, Submodule.span_le]
  rintro _ ⟨l, hl, rfl⟩
  change MonoidAlgebra.mapDomainAlgHom k k (redQ h₁ h₁₂)
      (l.map (genElem k t₂ (h₁.trans h₁₂))).prod ∈ F k t₁ h₁ s
  rw [map_list_prod, List.map_map,
    show List.map (⇑(MonoidAlgebra.mapDomainAlgHom k k (redQ h₁ h₁₂)) ∘ genElem k t₂ (h₁.trans h₁₂)) l =
      List.map (genElem k t₁ h₁) l from List.map_congr_left fun j _ => mapDomain_genElem k h₁ h₁₂ j]
  exact word_mem_F k t₁ h₁ l hl

/-- Ordered monomial `∏_{j : Fin 8} g_j^{e j}` in `k[Q_t]`. -/
noncomputable def ordProd (t : ℕ) (ht : 2 ≤ t) (e : Fin 8 → ℕ) : MonoidAlgebra k (Q t ht) :=
  ((List.finRange 8).map fun j => genElem k t ht j ^ e j).prod

/-- Weight of an exponent vector `e : Fin 8 → ℕ`: `∑ j, w_j * e j`. -/
def expWeight (e : Fin 8 → ℕ) : ℕ :=
  ∑ j : Fin 8, genWeight j * e j

/-- Exponent vector on `Fin 8` from `(e : Fin 7 →₀ ℕ)` and `Y`-exponent `b`. -/
def pairExp (e : Fin 7 →₀ ℕ) (b : ℕ) : Fin 8 → ℕ :=
  fun j => if h : j.val < 7 then e ⟨j.val, h⟩ else b

lemma expWeight_pairExp (e : Fin 7 →₀ ℕ) (b : ℕ) :
    expWeight (pairExp e b) = polyWeight e + b := by
  simp [expWeight, Fin.sum_univ_eight, pairExp, genWeight, polyWeight]
  ring

omit [CharP k 2] in
lemma list_prod_pow_mem_F (t : ℕ) (ht : 2 ≤ t) (L : List (Fin 8)) (e : Fin 8 → ℕ) :
    (L.map fun j => genElem k t ht j ^ e j).prod ∈
      F k t ht (L.map fun j => genWeight j * e j).sum := by
  induction L with
  | nil => exact word_mem_F k t ht [] le_rfl
  | cons j tl ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact F_mul_mem k t ht (genElem_pow_mem_F k t ht j (e j)) ih

omit [CharP k 2] in
lemma ordProd_mem_F (t : ℕ) (ht : 2 ≤ t) (e : Fin 8 → ℕ) {s : ℕ} (hs : s ≤ expWeight e) :
    ordProd k t ht e ∈ F k t ht s := by
  refine F_antitone k t ht (hs.trans (le_of_eq ?_)) (list_prod_pow_mem_F k t ht (List.finRange 8) e)
  rw [expWeight, Fin.sum_univ_def]

omit [CharP k 2] in
/-- `F k t ht 0 = ⊤`: the augmentation generators generate `k[Q_t]` as a `k`-algebra. -/
lemma F_zero_eq_top (t : ℕ) (ht : 2 ≤ t) : F k t ht 0 = ⊤ := by
  rw [eq_top_iff]
  intro u _
  refine monoidAlgebra_induction k u (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _) ?_
  intro g r
  rw [show MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : k) by simp [MonoidAlgebra.smul_single]]
  apply Submodule.smul_mem
  obtain ⟨⟨c, a, b⟩, rfl⟩ := (normalForm_bijective t ht).2 g
  have h1 : ∀ (j : Fin 8) (m : ℕ), MonoidAlgebra.single (qGen t ht j ^ m) (1 : k) ∈ F k t ht 0 := by
    intro j m
    rw [show MonoidAlgebra.single (qGen t ht j ^ m) (1 : k) = (1 + genElem k t ht j) ^ m by
      rw [show (1 : MonoidAlgebra k (Q t ht)) + genElem k t ht j = MonoidAlgebra.single (qGen t ht j) 1 by
        simp [genElem], MonoidAlgebra.single_pow, one_pow]]
    induction m with
    | zero => exact word_mem_F k t ht [] le_rfl
    | succ m ih =>
      rw [pow_succ, mul_add, mul_one]
      exact Submodule.add_mem _ ih
        (F_antitone k t ht (Nat.zero_le _)
          (F_mul_mem k t ht ih (by simpa using word_mem_F k t ht [j] (Nat.zero_le _))))
  have hprod : ∀ l : List (Q t ht), (∀ x ∈ l, MonoidAlgebra.single x (1 : k) ∈ F k t ht 0) →
      MonoidAlgebra.single l.prod (1 : k) ∈ F k t ht 0 := fun l hl => by
    induction l with
    | nil => exact word_mem_F k t ht [] le_rfl
    | cons x tl ih =>
      rw [List.prod_cons, show MonoidAlgebra.single (x * tl.prod) (1 : k) =
        MonoidAlgebra.single x 1 * MonoidAlgebra.single tl.prod 1 by simp [MonoidAlgebra.single_mul_single]]
      exact F_antitone k t ht (Nat.zero_le _)
        (F_mul_mem k t ht (hl x List.mem_cons_self) (ih fun y hy => hl y (List.mem_cons_of_mem _ hy)))
  have hnf_list : normalForm t ht (c, a, b) =
      [qGen t ht 0 ^ (c 0).val, qGen t ht 1 ^ (c 1).val, qGen t ht 2 ^ (c 2).val,
       qGen t ht 3 ^ (c 3).val, qGen t ht 4 ^ (c 4).val, qGen t ht 5 ^ (c 5).val,
       qGen t ht 6 ^ a.val, qGen t ht 7 ^ b.val].prod := by
    simp [normalForm, qGen, mul_assoc]
  rw [hnf_list]
  apply hprod
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h1 _ _

omit [CharP k 2] in
lemma F_mul_left_ideal (t : ℕ) (ht : 2 ≤ t) {s : ℕ} (r : MonoidAlgebra k (Q t ht))
    {x : MonoidAlgebra k (Q t ht)} (hx : x ∈ F k t ht s) : r * x ∈ F k t ht s := by
  simpa using F_mul_mem k t ht (show r ∈ F k t ht 0 by rw [F_zero_eq_top]; trivial) hx

omit [CharP k 2] in
lemma F_mul_right_ideal (t : ℕ) (ht : 2 ≤ t) {s : ℕ} {x : MonoidAlgebra k (Q t ht)}
    (hx : x ∈ F k t ht s) (r : MonoidAlgebra k (Q t ht)) : x * r ∈ F k t ht s := by
  simpa using F_mul_mem k t ht hx (show r ∈ F k t ht 0 by rw [F_zero_eq_top]; trivial)

/-- `F k t ht s = ⊥` for all sufficiently large `s`. -/
lemma F_exists_eq_bot (t : ℕ) (ht : 2 ≤ t) : ∃ S : ℕ, F k t ht S = ⊥ := by
  obtain ⟨N, hN⟩ := augPow_eq_bot_of_isPGroup2 k (Nat.card (Q t ht)) (Q t ht) (isPGroup_Q t ht) le_rfl
  refine ⟨2 * N, ?_⟩
  rw [eq_bot_iff, F, Submodule.span_le]
  rintro _ ⟨l, hl, rfl⟩
  have hsum_le : ∀ l' : List (Fin 8), (l'.map genWeight).sum ≤ 2 * l'.length := fun l' => by
    induction l' with
    | nil => simp
    | cons j tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; have := genWeight_le_two j; omega
  have hmem : ∀ (m : ℕ) (l' : List (Fin 8)), m ≤ l'.length →
      (l'.map (genElem k t ht)).prod ∈ augPow k (Q t ht) m := fun m => by
    induction m with
    | zero => intro _ _; trivial
    | succ m ihm =>
      intro l' hl'; cases l' with
      | nil => simp at hl'
      | cons j tl =>
        exact Submodule.subset_span ⟨genElem k t ht j, genElem_mem_augSub k t ht j,
          (tl.map (genElem k t ht)).prod, ihm tl (by simpa using hl'), rfl⟩
  rw [← hN]
  exact hmem N l (by have := hsum_le l; omega)

/-- Bounded ordered-monomial index type for `k[Q_t]`: `(j : Fin 8) → Fin (qGenExp t j)`. -/
abbrev MonomIdx (t : ℕ) := (j : Fin 8) → Fin (qGenExp t j)

/-- Bounded ordered monomial `M(p)` in `k[Q_t]`. -/
noncomputable def basisMonom (t : ℕ) (ht : 2 ≤ t) (p : MonomIdx t) : MonoidAlgebra k (Q t ht) :=
  ordProd k t ht fun j => (p j).val

def idxWeight {t : ℕ} (p : MonomIdx t) : ℕ :=
  expWeight fun j => (p j).val

/-- Ordered subspace filtration `E s`: span of bounded ordered monomials of weight `≥ s`. -/
noncomputable def E (t : ℕ) (ht : 2 ≤ t) (s : ℕ) : Submodule k (MonoidAlgebra k (Q t ht)) :=
  Submodule.span k { u | ∃ p : MonomIdx t, s ≤ idxWeight p ∧ u = basisMonom k t ht p }

omit [CharP k 2] in
lemma E_antitone (t : ℕ) (ht : 2 ≤ t) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    E k t ht s₂ ≤ E k t ht s₁ := by
  rw [E, Submodule.span_le]
  rintro _ ⟨p, hp, rfl⟩
  exact Submodule.subset_span ⟨p, h.trans hp, rfl⟩

omit [CharP k 2] in
lemma E_le_F (t : ℕ) (ht : 2 ≤ t) (s : ℕ) : E k t ht s ≤ F k t ht s := by
  rw [E, Submodule.span_le]
  rintro _ ⟨p, hp, rfl⟩
  exact ordProd_mem_F k t ht _ hp

omit [CharP k 2] in
lemma mem_E_iff (t : ℕ) (ht : 2 ≤ t) (s : ℕ) (u : MonoidAlgebra k (Q t ht)) :
    u ∈ E k t ht s ↔ ∃ c : MonomIdx t → k, (∀ p, c p ≠ 0 → s ≤ idxWeight p) ∧
      u = ∑ p : MonomIdx t, c p • basisMonom k t ht p := by
  constructor
  · intro hu
    refine Submodule.span_induction
      (p := fun v _ => ∃ c : MonomIdx t → k, (∀ p, c p ≠ 0 → s ≤ idxWeight p) ∧
        v = ∑ p : MonomIdx t, c p • basisMonom k t ht p) ?_
      ⟨0, fun _ h => absurd rfl h, by simp⟩
      (by rintro _ _ _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
          exact ⟨c₁ + c₂, fun p hp => by
            by_cases h1 : c₁ p = 0
            · exact hc₂ p (by simpa [h1] using hp)
            · exact hc₁ p h1, by simp [add_smul, Finset.sum_add_distrib]⟩)
      (by rintro r _ _ ⟨c, hc, rfl⟩
          exact ⟨fun p => r * c p, fun p hp => hc p (right_ne_zero_of_mul hp),
            by simp [Finset.smul_sum, smul_smul]⟩) hu
    rintro _ ⟨p₀, hp₀, rfl⟩
    classical
    refine ⟨fun p => if p = p₀ then 1 else 0, fun p hp => ?_, ?_⟩
    · have : p = p₀ := by by_contra hne; exact hp (ite_eq_right_iff.mpr fun h => absurd h hne)
      exact this ▸ hp₀
    · rw [Finset.sum_eq_single p₀]
      · simp
      · intro p _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ p₀) h
  · rintro ⟨c, hc, rfl⟩
    refine Submodule.sum_mem _ fun p _ => ?_
    by_cases hcp : c p = 0
    · simp [hcp]
    · exact Submodule.smul_mem _ (c p) (Submodule.subset_span ⟨p, hc p hcp, rfl⟩)

/-- Noncommutative distributivity of an ordered product over `Fin n` sums. -/
private lemma list_prod_sum_fin {R : Type*} [Semiring R] :
    ∀ {n : ℕ} {bound : Fin n → ℕ} (f : (j : Fin n) → Fin (bound j) → R),
      ((List.finRange n).map fun j => ∑ r : Fin (bound j), f j r).prod =
        ∑ r : (j : Fin n) → Fin (bound j), ((List.finRange n).map fun j => f j (r j)).prod := by
  intro n
  induction n with
  | zero =>
    intro bound f
    simp
  | succ n ih =>
    intro bound f
    simp only [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map, Function.comp_def]
    rw [ih (bound := fun j => bound j.succ) (f := fun j => f j.succ), Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type', ← (Fin.consEquiv fun j : Fin (n + 1) => Fin (bound j)).sum_comp]
    refine Finset.sum_congr rfl fun ⟨r₀, r'⟩ _ => ?_
    simp

/-- Convert `MonomIdx t` to the tuple expected by `QLevel.normalForm`. -/
private def idxToTuple {t : ℕ} (p : MonomIdx t) :
    (Fin 6 → Fin (2 ^ (t - 2))) × Fin (2 ^ (t - 1)) × Fin (2 ^ (t - 1)) :=
  (fun i => ⟨(p i.castSucc.castSucc).val, by have := (p i.castSucc.castSucc).isLt; fin_cases i <;> exact this⟩,
   ⟨(p 6).val, (p 6).isLt⟩, ⟨(p 7).val, (p 7).isLt⟩)

private lemma idxToTuple_injective (t : ℕ) : Function.Injective (idxToTuple (t := t)) := by
  intro p q h
  funext j
  fin_cases j
  · exact Fin.ext (congrArg Fin.val (congrFun (congrArg Prod.fst h) 0))
  · exact Fin.ext (congrArg Fin.val (congrFun (congrArg Prod.fst h) 1))
  · exact Fin.ext (congrArg Fin.val (congrFun (congrArg Prod.fst h) 2))
  · exact Fin.ext (congrArg Fin.val (congrFun (congrArg Prod.fst h) 3))
  · exact Fin.ext (congrArg Fin.val (congrFun (congrArg Prod.fst h) 4))
  · exact Fin.ext (congrArg Fin.val (congrFun (congrArg Prod.fst h) 5))
  · exact Fin.ext (congrArg Fin.val (congrArg (fun x => x.2.1) h))
  · exact Fin.ext (congrArg Fin.val (congrArg (fun x => x.2.2) h))

private lemma normalForm_idxToTuple (t : ℕ) (ht : 2 ≤ t) (p : MonomIdx t) :
    normalForm t ht (idxToTuple p) = ((List.finRange 8).map fun j => qGen t ht j ^ (p j).val).prod := by
  simp [normalForm, idxToTuple, List.finRange_succ, qGen, mul_assoc]

/-- Unitriangular expansion: the `2^(8t-14)` bounded ordered monomials are linearly independent. -/
lemma basisMonom_linearIndependent (t : ℕ) (ht : 2 ≤ t) :
    LinearIndependent k (basisMonom k t ht) := by
  classical
  have hbinom : ∀ (g : Q t ht) {N : ℕ} (m : Fin N),
      (MonoidAlgebra.single g (1 : k) - 1) ^ m.val =
        ∑ r : Fin N, (if r.val ≤ m.val then (m.val.choose r.val : k) else 0) •
          MonoidAlgebra.single (g ^ r.val) (1 : k) := by
    intro g N m
    rw [char2_sub_eq_add, (Commute.one_right (MonoidAlgebra.single g (1 : k))).add_pow m.val]
    have hsum1 : ∑ j ∈ Finset.range (m.val + 1),
        MonoidAlgebra.single g (1 : k) ^ j * 1 ^ (m.val - j) * (m.val.choose j : ℕ) =
        ∑ j ∈ Finset.range (m.val + 1),
          (m.val.choose j : k) • MonoidAlgebra.single (g ^ j) (1 : k) :=
      Finset.sum_congr rfl fun j _ => by
        rw [one_pow, mul_one, MonoidAlgebra.single_pow, one_pow, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul k]
    have hfilt : ∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val ≤ m.val),
        (m.val.choose r.val : k) • MonoidAlgebra.single (g ^ r.val) (1 : k) =
        ∑ r : Fin N, (if r.val ≤ m.val then (m.val.choose r.val : k) else 0) •
          MonoidAlgebra.single (g ^ r.val) (1 : k) := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
    rw [hsum1, ← hfilt]
    refine Finset.sum_nbij' (fun j => if h : j < N then ⟨j, h⟩ else ⟨0, m.pos⟩) (fun r => r.val)
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Finset.mem_range] at hj; simp [lt_of_lt_of_le hj m.isLt, Nat.le_of_lt_succ hj]⟩)
      (fun r hr => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hr).2; omega))
      (fun j hj => by rw [Finset.mem_range] at hj; simp [lt_of_lt_of_le hj m.isLt])
      (fun r _ => by simp [r.isLt])
      (fun j hj => by rw [Finset.mem_range] at hj; simp [lt_of_lt_of_le hj m.isLt])
  have hsingle_list : ∀ (l : List (Q t ht)),
      (l.map fun g => MonoidAlgebra.single g (1 : k)).prod = MonoidAlgebra.single l.prod (1 : k) := by
    intro l; induction l with
    | nil => rfl
    | cons g tl ih => simp [ih, MonoidAlgebra.single_mul_single]
  have hsmul_list : ∀ (l : List (Fin 8)) (c : Fin 8 → k) (v : Fin 8 → MonoidAlgebra k (Q t ht)),
      (l.map fun j => c j • v j).prod = (l.map c).prod • (l.map v).prod := by
    intro l c v; induction l with
    | nil => simp
    | cons a tl ih =>
      rw [List.map_cons, List.prod_cons, ih, smul_mul_assoc, mul_smul_comm, smul_smul,
        List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
  have hcoeff : ∀ (p q : MonomIdx t),
      (¬ (∀ j, (q j).val ≤ (p j).val) → (basisMonom k t ht p).coeff (normalForm t ht (idxToTuple q)) = 0) ∧
      (q = p → (basisMonom k t ht p).coeff (normalForm t ht (idxToTuple q)) = 1) := by
    intro p q
    have hexp : basisMonom k t ht p = ∑ r : MonomIdx t,
        (((List.finRange 8).map fun j =>
            if (r j).val ≤ (p j).val then ((p j).val.choose (r j).val : k) else 0).prod) •
          MonoidAlgebra.single (normalForm t ht (idxToTuple r)) (1 : k) := by
      simp only [basisMonom, ordProd, genElem, hbinom, list_prod_sum_fin]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hsmul_list, normalForm_idxToTuple, ← hsingle_list, List.map_map]
      rfl
    have hnf_inj : Function.Injective (fun r : MonomIdx t => normalForm t ht (idxToTuple r)) :=
      (normalForm_bijective t ht).1.comp (idxToTuple_injective t)
    rw [hexp, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single q]
    · simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_single,
        Finsupp.single_eq_same, smul_eq_mul, mul_one]
      constructor
      · intro hnot
        push Not at hnot
        obtain ⟨j₀, hj₀⟩ := hnot
        exact List.prod_eq_zero <| List.mem_map.mpr
          ⟨j₀, List.mem_finRange j₀, by simp [Nat.not_le.mpr hj₀]⟩
      · rintro rfl
        exact List.prod_eq_one fun x hx => by
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
          simp [Nat.choose_self]
    · intro r _ hrq
      have hne : normalForm t ht (idxToTuple r) ≠ normalForm t ht (idxToTuple q) :=
        fun h => hrq (hnf_inj h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ q) h
  rw [linearIndependent_iff']
  intro s f hsum p hp
  by_contra hfp
  let supp := s.filter fun q => f q ≠ 0
  let deg (q : MonomIdx t) : ℕ := ∑ j : Fin 8, (q j).val
  obtain ⟨q₀, hq₀_mem, hq₀_max⟩ := Finset.exists_max_image supp deg ⟨p, Finset.mem_filter.mpr ⟨hp, hfp⟩⟩
  have hq₀_s : q₀ ∈ s := (Finset.mem_filter.mp hq₀_mem).1
  have hfq₀ : f q₀ ≠ 0 := (Finset.mem_filter.mp hq₀_mem).2
  have heval := congrArg (fun u : MonoidAlgebra k (Q t ht) => u.coeff (normalForm t ht (idxToTuple q₀))) hsum
  rw [MonoidAlgebra.coeff_zero, Finsupp.zero_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at heval
  have hterm : ∀ q ∈ s, q ≠ q₀ → (f q • basisMonom k t ht q).coeff (normalForm t ht (idxToTuple q₀)) = 0 := by
    intro q hqs hne
    by_cases hfq : f q = 0
    · simp [hfq]
    · have hle_deg : deg q ≤ deg q₀ := hq₀_max q (Finset.mem_filter.mpr ⟨hqs, hfq⟩)
      have hnot_le : ¬ ∀ j : Fin 8, (q₀ j).val ≤ (q j).val := fun hle => by
        obtain ⟨j₀, hj₀⟩ : ∃ j : Fin 8, (q₀ j).val ≠ (q j).val := by
          by_contra hall; push Not at hall; exact hne (funext fun j => Fin.ext (hall j)).symm
        have hlt : deg q₀ < deg q := Finset.sum_lt_sum (fun j _ => hle j)
          ⟨j₀, Finset.mem_univ j₀, lt_of_le_of_ne (hle j₀) hj₀⟩
        omega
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
      u ∈ F k t ht (2 ^ (r - 1)) → (1 + u) ^ m - 1 ∈ F k t ht (2 ^ (r - 1)) := fun u m hu => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show (1 + u) ^ (m + 1) - 1 = ((1 + u) ^ m - 1) * (1 + u) + u by rw [pow_succ]; noncomm_ring]
      exact Submodule.add_mem _ (F_mul_right_ideal k t ht ih (1 + u)) hu
  have hprod_sub : ∀ (x y : MonoidAlgebra k (Q t ht)),
      x - 1 ∈ F k t ht (2 ^ (r - 1)) → y - 1 ∈ F k t ht (2 ^ (r - 1)) →
      x * y - 1 ∈ F k t ht (2 ^ (r - 1)) := fun x y hx hy => by
    rw [show x * y - 1 = (x - 1) * y + (y - 1) by noncomm_ring]
    exact Submodule.add_mem _ (F_mul_right_ideal k t ht hx y) hy
  have hgen_mem : ∀ (j : Fin 8) (n : ℕ), qGenExp r j ∣ n →
      MonoidAlgebra.single (qGen t ht j ^ n) (1 : k) - 1 ∈ F k t ht (2 ^ (r - 1)) := by
    intro j n ⟨m, hm⟩
    have hexp : ∃ e, qGenExp r j = 2 ^ e ∧ genWeight j * qGenExp r j = 2 ^ (r - 1) := by
      fin_cases j
      all_goals
        first
        | exact ⟨r - 2, rfl, by simp [genWeight, qGenExp, ← pow_succ', show r - 2 + 1 = r - 1 by omega]⟩
        | exact ⟨r - 1, rfl, by simp [genWeight, qGenExp]⟩
    obtain ⟨e, he, hw⟩ := hexp
    rw [hm, pow_mul,
      show MonoidAlgebra.single ((qGen t ht j ^ qGenExp r j) ^ m) (1 : k) =
        ((1 + genElem k t ht j) ^ qGenExp r j) ^ m by
          rw [show (1 : MonoidAlgebra k (Q t ht)) + genElem k t ht j = MonoidAlgebra.single (qGen t ht j) 1 by
            simp [genElem], MonoidAlgebra.single_pow, one_pow, MonoidAlgebra.single_pow, one_pow],
      he, char2_one_add_pow_two_pow, ← he]
    exact hfactor _ m (hw ▸ genElem_pow_mem_F k t ht j (qGenExp r j))
  have hnf_single : MonoidAlgebra.single (normalForm t ht (c, a, b)) (1 : k) =
      MonoidAlgebra.single (qGen t ht 0 ^ (c 0).val) 1 *
      MonoidAlgebra.single (qGen t ht 1 ^ (c 1).val) 1 *
      MonoidAlgebra.single (qGen t ht 2 ^ (c 2).val) 1 *
      MonoidAlgebra.single (qGen t ht 3 ^ (c 3).val) 1 *
      MonoidAlgebra.single (qGen t ht 4 ^ (c 4).val) 1 *
      MonoidAlgebra.single (qGen t ht 5 ^ (c 5).val) 1 *
      MonoidAlgebra.single (qGen t ht 6 ^ a.val) 1 *
      MonoidAlgebra.single (qGen t ht 7 ^ b.val) 1 := by
    simp [normalForm, qGen, MonoidAlgebra.single_mul_single]
  rw [hnf_single]
  exact hprod_sub _ _ (hprod_sub _ _ (hprod_sub _ _ (hprod_sub _ _ (hprod_sub _ _
    (hprod_sub _ _ (hprod_sub _ _ (hgen_mem 0 _ (hc 0)) (hgen_mem 1 _ (hc 1)))
      (hgen_mem 2 _ (hc 2))) (hgen_mem 3 _ (hc 3))) (hgen_mem 4 _ (hc 4)))
    (hgen_mem 5 _ (hc 5))) (hgen_mem 6 _ ha)) (hgen_mem 7 _ hb)

private lemma zGen_sub_one_dvd_four (t : ℕ) (ht : 2 ≤ t) (i : Fin 6) (r s : Fin 3) :
    (2 ^ 2 : ℕ) ∣ ((zGen t ht i).1.1 r s - (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ t))) r s).val := by
  have hred : redSL3 ht (zGen t ht i).1 = 1 := by
    have h4 := redQ_zGen le_rfl ht i
    rw [show zGen 2 le_rfl i = 1 by simpa using zGen_pow_eq_one 2 le_rfl i] at h4
    exact congrArg Subtype.val h4
  have hsub0 : ZMod.castHom (pow_dvd_pow 2 ht) (ZMod (2 ^ 2))
      ((zGen t ht i).1.1 r s - (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ t))) r s) = 0 := by
    rw [map_sub, show ZMod.castHom (pow_dvd_pow 2 ht) (ZMod (2 ^ 2)) ((zGen t ht i).1.1 r s) =
      (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ 2))) r s by
        simpa [redSL3, Matrix.SpecialLinearGroup.map_apply_coe] using
          congrArg (fun X : Matrix.SpecialLinearGroup (Fin 3) (ZMod (2 ^ 2)) => X.1 r s) hred]
    by_cases hrs : r = s
    · subst hrs; simp only [Matrix.one_apply_eq, map_one, sub_self]
    · simp [Matrix.one_apply_ne hrs]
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
      · simp [Matrix.one_apply_ne hrs]
    rw [h2, show ZMod.castHom (pow_dvd_pow 2 ht) (ZMod (2 ^ 2)) (g.1.1 r s) = (redSL3 ht g.1).1 r s from rfl]
    rcases g.2 with h0 | h1 | h2 | h3
    · rw [h0]; fin_cases r <;> fin_cases s <;> decide
    · rw [h1]; fin_cases r <;> fin_cases s <;> decide
    · rw [h2]; fin_cases r <;> fin_cases s <;> decide
    · rw [h3]; fin_cases r <;> fin_cases s <;> decide
  rw [← ZMod.natCast_eq_zero_iff]
  simpa [ZMod.castHom_apply, ZMod.cast_natCast (pow_dvd_pow 2 (by omega : 1 ≤ t))] using hsub0

omit [CharP k 2] in
private lemma gen_comm_of_commutator (t : ℕ) (ht : 2 ≤ t) (g h : Q t ht) {s : ℕ}
    (hcomm : MonoidAlgebra.single (g⁻¹ * h⁻¹ * g * h) (1 : k) - 1 ∈ F k t ht s) :
    (MonoidAlgebra.single g (1 : k) - 1) * (MonoidAlgebra.single h 1 - 1) -
    (MonoidAlgebra.single h 1 - 1) * (MonoidAlgebra.single g 1 - 1) ∈ F k t ht s := by
  have hid :
      (MonoidAlgebra.single g (1 : k) - 1) * (MonoidAlgebra.single h 1 - 1) -
      (MonoidAlgebra.single h 1 - 1) * (MonoidAlgebra.single g 1 - 1) =
      MonoidAlgebra.single (h * g) (1 : k) * (MonoidAlgebra.single (g⁻¹ * h⁻¹ * g * h) 1 - 1) := by
    have h1 : MonoidAlgebra.single (h * g) (1 : k) * MonoidAlgebra.single (g⁻¹ * h⁻¹ * g * h) 1 =
        MonoidAlgebra.single (g * h) 1 := by rw [MonoidAlgebra.single_mul_single, mul_one]; congr 1; group
    conv_rhs => rw [mul_sub, mul_one, h1]
    calc (MonoidAlgebra.single g (1 : k) - 1) * (MonoidAlgebra.single h 1 - 1) -
            (MonoidAlgebra.single h 1 - 1) * (MonoidAlgebra.single g 1 - 1)
        = MonoidAlgebra.single g 1 * MonoidAlgebra.single h 1 -
          MonoidAlgebra.single h 1 * MonoidAlgebra.single g 1 := by noncomm_ring
      _ = MonoidAlgebra.single (g * h) 1 - MonoidAlgebra.single (h * g) 1 := by
          simp [MonoidAlgebra.single_mul_single]
  rw [hid]
  exact F_mul_left_ideal k t ht _ hcomm

/-- All `Z_j Z_i - Z_i Z_j ∈ F 5`, `X Z_i - Z_i X ∈ F 4`, `Y Z_i - Z_i Y ∈ F 4`. -/
lemma gen_comm_mem_F (t : ℕ) (ht : 2 ≤ t) (i j : Fin 8) (hij : i < j)
    (hnotYX : ¬ (i = 6 ∧ j = 7)) :
    genElem k t ht j * genElem k t ht i - genElem k t ht i * genElem k t ht j ∈
      F k t ht (genWeight j + genWeight i + 1) := by
  have hker_of_pq : ∀ (p q r₀ : ℕ) (_ : 2 ≤ r₀) (_ : r₀ ≤ p + q) (g h : Q t ht),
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
            ZMod.castHom (pow_dvd_pow 2 hdt) (ZMod (2 ^ d)) ((u.1.1 - 1) a' b') = 0 := fun a' b' => by
          simpa [ZMod.castHom_apply, ZMod.cast_natCast (pow_dvd_pow 2 hdt)] using
            (ZMod.natCast_eq_zero_iff _ (2 ^ d)).mpr (hu a' b')
        have h0 : ZMod.castHom (pow_dvd_pow 2 hdt) (ZMod (2 ^ d)) (((u⁻¹).1.1 - 1) a b) = 0 := by
          rw [hsub, Matrix.mul_apply, map_sum]
          exact Finset.sum_eq_zero fun c _ => by rw [map_mul, hcast c b, mul_zero]
        rw [← ZMod.natCast_eq_zero_iff]
        simpa [ZMod.castHom_apply, ZMod.cast_natCast (pow_dvd_pow 2 hdt)] using h0
      · have hu1 : u.1.1 - 1 = 0 := Matrix.ext fun a' b' => by
          simpa [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_zero_iff _ (2 ^ t)).mpr
            (dvd_trans (pow_dvd_pow 2 (by omega : t ≤ d)) (hu a' b'))
        have hzero : ((u⁻¹).1.1 - 1) a b = 0 := by rw [hsub, hu1, mul_zero]; rfl
        rw [Matrix.sub_apply] at hzero; rw [hzero]; simp
    have hcomm_eq : g⁻¹ * h⁻¹ * (g⁻¹)⁻¹ * (h⁻¹)⁻¹ = g⁻¹ * h⁻¹ * g * h := by group
    by_cases htr : r₀ ≤ t
    · have hker := commutator_mem_ker_redQ ht hr₀ htr hpq g⁻¹ h⁻¹ (hinv_dvd g p hg) (hinv_dvd h q hh)
      rw [hcomm_eq] at hker
      exact single_sub_one_mem_F_of_redQ_eq_one k hr₀ htr _ hker
    · have hker := commutator_mem_ker_redQ ht ht le_rfl (by omega) g⁻¹ h⁻¹ (hinv_dvd g p hg) (hinv_dvd h q hh)
      rw [hcomm_eq] at hker
      have h1 : g⁻¹ * h⁻¹ * g * h = 1 := Subtype.ext <| Subtype.ext <| Matrix.ext fun a b => by
        simpa [redQ, redSL3, Matrix.SpecialLinearGroup.map_apply_coe] using
          congrArg (fun X : Q t ht => X.1.1 a b) hker
      rw [h1, show MonoidAlgebra.single (1 : Q t ht) (1 : k) - 1 = 0 from sub_self 1]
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
  have hXN : X ^ N = 0 := genElem_pow_zero k t ht 6
  have hN2 : 2 ≤ N := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  have hx_eq : MonoidAlgebra.single (xGen t ht) (1 : k) = 1 + X := by simp [X, genElem, qGen]
  have hy_eq : MonoidAlgebra.single (yGen t ht) (1 : k) = 1 + Y := by simp [Y, genElem, qGen]
  have hxinv_eq : MonoidAlgebra.single (xGen t ht)⁻¹ (1 : k) = ∑ j ∈ Finset.range N, X ^ j := by
    have hgeom : ∀ m : ℕ, (1 + X) * (∑ j ∈ Finset.range m, X ^ j) = 1 + X ^ m := fun m => by
      induction m with
      | zero => rw [Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero, char2_add_self]
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih, add_mul, one_mul, ← pow_succ',
          add_assoc, ← add_assoc (X ^ m), char2_add_self, zero_add]
    have hinv_mul : MonoidAlgebra.single (xGen t ht)⁻¹ (1 : k) * (1 + X) = 1 := by
      rw [← hx_eq, MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one]; rfl
    calc MonoidAlgebra.single (xGen t ht)⁻¹ (1 : k)
        = (MonoidAlgebra.single (xGen t ht)⁻¹ 1 * (1 + X)) * ∑ j ∈ Finset.range N, X ^ j := by
          rw [mul_assoc, hgeom N, hXN, add_zero, mul_one]
      _ = ∑ j ∈ Finset.range N, X ^ j := by rw [hinv_mul, one_mul]
  have hyx : (1 + Y) * (1 + X) = (∑ j ∈ Finset.range N, X ^ j) * (1 + Y) := by
    rw [← hy_eq, ← hx_eq, ← hxinv_eq, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, yGen_mul_xGen]
  set tail := ∑ j ∈ Finset.range (N - 2), X ^ (j + 2)
  have hsum_split : ∑ j ∈ Finset.range N, X ^ j = 1 + X + tail := by
    conv_lhs => rw [show N = (N - 2) + 2 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [pow_zero, Nat.zero_add, pow_one]; dsimp only [tail]; abel
  have hYX_eq : Y * X - (X * Y + X ^ 2) = tail * Y + (tail - X ^ 2) := by
    rw [hsum_split] at hyx
    have h1 : 1 + X + Y + Y * X = 1 + X + tail + Y + X * Y + tail * Y := by
      calc 1 + X + Y + Y * X = (1 + Y) * (1 + X) := by noncomm_ring
        _ = (1 + X + tail) * (1 + Y) := hyx
        _ = 1 + X + tail + Y + X * Y + tail * Y := by noncomm_ring
    have h2 : Y * X = tail + X * Y + tail * Y := by
      calc Y * X = (1 + X + Y + Y * X) - (1 + X + Y) := by abel
        _ = (1 + X + tail + Y + X * Y + tail * Y) - (1 + X + Y) := by rw [h1]
        _ = tail + X * Y + tail * Y := by abel
    rw [h2, char2_sub_eq_add, char2_sub_eq_add]
    calc tail + X * Y + tail * Y + (X * Y + X ^ 2)
        = tail * Y + (tail + X ^ 2) + (X * Y + X * Y) := by abel
      _ = tail * Y + (tail + X ^ 2) := by rw [char2_add_self, add_zero]
  rw [hYX_eq]
  have hXpow : ∀ m : ℕ, X ^ m ∈ F k t ht m := fun m => by
    simpa [X, genWeight] using genElem_pow_mem_F k t ht 6 m
  have htailY : tail * Y ∈ F k t ht 3 :=
    F_antitone k t ht (by omega) <| F_mul_mem k t ht
      (show tail ∈ F k t ht 2 from
        Submodule.sum_mem _ fun j _ => F_antitone k t ht (by omega) (hXpow (j + 2)))
      (show Y ∈ F k t ht 1 from by simpa [Y, genWeight] using genElem_pow_mem_F k t ht 7 1)
  have htail3 : tail - X ^ 2 ∈ F k t ht 3 := by
    by_cases hN2' : N = 2
    · rw [show tail = 0 by simp [tail, hN2'],
        show X ^ 2 = 0 from (congrArg (X ^ ·) hN2'.symm).trans hXN, sub_self]
      exact Submodule.zero_mem _
    · have hsplit3 : tail = X ^ 2 + ∑ j ∈ Finset.range (N - 3), X ^ (j + 3) := by
        dsimp only [tail]
        rw [show N - 2 = (N - 3) + 1 by omega, Finset.sum_range_succ', Nat.zero_add, add_comm]
      rw [hsplit3, add_sub_cancel_left]
      exact Submodule.sum_mem _ fun j _ => F_antitone k t ht (by omega) (hXpow (j + 3))
  exact Submodule.add_mem _ htailY htail3

omit [CharP k 2] in
/-- Sorted list of `Fin 8` indices produces the corresponding ordered monomial `ordProd`. -/
private lemma sorted_list_prod_eq_ordProd (t : ℕ) (ht : 2 ≤ t) (u : List (Fin 8))
    (hu : u.Pairwise (· ≤ ·)) :
    (u.map (genElem k t ht)).prod = ordProd k t ht (fun j => u.count j) := by
  have haux : ∀ (k₀ : ℕ) (v : List (Fin 8)), v.Pairwise (· ≤ ·) → (∀ x ∈ v, k₀ ≤ x.val) →
      (v.map (genElem k t ht)).prod =
        (((List.finRange 8).drop k₀).map fun j => genElem k t ht j ^ v.count j).prod := by
    intro k₀ v hv hge
    induction v generalizing k₀ with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.count_nil, pow_zero]
      exact (List.prod_eq_one fun _ hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl).symm
    | cons a tl ih =>
      rw [List.pairwise_cons] at hv
      have hak : k₀ ≤ a.val := hge a List.mem_cons_self
      have hdrop : (List.finRange 8).drop k₀ =
          ((List.finRange 8).drop k₀).take (a.val - k₀) ++ a :: (List.finRange 8).drop (a.val + 1) := by
        have hsplit := (List.take_append_drop (a.val - k₀) ((List.finRange 8).drop k₀)).symm
        rw [List.drop_drop, show k₀ + (a.val - k₀) = a.val by omega] at hsplit
        have hcons : (List.finRange 8).drop a.val = a :: (List.finRange 8).drop (a.val + 1) := by
          rw [List.drop_eq_getElem_cons (by simp [a.isLt])]; simp
        rwa [hcons] at hsplit
      have hpre1 : ((((List.finRange 8).drop k₀).take (a.val - k₀)).map
          fun j => genElem k t ht j ^ (a :: tl).count j).prod = 1 := by
        refine List.prod_eq_one fun x hx => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        have hlt : j.val < a.val := by
          obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hj
          simp only [List.length_take, List.length_drop, List.length_finRange] at hidx
          rw [List.getElem_take, List.getElem_drop, List.getElem_finRange] at hget
          rw [← hget]; dsimp; omega
        have hnotmem : j ∉ a :: tl := fun hm => by
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact Nat.lt_irrefl _ hlt
          · exact Nat.not_le.mpr hlt (hv.1 j hm')
        rw [List.count_eq_zero.mpr hnotmem, pow_zero]
      have htail_eq : (((List.finRange 8).drop (a.val + 1)).map
          fun j => genElem k t ht j ^ (a :: tl).count j) =
          (((List.finRange 8).drop (a.val + 1)).map fun j => genElem k t ht j ^ tl.count j) := by
        refine List.map_congr_left fun j hj => ?_
        have hgt : a.val < j.val := by
          obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hj
          rw [List.getElem_drop, List.getElem_finRange] at hget
          rw [← hget]; dsimp; omega
        have hne : j ≠ a := fun h => by subst h; exact Nat.lt_irrefl _ hgt
        simp [List.count_cons, beq_false_of_ne hne.symm]
      have htl_drop : (tl.map (genElem k t ht)).prod =
          genElem k t ht a ^ tl.count a *
          (((List.finRange 8).drop (a.val + 1)).map fun j => genElem k t ht j ^ tl.count j).prod := by
        rw [ih a.val hv.2 (fun x hx => hv.1 x hx),
          List.drop_eq_getElem_cons (by simp [a.isLt])]
        simp
      rw [hdrop, List.map_append, List.prod_append, hpre1, one_mul, List.map_cons, List.prod_cons,
        List.map_cons, List.prod_cons, List.count_cons_self, pow_succ', htail_eq, mul_assoc, ← htl_drop]
  simpa [ordProd] using haux 0 u hu (fun _ _ => Nat.zero_le _)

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
    intro m; induction m using Nat.strong_induction_on with
    | h m ihm =>
      have inner : ∀ inv : ℕ, ∀ u : List (Fin 8), numY u = m → invCount u = inv →
          (u.map (genElem k t ht)).prod ∈
            E k t ht (u.map genWeight).sum ⊔ F k t ht ((u.map genWeight).sum + 1) := by
        intro inv; induction inv using Nat.strong_induction_on with
        | h inv ihinv =>
          intro u hnum hinv
          have hadj : (∃ p q : List (Fin 8), ∃ a b : Fin 8, b < a ∧ u = p ++ a :: b :: q) ∨
              u.Pairwise (· ≤ ·) := by
            clear hnum hinv ihm ihinv
            induction u with
            | nil => exact Or.inr List.Pairwise.nil
            | cons a tl ih =>
              rcases ih with ⟨p, q, x, y, hxy, rfl⟩ | hpw
              · exact Or.inl ⟨a :: p, q, x, y, hxy, rfl⟩
              · cases tl with
                | nil => right; simp
                | cons b tl' =>
                  by_cases hba : b < a
                  · exact Or.inl ⟨[], tl', a, b, hba, rfl⟩
                  · right
                    have hab : a ≤ b := not_lt.mp hba
                    rw [List.pairwise_cons] at hpw ⊢
                    exact ⟨fun z hz => (List.mem_cons.mp hz).elim (fun h => h ▸ hab) (fun h => hab.trans (hpw.1 z h)),
                      List.pairwise_cons.mpr hpw⟩
          rcases hadj with ⟨p, q, a, b, hba, rfl⟩ | hsorted
          · let u₁ := p ++ b :: a :: q
            have hw_u₁ : (u₁.map genWeight).sum = ((p ++ a :: b :: q).map genWeight).sum := by
              simp only [u₁, List.map_append, List.map_cons, List.sum_append, List.sum_cons]; ring
            have hnum_u₁ : numY u₁ = m := by
              rw [← hnum]; simp only [numY, u₁, List.count_append, List.count_cons]; ring
            have hinv_u₁ : invCount u₁ < inv := by
              rw [← hinv]
              have hinv_swap : ∀ (p q : List (Fin 8)) (a b : Fin 8), b < a →
                  invCount (p ++ b :: a :: q) + 1 = invCount (p ++ a :: b :: q) := fun p q a b hba => by
                induction p with
                | nil =>
                  simp only [List.nil_append, invCount, List.filter_cons,
                    decide_eq_true hba, decide_eq_false (not_lt.mpr (le_of_lt hba)),
                    ↓reduceIte, Bool.false_eq_true, List.length_cons]
                  omega
                | cons c tl ihp =>
                  simp only [List.cons_append, invCount]
                  have hfilt : ((tl ++ b :: a :: q).filter fun x => decide (x < c)).length =
                      ((tl ++ a :: b :: q).filter fun x => decide (x < c)).length := by
                    simp only [List.filter_append, List.filter_cons, List.length_append]
                    cases hbc : decide (b < c) <;> cases hac : decide (a < c) <;> simp
                  omega
              have := hinv_swap p q a b hba; dsimp only [u₁]; omega
            have hmem_u₁ : (u₁.map (genElem k t ht)).prod ∈
                E k t ht ((p ++ a :: b :: q).map genWeight).sum ⊔
                F k t ht (((p ++ a :: b :: q).map genWeight).sum + 1) := by
              rw [← hw_u₁]; exact ihinv (invCount u₁) hinv_u₁ u₁ hnum_u₁ rfl
            by_cases hYX : b = 6 ∧ a = 7
            · obtain ⟨rfl, rfl⟩ := hYX
              let u₂ := p ++ 6 :: 6 :: q
              have hw_u₂ : (u₂.map genWeight).sum = ((p ++ 7 :: 6 :: q).map genWeight).sum := by
                simp only [u₂, List.map_append, List.map_cons, List.sum_append, List.sum_cons, genWeight]
              have hnum_u₂ : numY u₂ < m := by
                rw [← hnum]
                simp only [numY, u₂, List.count_append, List.count_cons, beq_self_eq_true,
                  beq_iff_eq, show (6 : Fin 8) ≠ 7 by decide, ↓reduceIte]
                omega
              have hmem_u₂ := hw_u₂ ▸ ihm (numY u₂) hnum_u₂ u₂ rfl
              have herr : (p.map (genElem k t ht)).prod *
                  (genElem k t ht 7 * genElem k t ht 6 - (genElem k t ht 6 * genElem k t ht 7 + genElem k t ht 6 ^ 2)) *
                  (q.map (genElem k t ht)).prod ∈ F k t ht (((p ++ 7 :: 6 :: q).map genWeight).sum + 1) :=
                F_antitone k t ht (by simp [genWeight]; omega) <|
                  F_mul_mem k t ht (F_mul_mem k t ht (word_mem_F k t ht p le_rfl) (Y_X_comm_mem_F k t ht))
                    (word_mem_F k t ht q le_rfl)
              rw [show ((p ++ 7 :: 6 :: q).map (genElem k t ht)).prod =
                (u₁.map (genElem k t ht)).prod + (u₂.map (genElem k t ht)).prod +
                (p.map (genElem k t ht)).prod *
                  (genElem k t ht 7 * genElem k t ht 6 - (genElem k t ht 6 * genElem k t ht 7 + genElem k t ht 6 ^ 2)) *
                  (q.map (genElem k t ht)).prod by simp only [u₁, u₂, List.map_append, List.map_cons,
                    List.prod_append, List.prod_cons, sq]; noncomm_ring]
              exact Submodule.add_mem _ (Submodule.add_mem _ hmem_u₁ hmem_u₂) (Submodule.mem_sup_right herr)
            · have herr : (p.map (genElem k t ht)).prod *
                  (genElem k t ht a * genElem k t ht b - genElem k t ht b * genElem k t ht a) *
                  (q.map (genElem k t ht)).prod ∈ F k t ht (((p ++ a :: b :: q).map genWeight).sum + 1) :=
                F_antitone k t ht (by simp; omega) <|
                  F_mul_mem k t ht (F_mul_mem k t ht (word_mem_F k t ht p le_rfl) (gen_comm_mem_F k t ht b a hba hYX))
                    (word_mem_F k t ht q le_rfl)
              rw [show ((p ++ a :: b :: q).map (genElem k t ht)).prod =
                (u₁.map (genElem k t ht)).prod + (p.map (genElem k t ht)).prod *
                  (genElem k t ht a * genElem k t ht b - genElem k t ht b * genElem k t ht a) *
                  (q.map (genElem k t ht)).prod by simp only [u₁, List.map_append, List.map_cons,
                    List.prod_append, List.prod_cons]; noncomm_ring]
              exact Submodule.add_mem _ hmem_u₁ (Submodule.mem_sup_right herr)
          · rw [sorted_list_prod_eq_ordProd k t ht u hsorted]
            have hw_eq : (u.map genWeight).sum = expWeight (fun j => u.count j) := by
              clear hnum hinv hsorted ihm ihinv
              induction u with
              | nil => simp [expWeight]
              | cons a tl ih =>
                simp only [List.map_cons, List.sum_cons, ih, expWeight, List.count_cons]
                rw [← Finset.add_sum_erase Finset.univ (fun j => genWeight j * tl.count j) (Finset.mem_univ a),
                  ← Finset.add_sum_erase Finset.univ
                    (fun j => genWeight j * (tl.count j + if a == j then 1 else 0)) (Finset.mem_univ a)]
                have hrest : ∑ j ∈ Finset.univ.erase a,
                    genWeight j * (tl.count j + if a == j then 1 else 0) =
                    ∑ j ∈ Finset.univ.erase a, genWeight j * tl.count j :=
                  Finset.sum_congr rfl fun j hj => by
                    simp [beq_false_of_ne (Finset.ne_of_mem_erase hj).symm]
                rw [hrest]; simp [mul_add]; omega
            rw [hw_eq]
            by_cases hbound : ∀ j : Fin 8, u.count j < qGenExp t j
            · exact Submodule.mem_sup_left
                (Submodule.subset_span ⟨fun j => ⟨u.count j, hbound j⟩, le_rfl, rfl⟩)
            · push Not at hbound
              obtain ⟨j₀, hj₀⟩ := hbound
              have hzero : ordProd k t ht (fun j => u.count j) = 0 :=
                List.prod_eq_zero <| List.mem_map.mpr ⟨j₀, List.mem_finRange j₀, by
                  dsimp only
                  rw [← Nat.add_sub_of_le hj₀, pow_add, genElem_pow_zero k t ht j₀, zero_mul]⟩
              rw [hzero]; exact Submodule.zero_mem _
      exact fun u hnum => inner (invCount u) u hnum rfl
  exact main (numY l) l rfl

/-- **Main filtration theorem**: `F k t ht s = E k t ht s` for all `s : ℕ`. -/
theorem F_eq_E (t : ℕ) (ht : 2 ≤ t) (s : ℕ) : F k t ht s = E k t ht s := by
  obtain ⟨S, hS⟩ := F_exists_eq_bot k t ht
  have hle : ∀ d : ℕ, F k t ht (S - d) ≤ E k t ht (S - d) := fun d => by
    induction d with
    | zero => rw [Nat.sub_zero, hS]; exact bot_le
    | succ d ih =>
      by_cases hSd : S ≤ d
      · rwa [show S - (d + 1) = S - d by omega]
      · rw [F, Submodule.span_le]
        rintro _ ⟨l, hl, rfl⟩
        exact (sup_le (E_antitone k t ht hl) <|
          (F_antitone k t ht (Nat.add_le_add_right hl 1)).trans <|
            (show F k t ht (S - (d + 1) + 1) = F k t ht (S - d) by congr 1; omega) ▸
            ih.trans (E_antitone k t ht (by omega))) (word_mem_E_sup_F k t ht l)
  refine le_antisymm ?_ (E_le_F k t ht s)
  by_cases hsS : s ≤ S
  · have := hle (S - s); rwa [Nat.sub_sub_self hsS] at this
  · exact (F_antitone k t ht (by omega)).trans (hS ▸ bot_le)

/-! ### 4. Graded comparison with `OrePoly k` below weight `2^(t-1)` -/

/-- Exponent vector in `Fin 7 →₀ ℕ` corresponding to `p : MonomIdx t`. -/
noncomputable def idxToExp {t : ℕ} (p : MonomIdx t) : Fin 7 →₀ ℕ :=
  ∑ j : Fin 7, Finsupp.single j (p j.castSucc).val

lemma idxToExp_apply {t : ℕ} (p : MonomIdx t) (j : Fin 7) :
    idxToExp p j = (p j.castSucc).val := by
  simp [idxToExp, Finsupp.finsetSum_apply, Finsupp.single_apply]

lemma idxToExp_weight {t : ℕ} (p : MonomIdx t) :
    polyWeight (idxToExp p) + (p 7).val = idxWeight p := by
  simp [polyWeight, idxWeight, expWeight, Fin.sum_univ_eight, genWeight, idxToExp_apply]
  ring

/-- The monomial in `OrePoly k` corresponding to `p : MonomIdx t`. -/
noncomputable def idxToOre {t : ℕ} (p : MonomIdx t) : OrePoly k :=
  Polynomial.monomial (p 7).val (MvPolynomial.monomial (idxToExp p) 1)

omit [CharP k 2] in
lemma isWeightedHomog_idxToOre {t : ℕ} (p : MonomIdx t) :
    IsWeightedHomog k (idxWeight p) (idxToOre k p) := fun j e he => by
  rw [MvPolynomial.mem_support_iff] at he
  by_cases hjb : j = (p 7).val
  · subst hjb
    simp only [idxToOre, Polynomial.coeff_monomial, ↓reduceIte, MvPolynomial.coeff_monomial] at he
    have heq : idxToExp p = e := by by_contra hne; exact he (ite_eq_right_iff.mpr fun h => absurd h hne)
    rw [← heq, idxToExp_weight]
  · simp [idxToOre, Polynomial.coeff_monomial, Ne.symm hjb] at he

/-- Linear evaluation map `BasePoly k →ₗ[k] k[Q_t]`. -/
noncomputable def evalBase (t : ℕ) (ht : 2 ≤ t) : BasePoly k →ₗ[k] MonoidAlgebra k (Q t ht) where
  toFun P := P.coeff.sum fun e c => c • ordProd k t ht (pairExp e 0)
  map_add' P Q := by
    change (P.coeff + Q.coeff).sum _ = P.coeff.sum _ + Q.coeff.sum _
    exact Finsupp.sum_add_index (fun _ _ => zero_smul _ _) (fun _ _ _ _ => add_smul _ _ _)
  map_smul' r P := by
    change (r • P.coeff).sum (fun e c => c • ordProd k t ht (pairExp e 0)) =
      r • P.coeff.sum (fun e c => c • ordProd k t ht (pairExp e 0))
    rw [Finsupp.sum, Finsupp.sum, Finset.smul_sum,
      Finset.sum_subset Finsupp.support_smul fun e _ he => by simp [Finsupp.notMem_support_iff.mp he]]
    exact Finset.sum_congr rfl fun e _ => by simp [smul_smul]

omit [CharP k 2] in
lemma evalBase_monomial (t : ℕ) (ht : 2 ≤ t) (e : Fin 7 →₀ ℕ) (c : k) :
    evalBase k t ht (MvPolynomial.monomial e c) = c • ordProd k t ht (pairExp e 0) := by
  change (Finsupp.single e c).sum (fun e' c' => c' • ordProd k t ht (pairExp e' 0)) = _
  exact Finsupp.sum_single_index (zero_smul _ _)

noncomputable def evalOre (t : ℕ) (ht : 2 ≤ t) : OrePoly k →ₗ[k] MonoidAlgebra k (Q t ht) where
  toFun P := P.sum fun b a => evalBase k t ht a * genElem k t ht 7 ^ b
  map_add' P Q := by
    rw [Polynomial.sum_add_index]
    · intro _; simp
    · intro _ _ _; rw [map_add, add_mul]
  map_smul' c P := by
    rw [Polynomial.sum_def, Polynomial.sum_def, RingHom.id_apply, Finset.smul_sum]
    have hsub : (c • P).support ⊆ P.support := fun b hb => by
      rw [Polynomial.mem_support_iff, Polynomial.coeff_smul] at hb
      exact Polynomial.mem_support_iff.mpr fun h => hb (by rw [h, smul_zero])
    rw [Finset.sum_subset hsub fun b _ hb => by rw [Polynomial.notMem_support_iff.mp hb, map_zero, zero_mul]]
    exact Finset.sum_congr rfl fun b _ => by rw [Polynomial.coeff_smul, map_smul, smul_mul_assoc]

omit [CharP k 2] in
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
        · simp [MvPolynomial.coeff_monomial]
        · intro e' _ hne; simp [MvPolynomial.coeff_monomial, hne]
        · intro h; exact absurd he h
      · rw [MvPolynomial.notMem_support_iff.mp he, Finset.sum_eq_zero]
        intro e' he'; simp [MvPolynomial.coeff_monomial, ne_of_mem_of_not_mem he' he]
    · intro b' _ hne; simp [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hne]
    · intro h; exact absurd hb h
  · rw [Polynomial.notMem_support_iff.mp hb, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      Finset.sum_eq_zero]
    intro b' hb'; simp [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, ne_of_mem_of_not_mem hb' hb]

omit [CharP k 2] in
private lemma ordProd_pairExp_split (t : ℕ) (ht : 2 ≤ t) (e : Fin 7 →₀ ℕ) (b : ℕ) :
    ordProd k t ht (pairExp e 0) * genElem k t ht 7 ^ b = ordProd k t ht (pairExp e b) := by
  simp [ordProd, pairExp, List.finRange_succ, mul_assoc]

omit [CharP k 2] in
lemma evalOre_monomial_term (t : ℕ) (ht : 2 ≤ t) (e : Fin 7 →₀ ℕ) (c : k) (b : ℕ) :
    evalOre k t ht (Polynomial.monomial b (MvPolynomial.monomial e c)) =
      c • ordProd k t ht (pairExp e b) := by
  change ∑ b' ∈ (Polynomial.monomial b (MvPolynomial.monomial e c)).support,
      evalBase k t ht ((Polynomial.monomial b (MvPolynomial.monomial e c)).coeff b') *
        genElem k t ht 7 ^ b' = _
  by_cases hc : c = 0
  · subst hc; simp
  · have hne : MvPolynomial.monomial e c ≠ (0 : BasePoly k) := fun h =>
      hc (by simpa [MvPolynomial.coeff_monomial] using congrArg (fun p : BasePoly k => p.coeff e) h)
    rw [Polynomial.support_monomial b hne, Finset.sum_singleton, Polynomial.coeff_monomial,
      ite_eq_left_iff.mpr (fun h => absurd rfl h), evalBase_monomial, smul_mul_assoc,
      ordProd_pairExp_split]

omit [CharP k 2] in
lemma evalOre_idxToOre (t : ℕ) (ht : 2 ≤ t) (p : MonomIdx t) :
    evalOre k t ht (idxToOre k p) = basisMonom k t ht p := by
  rw [idxToOre, evalOre_monomial_term, one_smul, basisMonom]
  congr 1; funext j; fin_cases j <;> simp [pairExp, idxToExp_apply]

/-- Below the truncation threshold `d < 2^(t-1)`, `evalOre` is injective modulo `E (d + 1)`. -/
theorem evalOre_eq_zero_of_mem_E_succ (t : ℕ) (ht : 2 ≤ t) {d : ℕ} (hd : d < 2 ^ (t - 1))
    {P : OrePoly k} (hP : IsWeightedHomog k d P) (hmem : evalOre k t ht P ∈ E k t ht (d + 1)) :
    P = 0 := by
  let f (p : MonomIdx t) : k := (P.coeff (p 7).val).coeff (idxToExp p)
  have hP_eq : P = ∑ p : MonomIdx t, f p • idxToOre k p := by
    ext b e
    rw [Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
    by_cases hbound : ∀ j : Fin 8, pairExp e b j < qGenExp t j
    · let p₀ : MonomIdx t := fun j => ⟨pairExp e b j, hbound j⟩
      have hp₀_exp : idxToExp p₀ = e := by ext j; fin_cases j <;> simp [idxToExp_apply, p₀, pairExp]
      have hp₀_7 : (p₀ 7).val = b := by simp [p₀, pairExp]
      rw [Finset.sum_eq_single p₀]
      · simp [idxToOre, hp₀_7, hp₀_exp, f, MvPolynomial.coeff_monomial]
      · intro p _ hne
        simp only [Polynomial.coeff_smul, idxToOre, Polynomial.coeff_monomial,
          AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]
        by_cases hjb : (p 7).val = b
        · rw [ite_eq_left_iff.mpr (fun h => absurd hjb h)]
          change f p • (MvPolynomial.monomial (idxToExp p) (1 : k)).coeff e = 0
          have hne_exp : idxToExp p ≠ e := fun hexp => hne <| funext fun j => Fin.ext <| by
            fin_cases j <;> simp [p₀, pairExp, ← hexp, idxToExp_apply, hjb]
          simp [MvPolynomial.coeff_monomial, hne_exp]
        · simp [hjb]
      · intro h; exact absurd (Finset.mem_univ p₀) h
    · have hzero_lhs : (P.coeff b).coeff e = 0 := by
        by_contra hne
        have hw := hP b e (MvPolynomial.mem_support_iff.mpr hne)
        have h2pow : 2 * 2 ^ (t - 2) = 2 ^ (t - 1) := by rw [← pow_succ']; congr 1; omega
        apply hbound; intro j
        dsimp only [polyWeight] at hw
        fin_cases j <;> simp [pairExp, qGenExp] <;> omega
      rw [hzero_lhs, Finset.sum_eq_zero]
      intro p _
      simp only [Polynomial.coeff_smul, idxToOre, Polynomial.coeff_monomial,
        AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]
      by_cases hjb : (p 7).val = b
      · rw [ite_eq_left_iff.mpr (fun h => absurd hjb h)]
        change f p • (MvPolynomial.monomial (idxToExp p) (1 : k)).coeff e = 0
        have hne_exp : idxToExp p ≠ e := fun hexp => hbound fun j => by
          by_cases hj7 : j.val < 7
          · have h1 : pairExp e b j = (p ⟨j.val, by omega⟩).val := by
              simp only [pairExp, hj7, ↓reduceDIte, ← hexp, idxToExp_apply]; rfl
            rw [h1]; exact (p _).isLt
          · have hj : j = 7 := Fin.ext (by omega)
            subst hj; simp only [pairExp, show ¬ (7 : Fin 8).val < 7 by decide, ↓reduceDIte, ← hjb]
            exact (p 7).isLt
        simp [MvPolynomial.coeff_monomial, hne_exp]
      · simp [hjb]
  have hevalP : evalOre k t ht P = ∑ p : MonomIdx t, f p • basisMonom k t ht p := by
    conv_lhs => rw [hP_eq]; simp [map_sum, map_smul, evalOre_idxToOre]
  obtain ⟨g, hg, hmem_eq⟩ := (mem_E_iff k t ht (d + 1) _).mp hmem
  have hdiff : ∑ p : MonomIdx t, (f p - g p) • basisMonom k t ht p = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← hevalP, ← hmem_eq, sub_self]
  have hfg : ∀ p : MonomIdx t, f p = g p := fun p =>
    sub_eq_zero.mp ((linearIndependent_iff'.mp (basisMonom_linearIndependent k t ht))
      Finset.univ (fun p => f p - g p) hdiff p (Finset.mem_univ p))
  have hf0 : ∀ p : MonomIdx t, f p = 0 := fun p => by
    by_contra hfp
    have hw1 : idxWeight p = d := by rw [← idxToExp_weight p]; exact hP _ _ (MvPolynomial.mem_support_iff.mpr hfp)
    have hw2 : d + 1 ≤ idxWeight p := hg p (hfg p ▸ hfp)
    omega
  rw [hP_eq]; simp [hf0]

omit [CharP k 2] in
/-- Every `u ∈ E d` has a weighted-homogeneous leading symbol `P` of weight `d` modulo `E (d + 1)`. -/
lemma exists_leading_ore (t : ℕ) (ht : 2 ≤ t) (d : ℕ) {u : MonoidAlgebra k (Q t ht)}
    (hu : u ∈ E k t ht d) :
    ∃ P : OrePoly k, IsWeightedHomog k d P ∧ u - evalOre k t ht P ∈ E k t ht (d + 1) := by
  classical
  obtain ⟨c, hc, rfl⟩ := (mem_E_iff k t ht d u).mp hu
  let P : OrePoly k :=
    ∑ p ∈ Finset.univ.filter (fun p : MonomIdx t => idxWeight p = d), c p • idxToOre k p
  refine ⟨P, ?_, ?_⟩
  · have hsum_hom : ∀ s : Finset (MonomIdx t), (∀ p ∈ s, idxWeight p = d) →
        IsWeightedHomog k d (∑ p ∈ s, c p • idxToOre k p) := fun s hs => by
      induction s using Finset.induction_on with
      | empty => simpa using isWeightedHomog_zero k d
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact isWeightedHomog_add k
          (isWeightedHomog_smul k (c a) (hs a (Finset.mem_insert_self a s) ▸ isWeightedHomog_idxToOre k a))
          (ih fun p hp => hs p (Finset.mem_insert_of_mem hp))
    exact hsum_hom _ fun p hp => (Finset.mem_filter.mp hp).2
  · have heval : evalOre k t ht P =
        ∑ p ∈ Finset.univ.filter (fun p : MonomIdx t => idxWeight p = d), c p • basisMonom k t ht p := by
      simp [P, map_sum, map_smul, evalOre_idxToOre]
    rw [heval, show (∑ p : MonomIdx t, c p • basisMonom k t ht p) -
        ∑ p ∈ Finset.univ.filter (fun p : MonomIdx t => idxWeight p = d), c p • basisMonom k t ht p =
        ∑ p ∈ Finset.univ.filter (fun p : MonomIdx t => idxWeight p ≠ d), c p • basisMonom k t ht p by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : MonomIdx t => idxWeight p = d)
        (fun p => c p • basisMonom k t ht p)]; abel]
    refine Submodule.sum_mem _ fun p hp => ?_
    by_cases hcp : c p = 0
    · simp [hcp]
    · have hge := hc p hcp; have hne := (Finset.mem_filter.mp hp).2
      exact Submodule.smul_mem _ (c p) (Submodule.subset_span ⟨p, by omega, rfl⟩)

/-- Power commutator helper: `g_j ^ m * g_i ^ n - g_i ^ n * g_j ^ m ∈ F (w_j*m + w_i*n + 1)`. -/
private lemma gen_pow_comm_mem_F (t : ℕ) (ht : 2 ≤ t) (i j : Fin 8) (hij : i < j)
    (hnotYX : ¬ (i = 6 ∧ j = 7)) (m n : ℕ) :
    genElem k t ht j ^ m * genElem k t ht i ^ n - genElem k t ht i ^ n * genElem k t ht j ^ m ∈
      F k t ht (genWeight j * m + genWeight i * n + 1) := by
  have h1 : ∀ n : ℕ, genElem k t ht j * genElem k t ht i ^ n -
      genElem k t ht i ^ n * genElem k t ht j ∈ F k t ht (genWeight j + genWeight i * n + 1) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show genElem k t ht j * genElem k t ht i ^ (n + 1) - genElem k t ht i ^ (n + 1) * genElem k t ht j =
        (genElem k t ht j * genElem k t ht i ^ n - genElem k t ht i ^ n * genElem k t ht j) * genElem k t ht i +
        genElem k t ht i ^ n * (genElem k t ht j * genElem k t ht i - genElem k t ht i * genElem k t ht j) by
        rw [pow_succ]; noncomm_ring]
      exact Submodule.add_mem _
        (F_antitone k t ht (by simp only [Nat.mul_succ]; omega)
          (F_mul_mem k t ht ih (show genElem k t ht i ∈ F k t ht (genWeight i) from
            by simpa using genElem_pow_mem_F k t ht i 1)))
        (F_antitone k t ht (by simp only [Nat.mul_succ]; omega)
          (F_mul_mem k t ht (genElem_pow_mem_F k t ht i n) (gen_comm_mem_F k t ht i j hij hnotYX)))
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show genElem k t ht j ^ (m + 1) * genElem k t ht i ^ n - genElem k t ht i ^ n * genElem k t ht j ^ (m + 1) =
      genElem k t ht j ^ m * (genElem k t ht j * genElem k t ht i ^ n - genElem k t ht i ^ n * genElem k t ht j) +
      (genElem k t ht j ^ m * genElem k t ht i ^ n - genElem k t ht i ^ n * genElem k t ht j ^ m) * genElem k t ht j by
      rw [pow_succ]; noncomm_ring]
    exact Submodule.add_mem _
      (F_antitone k t ht (by simp only [Nat.mul_succ]; omega)
        (F_mul_mem k t ht (genElem_pow_mem_F k t ht j m) (h1 n)))
      (F_antitone k t ht (by simp only [Nat.mul_succ]; omega)
        (F_mul_mem k t ht ih (show genElem k t ht j ∈ F k t ht (genWeight j) from
          by simpa using genElem_pow_mem_F k t ht j 1)))

/-- Commute `g_r^m` past any product of smaller generators `(L.map (fun i => g_i^{f i})).prod`
provided none is the `(X, Y)` pair. -/
private lemma gen_pow_comm_list_prod_mem_F (t : ℕ) (ht : 2 ≤ t) (r : Fin 8) (m : ℕ)
    (L : List (Fin 8)) (f : Fin 8 → ℕ)
    (hL : ∀ i ∈ L, i < r ∧ ¬ (i = 6 ∧ r = 7)) :
    genElem k t ht r ^ m * (L.map fun i => genElem k t ht i ^ f i).prod -
      (L.map fun i => genElem k t ht i ^ f i).prod * genElem k t ht r ^ m ∈
      F k t ht (genWeight r * m + (L.map fun i => genWeight i * f i).sum + 1) := by
  induction L with
  | nil => simp
  | cons i tl ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have hi := hL i List.mem_cons_self
    have htl := ih fun j hj => hL j (List.mem_cons_of_mem _ hj)
    rw [show genElem k t ht r ^ m * (genElem k t ht i ^ f i * (tl.map fun j => genElem k t ht j ^ f j).prod) -
        (genElem k t ht i ^ f i * (tl.map fun j => genElem k t ht j ^ f j).prod) * genElem k t ht r ^ m =
        (genElem k t ht r ^ m * genElem k t ht i ^ f i - genElem k t ht i ^ f i * genElem k t ht r ^ m) *
          (tl.map fun j => genElem k t ht j ^ f j).prod +
        genElem k t ht i ^ f i * (genElem k t ht r ^ m * (tl.map fun j => genElem k t ht j ^ f j).prod -
          (tl.map fun j => genElem k t ht j ^ f j).prod * genElem k t ht r ^ m) by noncomm_ring]
    exact Submodule.add_mem _
      (F_antitone k t ht (by omega) <|
        F_mul_mem k t ht (gen_pow_comm_mem_F k t ht i r hi.1 hi.2 m (f i)) (list_prod_pow_mem_F k t ht tl f))
      (F_antitone k t ht (by omega) <| F_mul_mem k t ht (genElem_pow_mem_F k t ht i (f i)) htl)

/-- Key `Y * X^a` commutator modulo `F (a + 2)`:
`Y * X^a - (X^a * Y + (if a % 2 = 1 then X^(a+1) else 0)) ∈ F (a + 2)`. -/
private lemma Y_mul_X_pow_mem_F (t : ℕ) (ht : 2 ≤ t) (a : ℕ) :
    genElem k t ht 7 * genElem k t ht 6 ^ a -
      (genElem k t ht 6 ^ a * genElem k t ht 7 +
        if a % 2 = 1 then genElem k t ht 6 ^ (a + 1) else 0) ∈ F k t ht (a + 2) := by
  set X := genElem k t ht 6
  set Y := genElem k t ht 7
  have hXpow : ∀ m : ℕ, X ^ m ∈ F k t ht m := fun m => by
    simpa [X, genWeight] using genElem_pow_mem_F k t ht 6 m
  induction a with
  | zero => simp
  | succ a ih =>
    have hsum :
        (Y * X ^ a - (X ^ a * Y + if a % 2 = 1 then X ^ (a + 1) else 0)) * X +
          X ^ a * (Y * X - (X * Y + X ^ 2)) ∈ F k t ht (a + 1 + 2) :=
      Submodule.add_mem _
        (F_antitone k t ht (by omega)
          (F_mul_mem k t ht ih (show X ∈ F k t ht 1 from by simpa using hXpow 1)))
        (F_antitone k t ht (by omega) (F_mul_mem k t ht (hXpow a) (Y_X_comm_mem_F k t ht)))
    have heq :
        (Y * X ^ a - (X ^ a * Y + if a % 2 = 1 then X ^ (a + 1) else 0)) * X +
          X ^ a * (Y * X - (X * Y + X ^ 2)) =
        Y * X ^ (a + 1) - (X ^ (a + 1) * Y + if (a + 1) % 2 = 1 then X ^ (a + 2) else 0) := by
      by_cases ha : a % 2 = 1
      · have ha1 : ¬ (a + 1) % 2 = 1 := by omega
        simp only [ha, ha1, ↓reduceIte, add_zero]
        calc (Y * X ^ a - (X ^ a * Y + X ^ (a + 1))) * X + X ^ a * (Y * X - (X * Y + X ^ 2))
            = Y * (X ^ a * X) - (X ^ a * X) * Y - (X ^ (a + 1) * X + X ^ a * X ^ 2) := by noncomm_ring
          _ = Y * X ^ (a + 1) - X ^ (a + 1) * Y - (X ^ (a + 2) + X ^ (a + 2)) := by
              rw [← pow_succ, ← pow_succ, ← pow_add]
          _ = Y * X ^ (a + 1) - X ^ (a + 1) * Y := by rw [char2_add_self, sub_zero]
      · have ha1 : (a + 1) % 2 = 1 := by omega
        simp only [ha, ha1, ↓reduceIte, add_zero]
        calc (Y * X ^ a - X ^ a * Y) * X + X ^ a * (Y * X - (X * Y + X ^ 2))
            = Y * (X ^ a * X) - ((X ^ a * X) * Y + X ^ a * X ^ 2) := by noncomm_ring
          _ = Y * X ^ (a + 1) - (X ^ (a + 1) * Y + X ^ (a + 2)) := by rw [← pow_succ, ← pow_add]
    rwa [← heq]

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
      refine Polynomial.ext fun j => ?_
      rw [leftMulY_coeff, Polynomial.coeff_add, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
      cases j with
      | zero => by_cases hb : b = 0 <;> simp [hb, eq_comm, Polynomial.coeff_monomial]
      | succ j' => by_cases hb1 : b = j' + 1 <;> by_cases hb0 : b = j' <;>
          simp [hb1, hb0, eq_comm, Polynomial.coeff_monomial]
    rw [hlm, map_add, evalOre_monomial_term, evalOre_monomial_term, deltaX_monomial]
    have hdelta_eval :
        evalOre k t ht (Polynomial.monomial b
          (if e 6 % 2 = 1 then MvPolynomial.monomial (e + Finsupp.single (6 : Fin 7) 1) c else 0)) =
        c • (if e 6 % 2 = 1 then ordProd k t ht (pairExp (e + Finsupp.single (6 : Fin 7) 1) b) else 0) := by
      split_ifs <;> simp [evalOre_monomial_term]
    rw [hdelta_eval, mul_smul_comm, ← smul_add, ← smul_sub]
    apply Submodule.smul_mem
    let zList : List (Fin 8) := (List.finRange 8).take 6
    let Zprod := (zList.map fun j => genElem k t ht j ^ pairExp e b j).prod
    have hord_split : ∀ (a' b' : ℕ),
        ordProd k t ht (pairExp (e + Finsupp.single (6 : Fin 7) a') b') =
          Zprod * genElem k t ht 6 ^ (e 6 + a') * genElem k t ht 7 ^ b' := fun a' b' => by
      simp [ordProd, Zprod, zList, pairExp, List.finRange_succ, mul_assoc]
    have hord0 : ordProd k t ht (pairExp e b) = Zprod * genElem k t ht 6 ^ e 6 * genElem k t ht 7 ^ b := by
      simpa using hord_split 0 b
    have hord1 : ordProd k t ht (pairExp e (b + 1)) = Zprod * genElem k t ht 6 ^ e 6 * genElem k t ht 7 ^ (b + 1) := by
      simpa using hord_split 0 (b + 1)
    have hZprodF : Zprod ∈ F k t ht (zList.map fun j => genWeight j * pairExp e b j).sum :=
      list_prod_pow_mem_F k t ht zList (pairExp e b)
    have hYZ : genElem k t ht 7 * Zprod - Zprod * genElem k t ht 7 ∈
        F k t ht (1 + (zList.map fun j => genWeight j * pairExp e b j).sum + 1) := by
      simpa [genWeight] using gen_pow_comm_list_prod_mem_F k t ht 7 1 zList (pairExp e b)
        (fun i hi => by
          have : i.val < 6 := by
            obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hi
            simp only [zList, List.length_take, List.length_finRange] at hidx
            rw [List.getElem_take, List.getElem_finRange] at hget
            rw [← hget]; dsimp; omega
          exact ⟨by show i.val < 7; omega, fun h => by rcases h with ⟨rfl, _⟩; simp at this⟩)
    have hzW : (zList.map fun j => genWeight j * pairExp e b j).sum =
        2 * (e 0 + e 1 + e 2 + e 3 + e 4 + e 5) := by
      simp only [zList, List.finRange_succ, List.take_succ_cons, List.take_zero, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, pairExp, genWeight]
      change 2 * e 0 + (2 * e 1 + (2 * e 2 + (2 * e 3 + (2 * e 4 + (2 * e 5 + 0))))) =
        2 * (e 0 + e 1 + e 2 + e 3 + e 4 + e 5)
      ring
    have hXaYbF : genElem k t ht 6 ^ e 6 * genElem k t ht 7 ^ b ∈ F k t ht (e 6 + b) :=
      F_mul_mem k t ht (by simpa [genWeight] using genElem_pow_mem_F k t ht 6 (e 6))
        (by simpa [genWeight] using genElem_pow_mem_F k t ht 7 b)
    have hpart1 : (genElem k t ht 7 * Zprod - Zprod * genElem k t ht 7) *
        (genElem k t ht 6 ^ e 6 * genElem k t ht 7 ^ b) ∈ F k t ht (d + 2) :=
      F_antitone k t ht (by rw [hzW]; dsimp [polyWeight] at hw; omega) (F_mul_mem k t ht hYZ hXaYbF)
    have hpart2 : Zprod * ((genElem k t ht 7 * genElem k t ht 6 ^ e 6 -
        (genElem k t ht 6 ^ e 6 * genElem k t ht 7 +
          if e 6 % 2 = 1 then genElem k t ht 6 ^ (e 6 + 1) else 0)) *
        genElem k t ht 7 ^ b) ∈ F k t ht (d + 2) :=
      F_antitone k t ht (by rw [hzW]; dsimp [polyWeight] at hw; omega) <|
        F_mul_mem k t ht hZprodF <| F_mul_mem k t ht (Y_mul_X_pow_mem_F k t ht (e 6))
          (show genElem k t ht 7 ^ b ∈ F k t ht b from
            by simpa [genWeight] using genElem_pow_mem_F k t ht 7 b)
    have htotal : ordProd k t ht (pairExp e b) = Zprod * genElem k t ht 6 ^ e 6 * genElem k t ht 7 ^ b := hord0
    have h_alg : ∀ (y z xa xa1 yb : MonoidAlgebra k (Q t ht)),
        y * (z * xa * yb) - (z * xa * (y * yb) + z * xa1 * yb) =
        (y * z - z * y) * (xa * yb) + z * ((y * xa - (xa * y + xa1)) * yb) := by intros; noncomm_ring
    rw [htotal, hord1, pow_succ']
    split_ifs with hodd
    · rw [hord_split 1 b, h_alg]; simpa [hodd] using Submodule.add_mem _ hpart1 hpart2
    · rw [show genElem k t ht 7 * (Zprod * genElem k t ht 6 ^ e 6 * genElem k t ht 7 ^ b) -
        (Zprod * genElem k t ht 6 ^ e 6 * (genElem k t ht 7 * genElem k t ht 7 ^ b) + 0) =
        (genElem k t ht 7 * Zprod - Zprod * genElem k t ht 7) * (genElem k t ht 6 ^ e 6 * genElem k t ht 7 ^ b) +
        Zprod * ((genElem k t ht 7 * genElem k t ht 6 ^ e 6 - (genElem k t ht 6 ^ e 6 * genElem k t ht 7 + 0)) *
          genElem k t ht 7 ^ b) by simpa using h_alg (genElem k t ht 7) Zprod (genElem k t ht 6 ^ e 6) 0 (genElem k t ht 7 ^ b)]
      simpa [hodd] using Submodule.add_mem _ hpart1 hpart2
  conv_rhs => rw [orePoly_eq_sum k R]
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun b _ => Submodule.sum_mem _ fun e he => hterm b e _ (hR b e he)

/-- Slide a single base generator power `g_j^m` (`j : Fin 7`) into an ordered monomial `ordProd`. -/
private lemma base_gen_slide_mem_F (t : ℕ) (ht : 2 ≤ t) (j : Fin 7) (m : ℕ)
    (e' : Fin 7 →₀ ℕ) (b' : ℕ) :
    genElem k t ht j.castSucc ^ m * ordProd k t ht (pairExp e' b') -
      ordProd k t ht (pairExp (e' + Finsupp.single j m) b') ∈
      F k t ht (genWeight j.castSucc * m + (polyWeight e' + b') + 1) := by
  let pre : List (Fin 8) := (List.finRange 8).take j.val
  let suf : List (Fin 8) := (List.finRange 8).drop (j.val + 1)
  have hfin_split : List.finRange 8 = pre ++ j.castSucc :: suf := by
    have h1 := (List.take_append_drop j.val (List.finRange 8)).symm
    have hj8 : j.val < (List.finRange 8).length := by simp; omega
    rw [List.drop_eq_getElem_cons hj8, List.getElem_finRange] at h1
    exact h1
  have hsame : ∀ (l : List (Fin 8)), j.castSucc ∉ l →
      (l.map fun i => genElem k t ht i ^ pairExp (e' + Finsupp.single j m) b' i) =
      (l.map fun i => genElem k t ht i ^ pairExp e' b' i) := fun l hl =>
    List.map_congr_left fun i hi => by
      have hne : i ≠ j.castSucc := fun h => hl (h ▸ hi)
      congr 1
      by_cases hi7 : i.val < 7
      · have hne7 : (⟨i.val, hi7⟩ : Fin 7) ≠ j := fun h =>
          hne (Fin.ext (show i.val = j.val from congrArg Fin.val h))
        simp [pairExp, hi7, hne7.symm]
      · simp [pairExp, hi7]
  have hnot_pre : j.castSucc ∉ pre := fun h => by
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem h
    simp only [pre, List.length_take, List.length_finRange] at hidx
    rw [List.getElem_take, List.getElem_finRange] at hget
    have := congrArg Fin.val hget; dsimp at this; omega
  have hnot_suf : j.castSucc ∉ suf := fun h => by
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem h
    rw [List.getElem_drop, List.getElem_finRange] at hget
    have := congrArg Fin.val hget; dsimp at this; omega
  set P := (pre.map fun i => genElem k t ht i ^ pairExp e' b' i).prod
  set S := (suf.map fun i => genElem k t ht i ^ pairExp e' b' i).prod
  have hord1 : ordProd k t ht (pairExp e' b') = P * (genElem k t ht j.castSucc ^ e' j * S) := by
    rw [ordProd, hfin_split, List.map_append, List.prod_append, List.map_cons, List.prod_cons]
    simp [P, S, pairExp, j.isLt]
  have hord2 : ordProd k t ht (pairExp (e' + Finsupp.single j m) b') =
      P * (genElem k t ht j.castSucc ^ m * (genElem k t ht j.castSucc ^ e' j * S)) := by
    rw [ordProd, hfin_split, List.map_append, List.prod_append, List.map_cons, List.prod_cons,
      hsame pre hnot_pre, hsame suf hnot_suf]
    have hpe : pairExp (e' + Finsupp.single j m) b' j.castSucc = m + e' j := by
      simp only [pairExp, Fin.val_castSucc, j.isLt, ↓reduceDIte, Fin.eta, Finsupp.add_apply,
        Finsupp.single_eq_same]
      omega
    rw [hpe, pow_add, mul_assoc]
  rw [hord1, hord2, show genElem k t ht j.castSucc ^ m * (P * (genElem k t ht j.castSucc ^ e' j * S)) -
      P * (genElem k t ht j.castSucc ^ m * (genElem k t ht j.castSucc ^ e' j * S)) =
      (genElem k t ht j.castSucc ^ m * P - P * genElem k t ht j.castSucc ^ m) *
        (genElem k t ht j.castSucc ^ e' j * S) by noncomm_ring]
  have hcommP := gen_pow_comm_list_prod_mem_F k t ht j.castSucc m pre (pairExp e' b') fun i hi => by
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hi
    simp only [pre, List.length_take, List.length_finRange] at hidx
    rw [List.getElem_take, List.getElem_finRange] at hget
    have hilt : i.val < j.val := by have := congrArg Fin.val hget; dsimp at this; omega
    exact ⟨hilt, fun h => by have := congrArg Fin.val h.2; dsimp at this; omega⟩
  have hS : genElem k t ht j.castSucc ^ e' j * S ∈
      F k t ht (genWeight j.castSucc * e' j + (suf.map fun i => genWeight i * pairExp e' b' i).sum) :=
    F_mul_mem k t ht (genElem_pow_mem_F k t ht j.castSucc (e' j)) (list_prod_pow_mem_F k t ht suf (pairExp e' b'))
  have hW : (pre.map fun i => genWeight i * pairExp e' b' i).sum +
      genWeight j.castSucc * e' j + (suf.map fun i => genWeight i * pairExp e' b' i).sum =
      polyWeight e' + b' := by
    rw [← expWeight_pairExp, expWeight, Fin.sum_univ_def, hfin_split]
    simp [pairExp, j.isLt, add_assoc]
  exact F_antitone k t ht (by omega) (F_mul_mem k t ht hcommP hS)

/-- Left multiplication by `Z^c X^a` matches `Polynomial.C (monomial e 1) * R` modulo `F (w + d + 1)`. -/
private lemma base_mul_evalOre_sub_mem_F (t : ℕ) (ht : 2 ≤ t) (e : Fin 7 →₀ ℕ) {d : ℕ}
    {R : OrePoly k} (hR : IsWeightedHomog k d R) :
    ordProd k t ht (pairExp e 0) * evalOre k t ht R -
      evalOre k t ht (Polynomial.C (MvPolynomial.monomial e 1) * R) ∈
    F k t ht (polyWeight e + d + 1) := by
  have hslide_list : ∀ (L : List (Fin 7)) (e' : Fin 7 →₀ ℕ) (b' : ℕ),
      (L.map fun j => genElem k t ht j.castSucc ^ e j).prod * ordProd k t ht (pairExp e' b') -
        ordProd k t ht (pairExp (e' + (L.map fun j => Finsupp.single j (e j)).sum) b') ∈
      F k t ht ((L.map fun j => genWeight j.castSucc * e j).sum + (polyWeight e' + b') + 1) := by
    intro L; induction L with
    | nil => intro e' b'; simp
    | cons j tl ih =>
      intro e' b'
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      set e1 := e' + (tl.map fun i => Finsupp.single i (e i)).sum
      have he_eq : e' + (Finsupp.single j (e j) + (tl.map fun i => Finsupp.single i (e i)).sum) =
          e1 + Finsupp.single j (e j) := by dsimp only [e1]; abel
      rw [he_eq, show genElem k t ht j.castSucc ^ e j *
          (tl.map fun i => genElem k t ht i.castSucc ^ e i).prod * ordProd k t ht (pairExp e' b') -
          ordProd k t ht (pairExp (e1 + Finsupp.single j (e j)) b') =
          genElem k t ht j.castSucc ^ e j *
            ((tl.map fun i => genElem k t ht i.castSucc ^ e i).prod * ordProd k t ht (pairExp e' b') -
              ordProd k t ht (pairExp e1 b')) +
          (genElem k t ht j.castSucc ^ e j * ordProd k t ht (pairExp e1 b') -
            ordProd k t ht (pairExp (e1 + Finsupp.single j (e j)) b')) by noncomm_ring]
      have hpw_tl : polyWeight (tl.map fun i => Finsupp.single i (e i)).sum =
          (tl.map fun i => genWeight i.castSucc * e i).sum := by
        clear ih e1 he_eq
        induction tl with
        | nil => simp [polyWeight]
        | cons i rest ihr =>
          simp only [List.map_cons, List.sum_cons, polyWeight_add, ihr]
          congr 1; fin_cases i <;> simp [polyWeight, genWeight]
      exact Submodule.add_mem _
        (F_antitone k t ht (by omega) <|
          F_mul_mem k t ht (genElem_pow_mem_F k t ht j.castSucc (e j)) (ih e' b'))
        (F_antitone k t ht (by dsimp only [e1]; rw [polyWeight_add, hpw_tl]; omega) <|
          base_gen_slide_mem_F k t ht j (e j) e1 b')
  have hterm : ∀ (b' : ℕ) (e' : Fin 7 →₀ ℕ) (c' : k), polyWeight e' + b' = d →
      ordProd k t ht (pairExp e 0) * evalOre k t ht (Polynomial.monomial b' (MvPolynomial.monomial e' c')) -
      evalOre k t ht (Polynomial.C (MvPolynomial.monomial e 1) *
        Polynomial.monomial b' (MvPolynomial.monomial e' c')) ∈
      F k t ht (polyWeight e + d + 1) := by
    intro b' e' c' hw'
    rw [Polynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, add_comm e e',
      evalOre_monomial_term, evalOre_monomial_term, mul_smul_comm, ← smul_sub]
    apply Submodule.smul_mem
    have hprod_eq : ((List.finRange 7).map fun j => genElem k t ht j.castSucc ^ e j).prod =
        ordProd k t ht (pairExp e 0) := by
      simp [ordProd, pairExp, List.finRange_succ]
    have hsum_eq : ((List.finRange 7).map fun j => Finsupp.single j (e j)).sum = e := by
      ext j; rw [← Fin.sum_univ_def]; simp
    have hw_eq : ((List.finRange 7).map fun j => genWeight j.castSucc * e j).sum = polyWeight e := by
      simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, genWeight, polyWeight]
      change 2 * e 0 + (2 * e 1 + (2 * e 2 + (2 * e 3 + (2 * e 4 + (2 * e 5 + (1 * e 6 + 0)))))) =
        2 * (e 0 + e 1 + e 2 + e 3 + e 4 + e 5) + e 6
      ring
    have h := hslide_list (List.finRange 7) e' b'
    rwa [hprod_eq, hsum_eq, hw_eq, hw'] at h
  conv_rhs => rw [orePoly_eq_sum k R]
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun b' _ => Submodule.sum_mem _ fun e' he' => hterm b' e' _ (hR b' e' he')

/-- **Multiplicativity of `evalOre` modulo `F (d₁ + d₂ + 1)`**. -/
theorem evalOre_mul_sub_mem_F (t : ℕ) (ht : 2 ≤ t) {d₁ d₂ : ℕ} {P Q : OrePoly k}
    (hP : IsWeightedHomog k d₁ P) (hQ : IsWeightedHomog k d₂ Q) :
    evalOre k t ht P * evalOre k t ht Q - evalOre k t ht (oreMul k P Q) ∈
      F k t ht (d₁ + d₂ + 1) := by
  have hYpow : ∀ b : ℕ, genElem k t ht 7 ^ b * evalOre k t ht Q -
      evalOre k t ht ((leftMulY k)^[b] Q) ∈ F k t ht (b + d₂ + 1) := fun b => by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [pow_succ', Function.iterate_succ_apply',
        show genElem k t ht 7 * genElem k t ht 7 ^ b * evalOre k t ht Q -
          evalOre k t ht (leftMulY k ((leftMulY k)^[b] Q)) =
          genElem k t ht 7 * (genElem k t ht 7 ^ b * evalOre k t ht Q -
            evalOre k t ht ((leftMulY k)^[b] Q)) +
          (genElem k t ht 7 * evalOre k t ht ((leftMulY k)^[b] Q) -
            evalOre k t ht (leftMulY k ((leftMulY k)^[b] Q))) by noncomm_ring]
      exact Submodule.add_mem _
        (F_antitone k t ht (by omega) <|
          F_mul_mem k t ht (show genElem k t ht 7 ∈ F k t ht 1 from
            by simpa [genWeight] using genElem_pow_mem_F k t ht 7 1) ih)
        (F_antitone k t ht (by omega) <|
          Y_mul_evalOre_sub_mem_F k t ht (isWeightedHomog_leftMulY_iter k b hQ))
  have hterm : ∀ (b : ℕ) (e : Fin 7 →₀ ℕ) (c : k), polyWeight e + b = d₁ →
      evalOre k t ht (Polynomial.monomial b (MvPolynomial.monomial e c)) * evalOre k t ht Q -
        evalOre k t ht (oreMul k (Polynomial.monomial b (MvPolynomial.monomial e c)) Q) ∈
      F k t ht (d₁ + d₂ + 1) := by
    intro b e c hw
    rw [evalOre_monomial_term, oreMul_monomial_left,
      show Polynomial.C (MvPolynomial.monomial e c) = c • Polynomial.C (MvPolynomial.monomial e (1 : k)) by
        ext j; by_cases hj : j = 0 <;> simp [hj, MvPolynomial.smul_monomial],
      smul_mul_assoc, smul_mul_assoc, map_smul, ← smul_sub]
    apply Submodule.smul_mem
    rw [← ordProd_pairExp_split, mul_assoc,
      show ordProd k t ht (pairExp e 0) * (genElem k t ht 7 ^ b * evalOre k t ht Q) -
        evalOre k t ht (Polynomial.C (MvPolynomial.monomial e (1 : k)) * (leftMulY k)^[b] Q) =
        ordProd k t ht (pairExp e 0) *
          (genElem k t ht 7 ^ b * evalOre k t ht Q - evalOre k t ht ((leftMulY k)^[b] Q)) +
        (ordProd k t ht (pairExp e 0) * evalOre k t ht ((leftMulY k)^[b] Q) -
          evalOre k t ht (Polynomial.C (MvPolynomial.monomial e (1 : k)) * (leftMulY k)^[b] Q)) by noncomm_ring]
    exact Submodule.add_mem _
      (F_antitone k t ht (by omega) <| F_mul_mem k t ht
        (ordProd_mem_F k t ht (pairExp e 0) (s := polyWeight e) (by rw [expWeight_pairExp]; omega)) (hYpow b))
      (F_antitone k t ht (by omega) <|
        base_mul_evalOre_sub_mem_F k t ht e (isWeightedHomog_leftMulY_iter k b hQ))
  conv_rhs => rw [orePoly_eq_sum k P]
  rw [oreMul_sum_left]
  simp_rw [oreMul_sum_left]
  simp only [map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun b _ => Submodule.sum_mem _ fun e he => hterm b e _ (hP b e he)

/-! ### 5. Level-`t` zero-divisor freedom for `k[H0Padic]` and `k[H₀]` -/

/-- For any finite subset `S ⊆ H0Padic`, there is `t ≥ 2` where `padicToQ t` is injective on `S`. -/
private lemma exists_level_injOn (S : Finset H0Padic) :
    ∃ t : ℕ, ∃ ht : 2 ≤ t, Set.InjOn (padicToQ t ht) (S : Set H0Padic) := by
  classical
  have hpair : ∀ g h : H0Padic, g ≠ h → ∃ t : ℕ, ∃ ht : 2 ≤ t,
      padicToQ t ht g ≠ padicToQ t ht h := by
    intro g h hne
    obtain ⟨i, j, hij⟩ : ∃ i j : Fin 3, g.1.1 i j ≠ h.1.1 i j := by
      by_contra hall; push Not at hall; exact hne (Subtype.ext (Subtype.ext (Matrix.ext hall)))
    set d := g.1.1 i j - h.1.1 i j
    have hd : d ≠ 0 := sub_ne_zero.mpr hij
    let t := max 2 (d.valuation + 1)
    refine ⟨t, le_max_left _ _, fun heq => ?_⟩
    have hmod : PadicInt.toZModPow t (g.1.1 i j) = PadicInt.toZModPow t (h.1.1 i j) := by
      simpa [padicToQ, modPow2PadicHom, Matrix.SpecialLinearGroup.map_apply_coe] using
        congrArg (fun X : Q t (le_max_left _ _) => X.1.1 i j) heq
    have hdvd : (2 : ℤ_[2]) ^ t ∣ d := (padic2_pow_dvd_iff t d).mpr (by rw [map_sub, hmod, sub_self])
    exact padic2_not_pow_valuation_succ_dvd hd (dvd_trans (pow_dvd_pow (2 : ℤ_[2]) (le_max_right _ _)) hdvd)
  let pairs := (S ×ˢ S).filter fun p => p.1 ≠ p.2
  let tMax := pairs.sup fun p => if h : p.1 ≠ p.2 then Classical.choose (hpair p.1 p.2 h) else 2
  let t := max 2 tMax
  refine ⟨t, le_max_left _ _, fun g hg h hh hq => ?_⟩
  by_contra hne
  have hmem : (g, h) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hg, hh⟩, hne⟩
  let t₀ := Classical.choose (hpair g h hne)
  obtain ⟨ht₀_ge, ht₀_ne⟩ := Classical.choose_spec (hpair g h hne)
  have ht₀_le : t₀ ≤ t := le_trans (le_trans (by simp [hne, t₀]) (Finset.le_sup hmem)) (le_max_right _ _)
  have hred := congrArg (redQ ht₀_ge ht₀_le) hq
  rw [redQ_padicToQ ht₀_ge ht₀_le g, redQ_padicToQ ht₀_ge ht₀_le h] at hred
  exact ht₀_ne hred

omit [CharP k 2] in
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
    simpa [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain] using
      congrArg (fun u : MonoidAlgebra k H => u.coeff (f g)) h0
  have hsum0 : ∑ a' ∈ x.coeff.support with f a' = f g, x.coeff a' = 0 := by
    rw [← hcoeff, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun a' _ => by simp [Finsupp.single_apply, eq_comm]
  rw [Finset.sum_eq_single g
    (fun a' ha' hne' => absurd (hx_inj (Finset.mem_filter.mp ha').1 hg (Finset.mem_filter.mp ha').2) hne')
    (fun hnot => absurd (Finset.mem_filter.mpr ⟨hg, (rfl : f g = f g)⟩) hnot)] at hsum0
  exact Finsupp.mem_support_iff.mp hg hsum0

/-- **Characteristic-`2` zero-divisor freedom for `H0Padic`**. -/
theorem h0Padic_noZeroDivisors_char2_proved (k : Type*) [Field k] [CharP k 2] :
    NoZeroDivisors (MonoidAlgebra k H0Padic) := by
  classical
  refine ⟨fun {a b} hab => ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨ha, hb⟩ := hne
  have ha_supp : a.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h => ha (MonoidAlgebra.ext h)
  have hb_supp : b.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h => hb (MonoidAlgebra.ext h)
  obtain ⟨t₀, ht₀, hinj⟩ := exists_level_injOn (a.coeff.support ∪ b.coeff.support)
  let π (t : ℕ) (ht : 2 ≤ t) : MonoidAlgebra k H0Padic →ₐ[k] MonoidAlgebra k (Q t ht) :=
    MonoidAlgebra.mapDomainAlgHom k k (padicToQ t ht)
  have ha₀ : π t₀ ht₀ a ≠ 0 :=
    mapDomainAlgHom_ne_zero_of_injOn k (padicToQ t₀ ht₀) a ha_supp (hinj.mono fun _ => Finset.mem_union_left _)
  have hb₀ : π t₀ ht₀ b ≠ 0 :=
    mapDomainAlgHom_ne_zero_of_injOn k (padicToQ t₀ ht₀) b hb_supp (hinj.mono fun _ => Finset.mem_union_right _)
  have exists_deg : ∀ (t : ℕ) (ht : 2 ≤ t) (u : MonoidAlgebra k (Q t ht)), u ≠ 0 →
      ∃ d : ℕ, u ∈ F k t ht d ∧ u ∉ F k t ht (d + 1) := by
    intro t ht u hu
    obtain ⟨S, hS⟩ := F_exists_eq_bot k t ht
    have hex : ∃ s : ℕ, u ∉ F k t ht s := ⟨S, by rw [hS, Submodule.mem_bot]; exact hu⟩
    let s₁ := Nat.find hex
    have hs₁_not : u ∉ F k t ht s₁ := Nat.find_spec hex
    have hs₁_pos : 1 ≤ s₁ := by
      by_contra h0; rw [show s₁ = 0 by omega, F_zero_eq_top] at hs₁_not; exact hs₁_not trivial
    refine ⟨s₁ - 1, ?_, ?_⟩
    · by_contra hnot; exact Nat.find_min hex (show s₁ - 1 < s₁ by omega) hnot
    · rwa [show s₁ - 1 + 1 = s₁ by omega]
  obtain ⟨Da, _, hDa_not⟩ := exists_deg t₀ ht₀ (π t₀ ht₀ a) ha₀
  obtain ⟨Db, _, hDb_not⟩ := exists_deg t₀ ht₀ (π t₀ ht₀ b) hb₀
  let t := max t₀ (Da + Db + 2)
  have ht_ge_t₀ : t₀ ≤ t := le_max_left _ _
  have ht : 2 ≤ t := ht₀.trans ht_ge_t₀
  have hbound : Da + Db < 2 ^ (t - 1) :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (by omega : Da + Db + 1 ≤ t - 1) Nat.lt_two_pow_self.le)
  have hcomp_red : ∀ x : MonoidAlgebra k H0Padic,
      MonoidAlgebra.mapDomainAlgHom k k (redQ ht₀ ht_ge_t₀) (π t ht x) = π t₀ ht₀ x := fun x => by
    refine monoidAlgebra_induction k
      (p := fun x => MonoidAlgebra.mapDomainAlgHom k k (redQ ht₀ ht_ge_t₀) (π t ht x) = π t₀ ht₀ x)
      x ?_ ?_ ?_
    · simp
    · intro _ _ hu hv; rw [map_add, map_add, map_add, hu, hv]
    · intro g c
      simp [π, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single, redQ_padicToQ]
  obtain ⟨da, hda_mem, hda_not⟩ := exists_deg t ht (π t ht a) (fun h => ha₀ (by rw [← hcomp_red a, h, map_zero]))
  obtain ⟨db, hdb_mem, hdb_not⟩ := exists_deg t ht (π t ht b) (fun h => hb₀ (by rw [← hcomp_red b, h, map_zero]))
  have hle_deg : ∀ {x d D}, π t ht x ∈ F k t ht d → π t₀ ht₀ x ∉ F k t₀ ht₀ (D + 1) → d ≤ D := by
    intro x d D hx hnot
    by_contra hgt
    exact hnot (hcomp_red x ▸ mapDomain_F_le k ht₀ ht_ge_t₀ (D + 1) ⟨π t ht x, F_antitone k t ht (by omega) hx, rfl⟩)
  have hsum_lt : da + db < 2 ^ (t - 1) := by
    have := hle_deg hda_mem hDa_not; have := hle_deg hdb_mem hDb_not; omega
  rw [F_eq_E] at hda_mem hdb_mem hda_not hdb_not
  obtain ⟨P, hP_hom, hPa_rem⟩ := exists_leading_ore k t ht da hda_mem
  obtain ⟨Q, hQ_hom, hQb_rem⟩ := exists_leading_ore k t ht db hdb_mem
  have hP_ne : P ≠ 0 := fun h0 => hda_not (by simpa [h0] using hPa_rem)
  have hQ_ne : Q ≠ 0 := fun h0 => hdb_not (by simpa [h0] using hQb_rem)
  have hPQ_not_E : evalOre k t ht (oreMul k P Q) ∉ E k t ht (da + db + 1) := fun hmem =>
    oreMul_ne_zero k hP_ne hQ_ne (evalOre_eq_zero_of_mem_E_succ k t ht hsum_lt (isWeightedHomog_oreMul k hP_hom hQ_hom) hmem)
  have hdiff_F : π t ht (a * b) - evalOre k t ht (oreMul k P Q) ∈ F k t ht (da + db + 1) := by
    rw [map_mul]
    set ra := π t ht a - evalOre k t ht P
    set rb := π t ht b - evalOre k t ht Q
    have hra : ra ∈ F k t ht (da + 1) := (F_eq_E k t ht (da + 1)).symm ▸ hPa_rem
    have hrb : rb ∈ F k t ht (db + 1) := (F_eq_E k t ht (db + 1)).symm ▸ hQb_rem
    have hPaF : evalOre k t ht P ∈ F k t ht da := by
      rw [show evalOre k t ht P = π t ht a - ra by dsimp only [ra]; abel]
      exact Submodule.sub_mem _ ((F_eq_E k t ht da).symm ▸ hda_mem) (F_antitone k t ht (by omega) hra)
    have hQbF : evalOre k t ht Q ∈ F k t ht db := by
      rw [show evalOre k t ht Q = π t ht b - rb by dsimp only [rb]; abel]
      exact Submodule.sub_mem _ ((F_eq_E k t ht db).symm ▸ hdb_mem) (F_antitone k t ht (by omega) hrb)
    rw [show π t ht a * π t ht b - evalOre k t ht (oreMul k P Q) =
        (evalOre k t ht P * evalOre k t ht Q - evalOre k t ht (oreMul k P Q)) +
        evalOre k t ht P * rb + ra * evalOre k t ht Q + ra * rb by
      rw [show π t ht a = evalOre k t ht P + ra by dsimp only [ra]; abel,
          show π t ht b = evalOre k t ht Q + rb by dsimp only [rb]; abel]; noncomm_ring]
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
  have hinj_zero : ∀ x : MonoidAlgebra k H0, ι x = 0 → x = 0 := fun x hx => by
    by_contra hne
    exact mapDomainAlgHom_ne_zero_of_injOn k h0ToPadic x
      (Finsupp.support_nonempty_iff.mpr fun h => hne (MonoidAlgebra.ext h))
      h0ToPadic_injective.injOn hx
  refine ⟨fun {a b} hab => ?_⟩
  rcases hpad.eq_zero_or_eq_zero_of_mul_eq_zero (by rw [← map_mul, hab, map_zero] : ι a * ι b = 0) with ha | hb
  · exact Or.inl (hinj_zero a ha)
  · exact Or.inr (hinj_zero b hb)

end LevelAlgebra

end H0Units.WeightedFiltration
