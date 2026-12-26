module

public import Order.HigherRank.H0Units.PadicClosure
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Solvable

/-!
# Structural obstructions for `H₀ ≤ SL₃(ℤ)`

Proves three structural obstructions for `H₀`:
`h0_congruence_hom_to_oddPGroup_trivial_proved`,
`h0_no_nontrivial_abelian_normal_subgroup_proved`, and
`h0_no_universalCoxeter_extension_proved`.

For odd primes `ℓ`, elementary commutator lifts in `H₀` show that the image of any congruence
homomorphism into a finite `ℓ`-group is perfect and solvable, hence trivial. Transvection
conjugation kills every nontrivial abelian normal subgroup of `H₀`, so any homomorphism into a
universal Coxeter group `*_{i : ι} C₂` with free abelian kernel must be injective; translation
length on reduced words then rules out the commuting `ℤ²` subgroup `⟨e₂₀(4), e₂₁(4)⟩ ≤ H₀`.
-/

@[expose] public section

namespace H0Units

open Matrix
open scoped commutatorElement

/-! ### 1. Odd-prime congruence-homomorphism obstruction -/

private lemma slTransvection_four_mem_h0 (i j : Fin 3) (hij : i ≠ j) (r : ℤ) :
    slTransvection i j hij (4 * r) ∈ H0 := by
  change modNHom 4 (slTransvection i j hij (4 * r)) ∈ V4Mod4
  have h1 : modNHom 4 (slTransvection i j hij (4 * r)) = 1 := by
    change Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 4)) _ = 1
    rw [map_slTransvection,
      show (Int.castRingHom (ZMod 4)) (4 * r) = 0 by
        simp [show (4 : ZMod 4) = 0 by decide],
      slTransvection_zero]
  rw [h1]; exact V4Mod4.one_mem

private lemma slTransvection_commutator {R : Type*} [CommRing R]
    (i k j : Fin 3) (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j) (a b : R) :
    slTransvection i k hik a * slTransvection k j hkj b *
      (slTransvection i k hik a)⁻¹ * (slTransvection k j hkj b)⁻¹ =
      slTransvection i j hij (a * b) := by
  rw [slTransvection_inv, slTransvection_inv]
  apply Subtype.ext
  change (slTransvection i k hik a).1 * (slTransvection k j hkj b).1 *
    (slTransvection i k hik (-a)).1 * (slTransvection k j hkj (-b)).1 =
    (slTransvection i j hij (a * b)).1
  ext r s
  fin_cases i <;> fin_cases k <;> fin_cases j <;>
    try exact absurd rfl hik
  all_goals try exact absurd rfl hkj
  all_goals try exact absurd rfl hij
  all_goals fin_cases r <;> fin_cases s <;>
    simp [slTransvection, Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.single_apply, Matrix.one_apply]

private lemma mem_gamma_iff_dvd (N : ℕ) (g : SL3Z) :
    g ∈ Gamma N ↔ ∀ i j : Fin 3, (N : ℤ) ∣ (g.1 - 1) i j := by
  have h1cast : ∀ i j : Fin 3, (((1 : Matrix (Fin 3) (Fin 3) ℤ) i j : ℤ) : ZMod N) =
      (1 : Matrix (Fin 3) (Fin 3) (ZMod N)) i j := fun i j => by fin_cases i <;> fin_cases j <;> simp
  constructor
  · intro hg i j
    have hentry : ((g.1 i j : ℤ) : ZMod N) = (1 : Matrix (Fin 3) (Fin 3) (ZMod N)) i j := by
      simpa [modNHom, Matrix.SpecialLinearGroup.map_apply_coe] using
        congrArg (fun X : Matrix.SpecialLinearGroup (Fin 3) (ZMod N) => X.1 i j) hg
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp (by simp [Matrix.sub_apply, hentry, h1cast i j])
  · intro hdvd
    change modNHom N g = 1
    apply Subtype.ext; ext i j
    change ((g.1 i j : ℤ) : ZMod N) = (1 : Matrix (Fin 3) (Fin 3) (ZMod N)) i j
    rw [← h1cast i j, ← sub_eq_zero, ← Int.cast_sub]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr (hdvd i j)

private lemma gamma_pow2_sq {r : ℕ} (hr : 1 ≤ r) {g : SL3Z} (hg : g ∈ Gamma (2 ^ r)) :
    g ^ 2 ∈ Gamma (2 ^ (r + 1)) := by
  have hdvd : ∀ i j : Fin 3, (2 : ℤ) ^ r ∣ (g.1 - 1) i j := fun i j => by
    simpa using (mem_gamma_iff_dvd (2 ^ r) g).mp hg i j
  let D : Matrix (Fin 3) (Fin 3) ℤ := g.1 - 1
  have hsq : g.1 ^ 2 - 1 = (2 : ℤ) • D + D ^ 2 := by
    rw [show g.1 = 1 + D by simp [D], sq, add_mul, mul_add, mul_add]
    simp only [one_mul, mul_one, two_zsmul, ← sq, one_pow]; abel
  rw [mem_gamma_iff_dvd]
  intro i j
  change ((2 ^ (r + 1) : ℕ) : ℤ) ∣ (g.1 ^ 2 - (1 : Matrix (Fin 3) (Fin 3) ℤ)) i j
  push_cast
  rw [hsq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine dvd_add (by rw [pow_succ']; exact mul_dvd_mul_left 2 (hdvd i j)) ?_
  rw [sq, Matrix.mul_apply]
  refine Finset.dvd_sum fun k _ => dvd_trans ?_ (mul_dvd_mul (hdvd i k) (hdvd k j))
  rw [← pow_add]; exact pow_dvd_pow (2 : ℤ) (by omega)

private lemma h0_pow_two_pow_mem_gamma (a : ℕ) (g : H0) :
    g.1 ^ (2 ^ a) ∈ Gamma (2 ^ a) := by
  induction a with
  | zero =>
    change modNHom 1 (g.1 ^ 1) = 1
    exact Subtype.ext (Matrix.ext fun _ _ => Subsingleton.elim _ _)
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      have hsq4 : modNHom 4 (g.1 ^ 2) = 1 := by rw [map_pow, sq]; exact carrier_sq_eq_one g.2
      change modNHom 2 (g.1 ^ 2) = 1
      have hred : Matrix.SpecialLinearGroup.map (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))
          (modNHom 4 g.1) = modNHom 2 g.1 :=
        Subtype.ext <| Matrix.ext fun i j => by simp [modNHom, Matrix.SpecialLinearGroup.map_apply_coe]
      rw [map_pow, ← hred, ← map_pow, ← map_pow, hsq4, map_one]
    · rw [show g.1 ^ (2 ^ (n + 1)) = (g.1 ^ (2 ^ n)) ^ 2 by rw [← pow_mul, ← pow_succ]]
      exact gamma_pow2_sq (by omega) ih

private lemma gamma_inter_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) {g : SL3Z}
    (ha : g ∈ Gamma a) (hb : g ∈ Gamma b) : g ∈ Gamma (a * b) := by
  rw [mem_gamma_iff_dvd] at ha hb ⊢
  have hcopZ : IsCoprime (a : ℤ) (b : ℤ) := by exact_mod_cast hcop.isCoprime
  intro i j
  simpa [Nat.cast_mul] using hcopZ.mul_dvd (ha i j) (hb i j)

/-- Every congruence homomorphism from `H₀` into a finite `ℓ`-group (`ℓ ≠ 2`) is trivial. -/
theorem h0_congruence_hom_to_oddPGroup_trivial_proved
    {P : Type*} [Group P] [Finite P] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hP : IsPGroup ℓ P)
    (φ : H0 →* P)
    (hcong : ∃ M : ℕ, 1 ≤ M ∧ ∀ g : H0, (g : SL3Z) ∈ Gamma M → φ g = 1) :
    φ = 1 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨M, hMpos, hMker⟩ := hcong
  let a := M.factorization 2
  have h2a_dvd : 2 ^ a ∣ M := Nat.ordProj_dvd M 2
  let m := M / 2 ^ a
  have hM_eq : M = 2 ^ a * m := (Nat.mul_div_cancel' h2a_dvd).symm
  have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) h2a_dvd) (pow_pos (by decide) a)
  have hm_odd : ¬ 2 ∣ m := fun h2m => by
    have hpow : 2 ^ (a + 1) ∣ M := by rw [hM_eq, pow_succ]; exact mul_dvd_mul_left (2 ^ a) h2m
    have hle : a + 1 ≤ a := ((by decide : Nat.Prime 2).pow_dvd_iff_le_factorization (by omega)).mp hpow
    omega
  have hcop2m : Nat.Coprime (2 ^ a) m :=
    ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr hm_odd).pow_left a
  have hcop16m : Nat.Coprime 16 m := by
    simpa using ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr hm_odd).pow_left 4
  let K : Subgroup P := φ.range
  have : Group.IsNilpotent K := (hP.to_subgroup K).isNilpotent
  have : Group.IsSolvable K := inferInstance
  -- Lift every element of `SL₃(ℤ/mℤ)` to a product of commutators in `H₀`.
  have hlift_comm : ∀ A : Matrix.SpecialLinearGroup (Fin 3) (ZMod m),
      ∃ w : H0, modNHom m w.1 = A ∧ (⟨φ w, ⟨w, rfl⟩⟩ : K) ∈ commutator K := by
    intro A
    have hAmem : A ∈ elemSubgroup (ZMod m) := by rw [elemSubgroup_zmod_eq_top m hm_pos]; trivial
    refine Subgroup.closure_induction (p := fun A _ =>
      ∃ w : H0, modNHom m w.1 = A ∧ (⟨φ w, ⟨w, rfl⟩⟩ : K) ∈ commutator K) ?_
      ⟨1, map_one _, by rw [show (⟨φ 1, ⟨1, rfl⟩⟩ : K) = 1 from Subtype.ext (map_one φ)]; exact Subgroup.one_mem _⟩
      (by rintro _ _ _ _ ⟨w₁, hw1, hc1⟩ ⟨w₂, hw2, hc2⟩
          exact ⟨w₁ * w₂, by rw [Subgroup.coe_mul, map_mul, hw1, hw2], by
            rw [show (⟨φ (w₁ * w₂), ⟨w₁ * w₂, rfl⟩⟩ : K) =
              (⟨φ w₁, ⟨w₁, rfl⟩⟩ : K) * ⟨φ w₂, ⟨w₂, rfl⟩⟩ from Subtype.ext (map_mul φ w₁ w₂)]
            exact Subgroup.mul_mem _ hc1 hc2⟩)
      (by rintro _ _ ⟨w, hw, hc⟩
          exact ⟨w⁻¹, by rw [Subgroup.coe_inv, map_inv, hw], by
            rw [show (⟨φ w⁻¹, ⟨w⁻¹, rfl⟩⟩ : K) = (⟨φ w, ⟨w, rfl⟩⟩ : K)⁻¹ from Subtype.ext (map_inv φ w)]
            exact Subgroup.inv_mem _ hc⟩) hAmem
    rintro _ ⟨i, j, hij, c, rfl⟩
    obtain ⟨k, hik, hkj⟩ : ∃ k : Fin 3, i ≠ k ∧ k ≠ j := by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
    have : NeZero m := ⟨by omega⟩
    obtain ⟨u16, hu16⟩ := (ZMod.isUnit_iff_coprime 16 m).mpr hcop16m
    let r : ℤ := ((c * ((u16⁻¹ : (ZMod m)ˣ) : ZMod m)).val : ℤ)
    have h16r : ((16 * r : ℤ) : ZMod m) = c := by
      push_cast
      have hu16' : (16 : ZMod m) = u16 := by simpa using hu16.symm
      rw [show (r : ZMod m) = c * ((u16⁻¹ : (ZMod m)ˣ) : ZMod m) by simp [r], hu16']
      calc (u16 : ZMod m) * (c * ((u16⁻¹ : (ZMod m)ˣ) : ZMod m))
          = c * ((u16 : ZMod m) * ((u16⁻¹ : (ZMod m)ˣ) : ZMod m)) := by ring
        _ = c := by simp
    let u : H0 := ⟨slTransvection i k hik (4 * 1), slTransvection_four_mem_h0 i k hik 1⟩
    let v : H0 := ⟨slTransvection k j hkj (4 * r), slTransvection_four_mem_h0 k j hkj r⟩
    refine ⟨u * v * u⁻¹ * v⁻¹, ?_, ?_⟩
    · have hw1 : (u * v * u⁻¹ * v⁻¹).1 = slTransvection i j hij (16 * r) := by
        have hc := slTransvection_commutator i k j hik hkj hij (4 * 1 : ℤ) (4 * r)
        rw [show (4 * 1 : ℤ) * (4 * r) = 16 * r by ring] at hc
        exact hc
      rw [hw1]
      change Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod m)) _ = _
      rw [map_slTransvection]; simp [h16r]
    · rw [show (⟨φ (u * v * u⁻¹ * v⁻¹), ⟨_, rfl⟩⟩ : K) =
        ⁅(⟨φ u, ⟨u, rfl⟩⟩ : K), (⟨φ v, ⟨v, rfl⟩⟩ : K)⁆ from Subtype.ext (by simp [commutatorElement_def])]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  -- Show `K` is perfect, hence trivial by solvability.
  have hperfect : commutator K = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, ⟨g, rfl⟩⟩ _
    obtain ⟨w, hw_mod, hw_comm⟩ := hlift_comm (modNHom m g.1)
    let h : H0 := g * w⁻¹
    have hh_pow_M : h.1 ^ (2 ^ a) ∈ Gamma M := hM_eq ▸ gamma_inter_of_coprime hcop2m
      (h0_pow_two_pow_mem_gamma a h)
      ((Gamma m).pow_mem (by change modNHom m (g.1 * w.1⁻¹) = 1; rw [map_mul, map_inv, hw_mod, mul_inv_cancel]) _)
    have hφh_pow2 : (φ h) ^ (2 ^ a) = 1 := by rw [← map_pow]; exact hMker (h ^ (2 ^ a)) hh_pow_M
    obtain ⟨b, hφh_powl⟩ := hP (φ h)
    have hcop_ord : Nat.Coprime (2 ^ a) (ℓ ^ b) :=
      ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr fun hdvd =>
        hℓ2 ((hℓ.eq_one_or_self_of_dvd 2 hdvd).resolve_left (by decide)).symm).pow a b
    have hφh1 : φ h = 1 := orderOf_eq_one_iff.mp <| Nat.eq_one_of_dvd_coprimes hcop_ord
      (orderOf_dvd_of_pow_eq_one hφh_pow2) (orderOf_dvd_of_pow_eq_one hφh_powl)
    have hφg_eq : φ g = φ w := mul_inv_eq_one.mp (by simpa [h] using hφh1)
    exact (Subtype.ext hφg_eq : (⟨φ g, ⟨g, rfl⟩⟩ : K) = ⟨φ w, ⟨w, rfl⟩⟩) ▸ hw_comm
  have hK_bot : (⊤ : Subgroup K) = ⊥ := by
    by_contra hne
    have hlt := (Group.isSolvable_iff_commutator_lt.mp ‹Group.IsSolvable K›) (⊤ : Subgroup K) hne
    change commutator K < ⊤ at hlt
    rw [hperfect] at hlt
    exact lt_irrefl _ hlt
  ext g
  have h1 : (⟨φ g, ⟨g, rfl⟩⟩ : K) = 1 := Subgroup.mem_bot.mp (hK_bot ▸ Subgroup.mem_top _)
  exact congrArg Subtype.val h1

/-! ### 2. Every abelian normal subgroup of `H₀` is trivial -/

/-- Every abelian normal subgroup of `H₀` is trivial. -/
theorem h0_no_nontrivial_abelian_normal_subgroup_proved
    (N : Subgroup H0) (hN : N.Normal) (hcomm : ∀ a b : N, a * b = b * a) :
    N = ⊥ := by
  rw [eq_bot_iff]
  intro g hgN
  let A : Matrix (Fin 3) (Fin 3) ℤ := g.1.1
  have hconj_comm : ∀ (i j : Fin 3) (hij : i ≠ j) (t : ℤ),
      A * (Matrix.transvection i j (4 * t) * A * Matrix.transvection i j (-(4 * t))) =
      (Matrix.transvection i j (4 * t) * A * Matrix.transvection i j (-(4 * t))) * A := by
    intro i j hij t
    let u : H0 := ⟨slTransvection i j hij (4 * t), slTransvection_four_mem_h0 i j hij t⟩
    have hu_inv : (u⁻¹).1.1 = Matrix.transvection i j (-(4 * t)) :=
      congrArg Subtype.val (slTransvection_inv i j hij (4 * t))
    have hc := congrArg (fun x : N => x.1.1.1) (hcomm ⟨g, hgN⟩ ⟨u * g * u⁻¹, hN.conj_mem g hgN u⟩)
    change A * (u.1.1 * A * (u⁻¹).1.1) = (u.1.1 * A * (u⁻¹).1.1) * A at hc
    rwa [hu_inv] at hc
  have hoff : ∀ i j : Fin 3, i ≠ j → A j i = 0 := by
    intro i j hij
    suffices h32 : (32 : ℤ) * A j i ^ 2 = 0 by
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h32).resolve_left (by decide))
    have hpos := congrFun (congrFun (hconj_comm i j hij 1) i) i
    have hneg := congrFun (congrFun (hconj_comm i j hij (-1)) i) i
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals
      simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transvection,
        Matrix.one_apply, Matrix.single_apply] at hpos hneg
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      linear_combination hpos + hneg
  have hdiag : ∀ i j : Fin 3, i ≠ j → A i i = A j j := by
    intro i j hij
    suffices h4 : (4 : ℤ) * (A i i - A j j) ^ 2 = 0 by
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h4).resolve_left (by decide)))
    have hpos := congrFun (congrFun (hconj_comm i j hij 1) i) j
    have h01 := hoff 0 1 (by decide); have h02 := hoff 0 2 (by decide)
    have h10 := hoff 1 0 (by decide); have h12 := hoff 1 2 (by decide)
    have h20 := hoff 2 0 (by decide); have h21 := hoff 2 1 (by decide)
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals
      simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transvection,
        Matrix.one_apply, Matrix.single_apply, h01, h02, h10, h12, h20, h21] at hpos
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      linear_combination -hpos
  have hd01 : A 0 0 = A 1 1 := hdiag 0 1 (by decide)
  have hd02 : A 0 0 = A 2 2 := hdiag 0 2 (by decide)
  have hdet : A.det = 1 := g.1.2
  rw [Matrix.det_fin_three, hoff 0 1 (by decide), hoff 0 2 (by decide),
    hoff 1 0 (by decide), hoff 1 2 (by decide), hoff 2 0 (by decide), hoff 2 1 (by decide),
    ← hd01, ← hd02] at hdet
  have hd_eq1 : A 0 0 = 1 := by
    have hd3 : A 0 0 ^ 3 = 1 := by linear_combination hdet
    nlinarith [sq_nonneg (A 0 0), sq_nonneg (A 0 0 - 1)]
  rw [Subgroup.mem_bot]
  apply Subtype.ext; apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A, hoff 0 1 (by decide), hoff 0 2 (by decide), hoff 1 0 (by decide),
      hoff 1 2 (by decide), hoff 2 0 (by decide), hoff 2 1 (by decide), ← hd01, ← hd02, hd_eq1]

/-! ### 3. Universal Coxeter groups contain no `ℤ²`, ruling out `UnitGen` extensions on `H₀` -/

section UniversalCoxeter

variable {ι : Type*}

private abbrev Coxeter (ι : Type*) := Monoid.CoprodI (fun _ : ι ↦ Multiplicative (ZMod 2))

private def coxGen (i : ι) : Coxeter ι :=
  Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd (1 : ZMod 2))

private lemma coxGen_mul_self (i : ι) : coxGen i * coxGen i = 1 := by
  simp only [coxGen, ← map_mul, ← ofAdd_add, show (1 : ZMod 2) + 1 = 0 by decide, ofAdd_zero, map_one]

private lemma coxGen_inv (i : ι) : (coxGen i)⁻¹ = coxGen i :=
  inv_eq_of_mul_eq_one_right (coxGen_mul_self i)

/-- Reduced words in `*_{i : ι} C₂`: lists of `ι` with no adjacent equal letters. -/
private def IsRed : List ι → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a ≠ b ∧ IsRed (b :: t)

private lemma isRed_of_cons {a : ι} {t : List ι} (h : IsRed (a :: t)) : IsRed t := by
  cases t with
  | nil => trivial
  | cons _ _ => exact h.2

private lemma isRed_append {l₁ l₂ : List ι} :
    IsRed (l₁ ++ l₂) ↔
      IsRed l₁ ∧ IsRed l₂ ∧ ∀ a ∈ l₁.getLast?, ∀ b ∈ l₂.head?, a ≠ b := by
  induction l₁ with
  | nil => simp [IsRed]
  | cons a t ih =>
    cases t with
    | nil => cases l₂ <;> simp [IsRed, and_comm]
    | cons c t' =>
      change IsRed (a :: c :: (t' ++ l₂)) ↔ _
      rw [IsRed, ← List.cons_append, ih]
      simp [IsRed, List.getLast?_cons_cons, and_assoc]

private lemma isRed_getElem {l : List ι} (hl : IsRed l) {i : ℕ} (hi : i + 1 < l.length) :
    l[i] ≠ l[i + 1] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases t with
    | nil => simp at hi
    | cons b t' =>
      cases i with
      | zero => exact hl.1
      | succ k => exact ih hl.2 (by simpa using hi)

private abbrev RedWord (ι : Type*) := { l : List ι // IsRed l }

variable [DecidableEq ι]

private def mulStep (i : ι) : RedWord ι → RedWord ι
  | ⟨[], _⟩ => ⟨[i], trivial⟩
  | ⟨a :: t, hw⟩ => if h : i = a then ⟨t, isRed_of_cons hw⟩ else ⟨i :: a :: t, ⟨h, hw⟩⟩

private lemma mulStep_involutive (i : ι) (w : RedWord ι) : mulStep i (mulStep i w) = w := by
  rcases w with ⟨l, hl⟩
  cases l with
  | nil => simp [mulStep]
  | cons a t =>
    by_cases h : i = a
    · subst h; cases t with
      | nil => simp [mulStep]
      | cons b t' => simp [mulStep, hl.1]
    · simp [mulStep, h]

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

private def mulStepHom (i : ι) : Multiplicative (ZMod 2) →* Equiv.Perm (RedWord ι) where
  toFun x := if x = 1 then 1 else ⟨mulStep i, mulStep i, mulStep_involutive i, mulStep_involutive i⟩
  map_one' := by simp
  map_mul' a b := by
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective a
    obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective b
    have h10 : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
    have h11 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
      rw [← ofAdd_add, show (1 : ZMod 2) + 1 = 0 by decide, ofAdd_zero]
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
    · simp [ofAdd_zero]
    · simp [ofAdd_zero, h10]
    · simp [ofAdd_zero, h10]
    · simp only [h11, h10, ↓reduceIte]; exact Equiv.ext fun w => (mulStep_involutive i w).symm

private def redMulList (u : List ι) (v : RedWord ι) : RedWord ι := u.foldr mulStep v

private lemma redMulList_nil_right (w : RedWord ι) : redMulList w.1 ⟨[], trivial⟩ = w := by
  rcases w with ⟨l, hl⟩
  induction l with
  | nil => rfl
  | cons a t ih =>
    change mulStep a (redMulList t ⟨[], trivial⟩) = ⟨a :: t, hl⟩
    rw [ih (isRed_of_cons hl)]
    cases t with
    | nil => rfl
    | cons b t' => simp [mulStep, hl.1]

private def coxeterToPerm : Coxeter ι →* Equiv.Perm (RedWord ι) := Monoid.CoprodI.lift mulStepHom
private def coxeterToWord (x : Coxeter ι) : RedWord ι := coxeterToPerm x ⟨[], trivial⟩

private lemma coxeterToWord_gen (i : ι) : coxeterToWord (coxGen i) = ⟨[i], trivial⟩ := by
  simp [coxGen, coxeterToWord, coxeterToPerm, mulStepHom, mulStep]

private lemma coxeterToPerm_eq_redMulList (x : Coxeter ι) (v : RedWord ι) :
    coxeterToPerm x v = redMulList (coxeterToWord x).1 v := by
  induction x using Monoid.CoprodI.induction_on generalizing v with
  | one => simp [coxeterToWord, redMulList]
  | of i a =>
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective a
    rcases zmod2_cases a with rfl | rfl
    · have h1 : (Monoid.CoprodI.of (M := fun _ : ι ↦ Multiplicative (ZMod 2)) (i := i)
          (Multiplicative.ofAdd (0 : ZMod 2))) = 1 := by rw [ofAdd_zero, map_one]
      rw [h1]; simp [coxeterToWord, redMulList]
    · change coxeterToPerm (coxGen i) v = redMulList (coxeterToWord (coxGen i)).1 v
      rw [coxeterToWord_gen]; simp [coxGen, coxeterToPerm, mulStepHom, redMulList]
  | mul x y ihx ihy =>
    have hassoc : ∀ (u : List ι) (w : RedWord ι),
        redMulList (redMulList u w).1 v = redMulList u (redMulList w.1 v) := by
      intro u; induction u with
      | nil => intro _; rfl
      | cons a t ih =>
        intro w
        change redMulList (mulStep a (redMulList t w)).1 v =
          mulStep a (redMulList t (redMulList w.1 v))
        rw [← ih w]
        rcases redMulList t w with ⟨l, hl⟩
        cases l with
        | nil => simp [mulStep, redMulList]
        | cons b t' =>
          by_cases hab : a = b
          · subst hab; simp only [mulStep, ↓reduceDIte]
            exact (mulStep_involutive a (redMulList t' v)).symm
          · simp [mulStep, hab, redMulList]
    have h1 : coxeterToWord (x * y) = redMulList (coxeterToWord x).1 (coxeterToWord y) := by
      rw [coxeterToWord, map_mul, Equiv.Perm.mul_apply]; exact ihx (coxeterToWord y)
    rw [map_mul, Equiv.Perm.mul_apply, ihy, ihx, h1, hassoc]

private lemma coxeterToWord_mul (x y : Coxeter ι) :
    coxeterToWord (x * y) = redMulList (coxeterToWord x).1 (coxeterToWord y) := by
  simpa [coxeterToWord, map_mul] using coxeterToPerm_eq_redMulList x (coxeterToWord y)

private lemma coxeterToWord_injective : Function.Injective (coxeterToWord (ι := ι)) := by
  let fromList : List ι → Coxeter ι := List.foldr (fun i acc => coxGen i * acc) 1
  have hleft : ∀ x, fromList (coxeterToWord x).1 = x := by
    intro x
    induction x using Monoid.CoprodI.induction_on with
    | one => simp [coxeterToWord, fromList]
    | of i a =>
      obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective a
      rcases zmod2_cases a with rfl | rfl
      · have h1 : (Monoid.CoprodI.of (M := fun _ : ι ↦ Multiplicative (ZMod 2)) (i := i)
            (Multiplicative.ofAdd (0 : ZMod 2))) = 1 := by rw [ofAdd_zero, map_one]
        rw [h1]; simp [coxeterToWord, fromList]
      · change fromList (coxeterToWord (coxGen i)).1 = coxGen i
        rw [coxeterToWord_gen]; simp [fromList]
    | mul x y ihx ihy =>
      rw [coxeterToWord_mul]
      have hmul : ∀ (u : List ι) (w : RedWord ι),
          fromList (redMulList u w).1 = fromList u * fromList w.1 := by
        intro u; induction u with
        | nil => intro _; simp [redMulList, fromList]
        | cons a t ih =>
          intro w
          change fromList (mulStep a (redMulList t w)).1 = (coxGen a * fromList t) * fromList w.1
          rw [mul_assoc, ← ih w]
          rcases redMulList t w with ⟨l, hl⟩
          cases l with
          | nil => simp [mulStep, fromList]
          | cons b t' =>
            by_cases hab : a = b
            · subst hab; simp [mulStep, fromList, ← mul_assoc, coxGen_mul_self]
            · simp [mulStep, hab, fromList]
      rw [hmul, ihx, ihy]
  intro x y h; rw [← hleft x, ← hleft y, h]

/-- Length of the longest common prefix of two lists. -/
private def commonPrefixLen : List ι → List ι → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: t₁, b :: t₂ => if a = b then 1 + commonPrefixLen t₁ t₂ else 0

private lemma commonPrefixLen_le_left (l₁ l₂ : List ι) : commonPrefixLen l₁ l₂ ≤ l₁.length := by
  induction l₁ generalizing l₂ with
  | nil => simp [commonPrefixLen]
  | cons a t₁ ih => cases l₂ with
    | nil => simp [commonPrefixLen]
    | cons b t₂ => simp only [commonPrefixLen, List.length_cons]; split_ifs <;> have := ih t₂ <;> omega

private lemma commonPrefixLen_le_right (l₁ l₂ : List ι) : commonPrefixLen l₁ l₂ ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp [commonPrefixLen]
  | cons a t₁ ih => cases l₂ with
    | nil => simp [commonPrefixLen]
    | cons b t₂ => simp only [commonPrefixLen, List.length_cons]; split_ifs <;> have := ih t₂ <;> omega

private lemma commonPrefixLen_take_right (l₁ l₂ : List ι) {n : ℕ} (hn : l₁.length ≤ n) :
    commonPrefixLen l₁ (l₂.take n) = commonPrefixLen l₁ l₂ := by
  induction l₁ generalizing l₂ n with
  | nil => simp [commonPrefixLen]
  | cons a t₁ ih => cases l₂ with
    | nil => simp [commonPrefixLen]
    | cons b t₂ => cases n with
      | zero => simp at hn
      | succ n' =>
        simp only [List.take_succ_cons, commonPrefixLen]
        split_ifs
        · congr 1; exact ih t₂ (by simpa using hn)
        · rfl

private lemma take_commonPrefixLen_eq (l₁ l₂ : List ι) :
    l₁.take (commonPrefixLen l₁ l₂) = l₂.take (commonPrefixLen l₁ l₂) := by
  induction l₁ generalizing l₂ with
  | nil => simp [commonPrefixLen]
  | cons a t₁ ih => cases l₂ with
    | nil => simp [commonPrefixLen]
    | cons b t₂ =>
      simp only [commonPrefixLen]
      split_ifs with h
      · subst h; simp [Nat.add_comm 1, ih t₂]
      · simp

/-- Exact cancellation formula for `redMulList u.1 v`. -/
private lemma redMulList_eq_take_append_drop (u v : RedWord ι) :
    (redMulList u.1 v).1 =
      u.1.take (u.1.length - commonPrefixLen u.1.reverse v.1) ++
      v.1.drop (commonPrefixLen u.1.reverse v.1) := by
  rcases u with ⟨lu, hlu⟩; rcases v with ⟨lv, hlv⟩
  induction lu using List.reverseRecOn generalizing lv with
  | nil => simp [redMulList, commonPrefixLen]
  | append_singleton u' a ih =>
    have hu' : IsRed u' := (isRed_append.mp hlu).1
    have hmul : redMulList (u' ++ [a]) ⟨lv, hlv⟩ = redMulList u' (mulStep a ⟨lv, hlv⟩) := by
      simp [redMulList, List.foldr_append]
    rw [hmul]
    cases lv with
    | nil =>
      have h2 : redMulList u' ⟨[a], trivial⟩ = ⟨u' ++ [a], hlu⟩ := by
        simpa [redMulList, List.foldr_append, mulStep] using redMulList_nil_right ⟨u' ++ [a], hlu⟩
      simp [mulStep, h2, commonPrefixLen]
    | cons b t =>
      by_cases hab : a = b
      · subst hab
        rw [show mulStep a ⟨a :: t, hlv⟩ = ⟨t, isRed_of_cons hlv⟩ by simp [mulStep],
          ih hu' t (isRed_of_cons hlv)]
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append, commonPrefixLen, ↓reduceIte, List.length_append, List.length_singleton]
        rw [show u'.length + 1 - (1 + commonPrefixLen u'.reverse t) =
            u'.length - commonPrefixLen u'.reverse t by omega,
          List.take_append_of_le_length (Nat.sub_le _ _), Nat.add_comm 1, List.drop_succ_cons]
      · have hchain : IsRed ((u' ++ [a]) ++ (b :: t)) := isRed_append.mpr ⟨hlu, hlv, by
          intro x hx y hy
          simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a []),
            List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          exact hx.symm ▸ hy.symm ▸ hab⟩
        have hres : redMulList (u' ++ [a]) ⟨b :: t, hlv⟩ = ⟨(u' ++ [a]) ++ (b :: t), hchain⟩ := by
          have := redMulList_nil_right ⟨(u' ++ [a]) ++ (b :: t), hchain⟩
          rw [show redMulList ((u' ++ [a]) ++ (b :: t)) ⟨[], trivial⟩ =
            redMulList (u' ++ [a]) (redMulList (b :: t) ⟨[], trivial⟩) by
              simp [redMulList, List.foldr_append],
            redMulList_nil_right ⟨b :: t, hlv⟩] at this
          exact this
        rw [← hmul, hres, show commonPrefixLen (u' ++ [a]).reverse (b :: t) = 0 by
          simp [commonPrefixLen, hab]]
        simp [List.take_of_length_le]

private lemma redMulList_length (u v : RedWord ι) :
    (redMulList u.1 v).1.length =
      u.1.length + v.1.length - 2 * commonPrefixLen u.1.reverse v.1 := by
  rw [redMulList_eq_take_append_drop]
  have h1 : commonPrefixLen u.1.reverse v.1 ≤ u.1.length := by
    simpa using commonPrefixLen_le_left u.1.reverse v.1
  have h2 := commonPrefixLen_le_right u.1.reverse v.1
  simp only [List.length_append, List.length_take, List.length_drop]; omega

/-- A reduced word is cyclically reduced if its first and last letters differ (and length ≥ 2). -/
private def IsCycRed (w : RedWord ι) : Prop :=
  2 ≤ w.1.length ∧ ∀ a b, w.1.head? = some a → w.1.getLast? = some b → a ≠ b

/-- Every element of `*_{i : ι} C₂` of order `> 2` is conjugate to a cyclically reduced element. -/
private lemma exists_conj_isCycRed (a : Coxeter ι) (ha1 : a ≠ 1) (ha2 : a ^ 2 ≠ 1) :
    ∃ g : Coxeter ι, IsCycRed (coxeterToWord (g * a * g⁻¹)) := by
  have aux : ∀ n : ℕ, ∀ x : Coxeter ι,
      (coxeterToWord x).1.length ≤ n → x ≠ 1 → x ^ 2 ≠ 1 →
      ∃ g, IsCycRed (coxeterToWord (g * x * g⁻¹)) := by
    intro n; induction n with
    | zero =>
      intro x hx hx1 _
      exact absurd (coxeterToWord_injective <| Subtype.ext <| by
        simpa [coxeterToWord] using List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hx)) hx1
    | succ n ih =>
      intro x hx hx1 hx2
      rcases hwx : coxeterToWord x with ⟨lx, hlx⟩
      cases lx with
      | nil =>
        exact absurd (coxeterToWord_injective <| Subtype.ext <| by
          simpa [coxeterToWord] using congrArg Subtype.val hwx) hx1
      | cons i rest =>
        cases rest using List.reverseRecOn with
        | nil =>
          exfalso; apply hx2
          have hx_eq : x = coxGen i := coxeterToWord_injective (hwx.trans (coxeterToWord_gen i).symm)
          rw [hx_eq, sq, coxGen_mul_self]
        | append_singleton mid j =>
          by_cases hij : i = j
          · subst hij
            let s := coxGen i
            have hconj_word : (coxeterToWord (s * x * s⁻¹)).1 = mid := by
              rw [coxGen_inv, coxeterToWord_mul, coxeterToWord_mul, coxeterToWord_gen, hwx]
              rw [show redMulList [i] ⟨i :: (mid ++ [i]), hlx⟩ = ⟨mid ++ [i], isRed_of_cons hlx⟩ by
                simp [redMulList, mulStep]]
              rw [show redMulList (mid ++ [i]) ⟨[i], trivial⟩ =
                redMulList mid (redMulList [i] ⟨[i], trivial⟩) by simp [redMulList, List.foldr_append]]
              rw [show redMulList [i] ⟨[i], trivial⟩ = ⟨[], trivial⟩ by simp [redMulList, mulStep]]
              exact congrArg Subtype.val (redMulList_nil_right ⟨mid, (isRed_append.mp (isRed_of_cons hlx)).1⟩)
            have hlen_mid : (coxeterToWord (s * x * s⁻¹)).1.length ≤ n := by
              rw [hconj_word]; rw [hwx] at hx; simp at hx; omega
            have hne1 : s * x * s⁻¹ ≠ 1 := fun h => hx1 (by simpa [mul_assoc] using congrArg (s⁻¹ * · * s) h)
            have hne2 : (s * x * s⁻¹) ^ 2 ≠ 1 := fun h => hx2 (by
              have : s * x ^ 2 * s⁻¹ = 1 := by simpa [conj_pow] using h
              simpa [mul_assoc] using congrArg (s⁻¹ * · * s) this)
            obtain ⟨g, hg⟩ := ih (s * x * s⁻¹) hlen_mid hne1 hne2
            exact ⟨g * s, by simpa [mul_assoc] using hg⟩
          · refine ⟨1, ?_⟩
            simp only [one_mul, inv_one, mul_one, hwx]
            refine ⟨by simp, fun a' b' ha' hb' => ?_⟩
            simp only [List.head?_cons, Option.some.injEq] at ha'
            have hlast : (i :: (mid ++ [j])).getLast? = some j := by
              rw [show i :: (mid ++ [j]) = (i :: mid) ++ [j] from rfl,
                List.getLast?_append_of_ne_nil _ (List.cons_ne_nil j []), List.getLast?_singleton]
            rw [hlast, Option.some.injEq] at hb'
            exact ha'.symm ▸ hb'.symm ▸ hij
  exact aux (coxeterToWord a).1.length a le_rfl ha1 ha2

/-- Positive powers of a cyclically reduced word undergo zero cancellation. -/
private lemma coxeterToWord_pow_of_isCycRed {a : Coxeter ι}
    (ha : IsCycRed (coxeterToWord a)) (k : ℕ) :
    (coxeterToWord (a ^ k)).1 = (List.replicate k (coxeterToWord a).1).flatten := by
  induction k with
  | zero => simp [coxeterToWord]
  | succ k ih =>
    rw [pow_succ', coxeterToWord_mul, redMulList_eq_take_append_drop, ih]
    cases k with
    | zero =>
      simp only [List.replicate_zero, List.flatten_nil]
      rw [show commonPrefixLen (coxeterToWord a).1.reverse [] = 0 by
        cases (coxeterToWord a).1.reverse <;> rfl]
      simp
    | succ k' =>
      have hcp0 : commonPrefixLen (coxeterToWord a).1.reverse
          (List.replicate (k' + 1) (coxeterToWord a).1).flatten = 0 := by
        rcases hwa : coxeterToWord a with ⟨la, hla⟩
        cases la with
        | nil => simp [IsCycRed, hwa] at ha
        | cons x xs =>
          cases hrev : (x :: xs).reverse with
          | nil => exact absurd (congrArg List.length hrev) (by simp)
          | cons y ys =>
            have hne : x ≠ y := ha.2 x y (by simp [hwa])
              (by simp [hwa, ← List.head?_reverse, hrev])
            simp [List.replicate_succ, List.flatten_cons, commonPrefixLen, hne.symm]
      rw [hcp0]; simp [List.replicate_succ]

/-- No two commuting elements of `*_{i : ι} C₂` can generate a free abelian group `ℤ²`. -/
private lemma no_commuting_free_z2_in_coxeter (a b : Coxeter ι)
    (hab : a * b = b * a) (hfree : ∀ p q : ℤ, a ^ p * b ^ q = 1 → p = 0 ∧ q = 0) : False := by
  have ha1 : a ≠ 1 := fun h => by have := (hfree 1 0 (by simp [h])).1; omega
  have ha2 : a ^ 2 ≠ 1 := fun h => by have := (hfree 2 0 (by simp [h])).1; omega
  obtain ⟨g, hcyc⟩ := exists_conj_isCycRed a ha1 ha2
  let a₀ := g * a * g⁻¹
  let b₀ := g * b * g⁻¹
  have hab₀ : a₀ * b₀ = b₀ * a₀ := by
    calc a₀ * b₀ = g * (a * b) * g⁻¹ := by simp only [a₀, b₀]; group
      _ = g * (b * a) * g⁻¹ := by rw [hab]
      _ = b₀ * a₀ := by simp only [a₀, b₀]; group
  have hfree₀ : ∀ p q : ℤ, a₀ ^ p * b₀ ^ q = 1 → p = 0 ∧ q = 0 := fun p q hpq => by
    have hconj : g * (a ^ p * b ^ q) * g⁻¹ = 1 := by
      calc g * (a ^ p * b ^ q) * g⁻¹ = (g * a ^ p * g⁻¹) * (g * b ^ q * g⁻¹) := by group
        _ = a₀ ^ p * b₀ ^ q := by rw [← conj_zpow, ← conj_zpow]
        _ = 1 := hpq
    exact hfree p q (by simpa [mul_assoc] using congrArg (g⁻¹ * · * g) hconj)
  let L := (coxeterToWord a₀).1.length
  have hL : 2 ≤ L := hcyc.1
  have hpow_len : ∀ k : ℕ, (coxeterToWord (a₀ ^ k)).1.length = k * L := fun k => by
    rw [coxeterToWord_pow_of_isCycRed hcyc k, List.length_flatten, List.map_replicate,
      List.sum_replicate, smul_eq_mul]
  have hpow_take : ∀ {k₁ k₂ n : ℕ}, n ≤ k₁ * L → k₁ ≤ k₂ →
      (coxeterToWord (a₀ ^ k₁)).1.take n = (coxeterToWord (a₀ ^ k₂)).1.take n := by
    intro k₁ k₂ n hn hk
    rw [coxeterToWord_pow_of_isCycRed hcyc k₁, coxeterToWord_pow_of_isCycRed hcyc k₂,
      show List.replicate k₂ (coxeterToWord a₀).1 =
        List.replicate k₁ (coxeterToWord a₀).1 ++ List.replicate (k₂ - k₁) (coxeterToWord a₀).1 by
        rw [← List.replicate_add, Nat.add_sub_cancel' hk],
      List.flatten_append, List.take_append_of_le_length]
    rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]; exact hn
  let cancel (x : Coxeter ι) (k : ℕ) : ℕ :=
    commonPrefixLen (coxeterToWord x).1.reverse (coxeterToWord (a₀ ^ k)).1
  have hcancel_stable : ∀ x k₁ k₂,
      (coxeterToWord x).1.length ≤ k₁ * L → k₁ ≤ k₂ → cancel x k₁ = cancel x k₂ := by
    intro x k₁ k₂ hlen hk
    simp only [cancel]
    have hrlen : (coxeterToWord x).1.reverse.length = (coxeterToWord x).1.length := List.length_reverse
    rw [← commonPrefixLen_take_right _ _ (n := (coxeterToWord x).1.length) (by omega),
      ← commonPrefixLen_take_right _ (coxeterToWord (a₀ ^ k₂)).1 (n := (coxeterToWord x).1.length) (by omega),
      hpow_take hlen hk]
  -- Translation length `f(x) = |x| - 2 * cancel(x, |x| + 1)` on the centralizer of `a₀`.
  let f (x : Coxeter ι) : ℤ :=
    ((coxeterToWord x).1.length : ℤ) - 2 * (cancel x ((coxeterToWord x).1.length + 1) : ℤ)
  have hcancel_eq_std : ∀ x k, (coxeterToWord x).1.length ≤ k * L →
      cancel x k = cancel x ((coxeterToWord x).1.length + 1) := fun x k hk => by
    by_cases hcmp : k ≤ (coxeterToWord x).1.length + 1
    · exact hcancel_stable x k _ hk hcmp
    · exact (hcancel_stable x ((coxeterToWord x).1.length + 1) k (by nlinarith) (by omega)).symm
  have hf_eq : ∀ x k, (coxeterToWord x).1.length ≤ k * L →
      ((coxeterToWord (x * a₀ ^ k)).1.length : ℤ) = (k * L : ℤ) + f x := by
    intro x k hk
    have hlen : (coxeterToWord (x * a₀ ^ k)).1.length =
        (coxeterToWord x).1.length + k * L - 2 * cancel x k := by
      rw [coxeterToWord_mul, redMulList_length, hpow_len k]
    have hle1 : cancel x k ≤ (coxeterToWord x).1.length := by
      simpa [cancel] using commonPrefixLen_le_left (coxeterToWord x).1.reverse _
    have hle2 : cancel x k ≤ k * L := by rw [← hpow_len k]; exact commonPrefixLen_le_right _ _
    have hstab := hcancel_eq_std x k hk
    rw [hlen, hstab, Nat.cast_sub (by omega)]
    dsimp only [f]; push_cast; ring
  have hf_mul : ∀ x y, x * a₀ = a₀ * x → y * a₀ = a₀ * y → f (x * y) = f x + f y := by
    intro x y hx hy
    let k := (coxeterToWord x).1.length + (coxeterToWord y).1.length + (coxeterToWord (x * y)).1.length + 1
    have hkx : (coxeterToWord x).1.length ≤ k * L := (by dsimp [k]; omega : _ ≤ k).trans (Nat.le_mul_of_pos_right k (by omega))
    have hky : (coxeterToWord y).1.length ≤ k * L := (by dsimp [k]; omega : _ ≤ k).trans (Nat.le_mul_of_pos_right k (by omega))
    have hkxy : (coxeterToWord (x * y)).1.length ≤ k * L := (by dsimp [k]; omega : _ ≤ k).trans (Nat.le_mul_of_pos_right k (by omega))
    have hkxy_sum : (coxeterToWord x).1.length + (coxeterToWord y).1.length ≤ k * L :=
      (by dsimp [k]; omega : _ ≤ k).trans (Nat.le_mul_of_pos_right k (by omega))
    have hprefix : (coxeterToWord (y * a₀ ^ k)).1.take (coxeterToWord x).1.length =
        (coxeterToWord (a₀ ^ k)).1.take (coxeterToWord x).1.length := by
      rw [Commute.pow_right hy k, coxeterToWord_mul, redMulList_eq_take_append_drop]
      have hc_le : commonPrefixLen (coxeterToWord (a₀ ^ k)).1.reverse (coxeterToWord y).1 ≤
          (coxeterToWord y).1.length := commonPrefixLen_le_right _ _
      rw [List.take_append_of_le_length (by rw [List.length_take, hpow_len k]; omega),
        List.take_take, Nat.min_eq_left (by rw [hpow_len k]; omega)]
    have hcancel_eq : commonPrefixLen (coxeterToWord x).1.reverse (coxeterToWord (y * a₀ ^ k)).1 =
        cancel x k := by
      simp only [cancel]
      rw [← commonPrefixLen_take_right _ _ (n := (coxeterToWord x).1.length) (by simp),
        ← commonPrefixLen_take_right _ (coxeterToWord (a₀ ^ k)).1 (n := (coxeterToWord x).1.length) (by simp),
        hprefix]
    have hlen_assoc : (coxeterToWord (x * y * a₀ ^ k)).1.length =
        (coxeterToWord x).1.length + (coxeterToWord (y * a₀ ^ k)).1.length - 2 * cancel x k := by
      rw [mul_assoc, coxeterToWord_mul, redMulList_length, hcancel_eq]
    have hcancel_le1 : cancel x k ≤ (coxeterToWord x).1.length := by
      simpa [cancel] using commonPrefixLen_le_left (coxeterToWord x).1.reverse _
    have hcancel_le2 : cancel x k ≤ (coxeterToWord (y * a₀ ^ k)).1.length := by
      rw [← hcancel_eq]; exact commonPrefixLen_le_right _ _
    have hlen_z : ((coxeterToWord (x * y * a₀ ^ k)).1.length : ℤ) =
        ((coxeterToWord x).1.length : ℤ) + ((coxeterToWord (y * a₀ ^ k)).1.length : ℤ) -
          2 * (cancel x k : ℤ) := by omega
    rw [hf_eq (x * y) k hkxy, hf_eq y k hky, hcancel_eq_std x k hkx] at hlen_z
    dsimp only [f] at hlen_z ⊢; linarith
  have hf_zero : ∀ x, x * a₀ = a₀ * x → f x = 0 → x = 1 := by
    intro x hx hfx
    let k := (coxeterToWord x).1.length + 1
    let c := cancel x k
    have hlen2c : (coxeterToWord x).1.length = 2 * c := by dsimp only [f, c, k] at hfx ⊢; omega
    by_cases hc0 : c = 0
    · exact coxeterToWord_injective <| Subtype.ext <| by
        simpa [coxeterToWord] using List.eq_nil_of_length_eq_zero (by omega : (coxeterToWord x).1.length = 0)
    · exfalso
      have hword_eq := congrArg (fun z => (coxeterToWord z).1) (Commute.pow_right hx k)
      rw [coxeterToWord_mul, coxeterToWord_mul, redMulList_eq_take_append_drop,
        redMulList_eq_take_append_drop] at hword_eq
      set cR := commonPrefixLen (coxeterToWord (a₀ ^ k)).1.reverse (coxeterToWord x).1
      have hlen_eq := congrArg List.length hword_eq
      simp only [List.length_append, List.length_take, List.length_drop, hpow_len k] at hlen_eq
      have hcR_le : cR ≤ (coxeterToWord x).1.length := commonPrefixLen_le_right _ _
      have hkL_ge : (coxeterToWord x).1.length ≤ k * L :=
        (by dsimp [k]; omega : _ ≤ k).trans (Nat.le_mul_of_pos_right k (by omega))
      have hc_def : commonPrefixLen (coxeterToWord x).1.reverse (coxeterToWord (a₀ ^ k)).1 = c := rfl
      rw [hc_def] at hlen_eq
      have hc_eq_cR : c = cR := by omega
      have htake_c := congrArg (List.take c) hword_eq
      rw [List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take,
        Nat.min_eq_left (by omega),
        List.take_append_of_le_length (by rw [List.length_take, hpow_len k]; omega), List.take_take,
        Nat.min_eq_left (by rw [hpow_len k]; omega)] at htake_c
      have heq_takes : (coxeterToWord x).1.take c = (coxeterToWord x).1.reverse.take c :=
        htake_c.trans (take_commonPrefixLen_eq _ _).symm
      have hidx : (coxeterToWord x).1[c - 1]'(by omega) = (coxeterToWord x).1[c]'(by omega) := by
        have hL1 : ((coxeterToWord x).1.take c)[c - 1]'(by rw [List.length_take]; omega) =
            (coxeterToWord x).1[c - 1]'(by omega) := List.getElem_take
        have hR1 : ((coxeterToWord x).1.reverse.take c)[c - 1]'(by rw [List.length_take, List.length_reverse]; omega) =
            (coxeterToWord x).1.reverse[c - 1]'(by rw [List.length_reverse]; omega) := List.getElem_take
        have hR2 : (coxeterToWord x).1.reverse[c - 1]'(by rw [List.length_reverse]; omega) =
            (coxeterToWord x).1[c]'(by omega) := by rw [List.getElem_reverse]; congr 1; omega
        rw [← hL1, ← hR2, ← hR1]; simp [heq_takes]
      have hchain := isRed_getElem (coxeterToWord x).2 (i := c - 1) (by omega)
      simp only [show c - 1 + 1 = c by omega] at hchain
      exact hchain hidx
  have hf_one : f 1 = 0 := by simp [f, cancel, coxeterToWord, commonPrefixLen]
  have hf_zpow : ∀ x (n : ℤ), x * a₀ = a₀ * x → f (x ^ n) = n * f x := by
    intro x n hx
    have hnat : ∀ k : ℕ, f (x ^ k) = (k : ℤ) * f x := fun k => by
      induction k with
      | zero => simp [hf_one]
      | succ k ih => rw [pow_succ, hf_mul (x ^ k) x (Commute.pow_left hx k) hx, ih]; push_cast; ring
    cases n with
    | ofNat k => simpa using hnat k
    | negSucc k =>
      have hxi : (x ^ (k + 1))⁻¹ * a₀ = a₀ * (x ^ (k + 1))⁻¹ := by
        calc (x ^ (k + 1))⁻¹ * a₀ = (x ^ (k + 1))⁻¹ * (a₀ * x ^ (k + 1)) * (x ^ (k + 1))⁻¹ := by group
          _ = (x ^ (k + 1))⁻¹ * (x ^ (k + 1) * a₀) * (x ^ (k + 1))⁻¹ := by rw [← Commute.pow_left hx (k + 1)]
          _ = a₀ * (x ^ (k + 1))⁻¹ := by group
      have h0 := hf_mul (x ^ (k + 1)) (x ^ (k + 1))⁻¹ (Commute.pow_left hx (k + 1)) hxi
      rw [mul_inv_cancel, hf_one, hnat (k + 1)] at h0
      rw [zpow_negSucc, Int.negSucc_eq]; push_cast at h0 ⊢; linarith
  let p : ℤ := f b₀
  let q : ℤ := -f a₀
  have hrel_1 : a₀ ^ p * b₀ ^ q = 1 := hf_zero _
    (Commute.mul_left (Commute.zpow_left rfl p) (Commute.zpow_left hab₀.symm q))
    (by rw [hf_mul _ _ (Commute.zpow_left rfl p) (Commute.zpow_left hab₀.symm q),
        hf_zpow a₀ p rfl, hf_zpow b₀ q hab₀.symm]; dsimp only [p, q]; ring)
  have hfa0 : f a₀ = 0 := by have := (hfree₀ p q hrel_1).2; dsimp only [q] at this; omega
  exact ha1 (by simpa [a₀, mul_assoc] using congrArg (g⁻¹ * · * g) (hf_zero a₀ rfl hfa0))

end UniversalCoxeter

/-- `H₀` admits no extension `1 → ℤⁿ → H₀ → *_{i : ι} C₂ → 1`. -/
theorem h0_no_universalCoxeter_extension_proved
    (ι : Type*) (n : ℕ)
    (π : H0 →* Monoid.CoprodI (fun _ : ι ↦ Multiplicative (ZMod 2))) :
    IsEmpty (π.ker ≃* Multiplicative (Fin n → ℤ)) := by
  classical
  refine ⟨fun e => ?_⟩
  have hinj : Function.Injective π := (MonoidHom.ker_eq_bot_iff π).mp <|
    h0_no_nontrivial_abelian_normal_subgroup_proved π.ker π.normal_ker fun a b =>
      e.injective (by rw [map_mul, map_mul, mul_comm])
  let u : H0 := ⟨slTransvection 2 0 (by decide) (4 * 1), slTransvection_four_mem_h0 2 0 (by decide) 1⟩
  let v : H0 := ⟨slTransvection 2 1 (by decide) (4 * 1), slTransvection_four_mem_h0 2 1 (by decide) 1⟩
  have huv_mat : ∀ p q : ℤ, (u ^ p * v ^ q).1.1 = !![1, 0, 0; 0, 1, 0; 4 * p, 4 * q, 1] := fun p q => by
    change (slTransvection 2 0 (by decide) (4 * 1 : ℤ) ^ p).1 *
      (slTransvection 2 1 (by decide) (4 * 1 : ℤ) ^ q).1 = _
    rw [slTransvection_zpow, slTransvection_zpow]
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [slTransvection, Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single] <;>
      ring
  have huv_comm : u * v = v * u := Subtype.ext <| Subtype.ext <| by
    change u.1.1 * v.1.1 = v.1.1 * u.1.1
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [u, v, slTransvection, Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.single_apply, Matrix.one_apply]
  have hfree : ∀ p q : ℤ, (π u) ^ p * (π v) ^ q = 1 → p = 0 ∧ q = 0 := fun p q hpq => by
    have h1 : u ^ p * v ^ q = 1 := hinj (by simpa [map_mul, map_zpow] using hpq)
    have hm := congrArg (fun x : H0 => x.1.1) h1
    rw [huv_mat p q] at hm
    exact ⟨by simpa using congrFun (congrFun hm 2) 0, by simpa using congrFun (congrFun hm 2) 1⟩
  exact no_commuting_free_z2_in_coxeter (π u) (π v) (by rw [← map_mul, huv_comm, map_mul]) hfree

end H0Units
