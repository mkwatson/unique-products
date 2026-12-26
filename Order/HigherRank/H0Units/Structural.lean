module

public import Order.HigherRank.H0Units.PadicClosure
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Solvable

/-!
# Structural obstructions for `H₀ ≤ SL₃(ℤ)`

Proves the three structural obstruction theorems for `H₀`:
* `H0Units.h0_congruence_hom_to_oddPGroup_trivial`: every congruence homomorphism from `H₀` into
  a finite `ℓ`-group (`ℓ ≠ 2`) is trivial.
* `H0Units.h0_no_nontrivial_abelian_normal_subgroup`: every abelian normal subgroup of `H₀` is
  trivial.
* `H0Units.h0_no_universalCoxeter_extension`: `H₀` admits no extension
  `1 → ℤⁿ → H₀ → *_{i : ι} C₂ → 1`.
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
    change Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 4))
        (slTransvection i j hij (4 * r)) = 1
    rw [map_slTransvection]
    apply Subtype.ext; ext a b
    have h40 : ((4 * r : ℤ) : ZMod 4) = 0 := by
      push_cast
      have h4 : (4 : ZMod 4) = 0 := by decide
      rw [h4, zero_mul]
    simp [slTransvection, Matrix.transvection, Matrix.single_apply, Matrix.one_apply, h40]
  rw [h1]
  exact V4Mod4.one_mem

private lemma slTransvection_commutator {R : Type*} [CommRing R]
    (i k j : Fin 3) (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j) (a b : R) :
    slTransvection i k hik a * slTransvection k j hkj b *
      (slTransvection i k hik a)⁻¹ * (slTransvection k j hkj b)⁻¹ =
      slTransvection i j hij (a * b) := by
  have hinv : ∀ (u v : Fin 3) (huv : u ≠ v) (c : R),
      (slTransvection u v huv c)⁻¹ = slTransvection u v huv (-c) := by
    intro u v huv c
    apply inv_eq_of_mul_eq_one_right
    apply Subtype.ext
    change Matrix.transvection u v c * Matrix.transvection u v (-c) = 1
    rw [Matrix.transvection_mul_transvection_same u v huv]
    simp [Matrix.transvection]
  rw [hinv i k hik a, hinv k j hkj b]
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
      Matrix.single_apply, Matrix.one_apply] <;> ring

private lemma gamma_pow2_sq {r : ℕ} (hr : 1 ≤ r) {g : SL3Z} (hg : g ∈ Gamma (2 ^ r)) :
    g ^ 2 ∈ Gamma (2 ^ (r + 1)) := by
  change modNHom (2 ^ (r + 1)) (g ^ 2) = 1
  have hdvd : ∀ i j : Fin 3, (2 : ℤ) ^ r ∣ (g.1 - 1) i j := by
    intro i j
    have hker : modNHom (2 ^ r) g = 1 := hg
    have hentry : ((g.1 i j : ℤ) : ZMod (2 ^ r)) =
        (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ r))) i j := by
      have := congrArg (fun X : Matrix.SpecialLinearGroup (Fin 3) (ZMod (2 ^ r)) => X.1 i j) hker
      simpa [modNHom, Matrix.SpecialLinearGroup.map_apply_coe] using this
    have hsub0 : (((g.1 - 1) i j : ℤ) : ZMod (2 ^ r)) = 0 := by
      simp only [Matrix.sub_apply, Int.cast_sub, hentry]
      have h1cast : (((1 : Matrix (Fin 3) (Fin 3) ℤ) i j : ℤ) : ZMod (2 ^ r)) =
          (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ r))) i j := by
        fin_cases i <;> fin_cases j <;> simp
      rw [h1cast, sub_self]
    have hnat : ((2 ^ r : ℕ) : ℤ) ∣ (g.1 - 1) i j :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ r)).mp hsub0
    simpa using hnat
  let D : Matrix (Fin 3) (Fin 3) ℤ := g.1 - 1
  have hgD : g.1 = 1 + D := by simp [D]
  have hsq : g.1 ^ 2 - 1 = (2 : ℤ) • D + D ^ 2 := by
    rw [hgD, sq, add_mul, mul_add, mul_add]
    simp only [one_mul, mul_one, two_zsmul, ← sq, one_pow]
    abel
  apply Subtype.ext; ext i j
  have h1cast : (((1 : Matrix (Fin 3) (Fin 3) ℤ) i j : ℤ) : ZMod (2 ^ (r + 1))) =
      (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ (r + 1)))) i j := by
    fin_cases i <;> fin_cases j <;> simp
  change (((g.1 ^ 2) i j : ℤ) : ZMod (2 ^ (r + 1))) =
    (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ (r + 1)))) i j
  rw [← h1cast, ← sub_eq_zero, ← Int.cast_sub]
  change (((g.1 ^ 2 - (1 : Matrix (Fin 3) (Fin 3) ℤ)) i j : ℤ) : ZMod (2 ^ (r + 1))) = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [hsq]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  apply dvd_add
  · rw [pow_succ']
    exact mul_dvd_mul_left 2 (hdvd i j)
  · rw [sq, Matrix.mul_apply]
    apply Finset.dvd_sum
    intro k _
    have hmul : (2 : ℤ) ^ r * (2 : ℤ) ^ r ∣ D i k * D k j :=
      mul_dvd_mul (hdvd i k) (hdvd k j)
    refine dvd_trans ?_ hmul
    rw [← pow_add]
    exact pow_dvd_pow (2 : ℤ) (by omega)

private lemma h0_pow_two_pow_mem_gamma (a : ℕ) (g : H0) :
    g.1 ^ (2 ^ a) ∈ Gamma (2 ^ a) := by
  induction a with
  | zero =>
    change modNHom 1 (g.1 ^ 1) = 1
    apply Subtype.ext; ext i j
    exact Subsingleton.elim _ _
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      -- `g ∈ H0 → g^2 ∈ Gamma 4 ≤ Gamma 2`
      have hsq4 : g.1 ^ 2 ∈ Gamma 4 := by
        change modNHom 4 (g.1 ^ 2) = 1
        rw [map_pow, sq]
        exact carrier_sq_eq_one g.2
      change modNHom 2 (g.1 ^ 2) = 1
      have hred : Matrix.SpecialLinearGroup.map (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))
          (modNHom 4 g.1) = modNHom 2 g.1 := by
        apply Subtype.ext; ext i j
        simp [modNHom, Matrix.SpecialLinearGroup.map_apply_coe]
      rw [map_pow, ← hred, ← map_pow, ← map_pow, show modNHom 4 (g.1 ^ 2) = 1 from hsq4, map_one]
    · have hn1 : 1 ≤ n := by omega
      have hpow : g.1 ^ (2 ^ (n + 1)) = (g.1 ^ (2 ^ n)) ^ 2 := by
        rw [← pow_mul, ← pow_succ]
      rw [hpow]
      exact gamma_pow2_sq hn1 ih

private lemma gamma_inter_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) {g : SL3Z}
    (ha : g ∈ Gamma a) (hb : g ∈ Gamma b) : g ∈ Gamma (a * b) := by
  change modNHom (a * b) g = 1
  apply Subtype.ext; ext i j
  have h1cast : ∀ n : ℕ, (((1 : Matrix (Fin 3) (Fin 3) ℤ) i j : ℤ) : ZMod n) =
      (1 : Matrix (Fin 3) (Fin 3) (ZMod n)) i j := fun n => by
    fin_cases i <;> fin_cases j <;> simp
  have hdvd : ∀ n : ℕ, g ∈ Gamma n → (n : ℤ) ∣ (g.1 - 1) i j := fun n hn => by
    have hentry : ((g.1 i j : ℤ) : ZMod n) = (1 : Matrix (Fin 3) (Fin 3) (ZMod n)) i j := by
      have := congrArg (fun X : Matrix.SpecialLinearGroup (Fin 3) (ZMod n) => X.1 i j) hn
      simpa [modNHom, Matrix.SpecialLinearGroup.map_apply_coe] using this
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp
    simp [Matrix.sub_apply, hentry, h1cast n]
  have hda : (a : ℤ) ∣ (g.1 - 1) i j := hdvd a ha
  have hdb : (b : ℤ) ∣ (g.1 - 1) i j := hdvd b hb
  have hcopZ : IsCoprime (a : ℤ) (b : ℤ) := by exact_mod_cast hcop.isCoprime
  have hdab : ((a * b : ℕ) : ℤ) ∣ (g.1 - 1) i j := by
    push_cast
    exact hcopZ.mul_dvd hda hdb
  have hsub0 : (((g.1 - 1) i j : ℤ) : ZMod (a * b)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (a * b)).mpr hdab
  change ((g.1 i j : ℤ) : ZMod (a * b)) = (1 : Matrix (Fin 3) (Fin 3) (ZMod (a * b))) i j
  rw [← h1cast (a * b), ← sub_eq_zero, ← Int.cast_sub]
  exact hsub0

private lemma gamma_le_of_dvd {M N : ℕ} (h : M ∣ N) : Gamma N ≤ Gamma M := by
  intro g hg
  change modNHom M g = 1
  have hred : Matrix.SpecialLinearGroup.map (ZMod.castHom h (ZMod M)) (modNHom N g) =
      modNHom M g := by
    apply Subtype.ext; ext i j
    simp [modNHom, Matrix.SpecialLinearGroup.map_apply_coe]
  rw [← hred, show modNHom N g = 1 from hg, map_one]

/-- Every congruence homomorphism from `H₀` into a finite `ℓ`-group (`ℓ ≠ 2`) is trivial. -/
theorem h0_congruence_hom_to_oddPGroup_trivial_proved
    {P : Type*} [Group P] [Finite P] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hP : IsPGroup ℓ P)
    (φ : H0 →* P)
    (hcong : ∃ M : ℕ, 1 ≤ M ∧ ∀ g : H0, (g : SL3Z) ∈ Gamma M → φ g = 1) :
    φ = 1 := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨M, hMpos, hMker⟩ := hcong
  -- Factor `M = 2^a * m` with `m` odd.
  let a := M.factorization 2
  have h2a_dvd : 2 ^ a ∣ M := Nat.ordProj_dvd M 2
  let m := M / 2 ^ a
  have hM_eq : M = 2 ^ a * m := (Nat.mul_div_cancel' h2a_dvd).symm
  have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) h2a_dvd) (pow_pos (by decide) a)
  have hm_odd : ¬ 2 ∣ m := by
    intro h2m
    have hpow : 2 ^ (a + 1) ∣ M := by
      rw [hM_eq, pow_succ]
      exact mul_dvd_mul_left (2 ^ a) h2m
    have hle := ((by decide : Nat.Prime 2).pow_dvd_iff_le_factorization (by omega)).mp hpow
    omega
  have hcop2m : Nat.Coprime (2 ^ a) m :=
    ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr hm_odd).pow_left a
  have hcop16m : Nat.Coprime 16 m := by
    simpa using ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr hm_odd).pow_left 4
  -- Work inside the finite `ℓ`-group `K = φ.range`.
  let K : Subgroup P := φ.range
  have hKP : IsPGroup ℓ K := hP.to_subgroup K
  have : Group.IsNilpotent K := hKP.isNilpotent
  have : Group.IsSolvable K := inferInstance
  -- Lift every element of `SL₃(ℤ/mℤ)` to a product of commutators in `H₀`.
  have hlift_comm : ∀ A : Matrix.SpecialLinearGroup (Fin 3) (ZMod m),
      ∃ w : H0, modNHom m w.1 = A ∧
        (⟨φ w, ⟨w, rfl⟩⟩ : K) ∈ commutator K := by
    intro A
    have hAmem : A ∈ elemSubgroup (ZMod m) := by
      rw [elemSubgroup_zmod_eq_top m hm_pos]; trivial
    refine Subgroup.closure_induction (p := fun A _ =>
      ∃ w : H0, modNHom m w.1 = A ∧ (⟨φ w, ⟨w, rfl⟩⟩ : K) ∈ commutator K)
      ?_ ?_ ?_ ?_ hAmem
    · rintro _ ⟨i, j, hij, c, rfl⟩
      -- Pick the third index `k ∉ {i, j}`.
      have hk_ex : ∃ k : Fin 3, i ≠ k ∧ k ≠ j := by
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
      obtain ⟨k, hik, hkj⟩ := hk_ex
      -- Invert `16` in `ZMod m`.
      have : NeZero m := ⟨by omega⟩
      have h16u : IsUnit (16 : ZMod m) := (ZMod.isUnit_iff_coprime 16 m).mpr hcop16m
      obtain ⟨u16, hu16⟩ := h16u
      let r : ℤ := ((c * ((u16⁻¹ : (ZMod m)ˣ) : ZMod m)).val : ℤ)
      have h16r : ((16 * r : ℤ) : ZMod m) = c := by
        push_cast
        have hval : (r : ZMod m) = c * ((u16⁻¹ : (ZMod m)ˣ) : ZMod m) := by
          simp only [r, Int.cast_natCast, ZMod.natCast_zmod_val]
        rw [hval, ← hu16]
        calc (u16 : ZMod m) * (c * ((u16⁻¹ : (ZMod m)ˣ) : ZMod m))
            = c * ((u16 : ZMod m) * ((u16⁻¹ : (ZMod m)ˣ) : ZMod m)) := by ring
          _ = c := by simp
      let u : H0 := ⟨slTransvection i k hik (4 * 1), slTransvection_four_mem_h0 i k hik 1⟩
      let v : H0 := ⟨slTransvection k j hkj (4 * r), slTransvection_four_mem_h0 k j hkj r⟩
      let w : H0 := u * v * u⁻¹ * v⁻¹
      refine ⟨w, ?_, ?_⟩
      · have hw1 : w.1 = slTransvection i j hij (16 * r) := by
          have hc := slTransvection_commutator i k j hik hkj hij (4 * 1 : ℤ) (4 * r)
          have hring : (4 * 1 : ℤ) * (4 * r) = 16 * r := by ring
          rw [hring] at hc
          exact hc
        rw [hw1]
        change Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod m))
            (slTransvection i j hij (16 * r)) = slTransvection i j hij c
        rw [map_slTransvection]
        simp [h16r]
      · have hcomm_eq : (⟨φ w, ⟨w, rfl⟩⟩ : K) =
            ⁅(⟨φ u, ⟨u, rfl⟩⟩ : K), (⟨φ v, ⟨v, rfl⟩⟩ : K)⁆ := by
          apply Subtype.ext
          simp [w, commutatorElement_def]
        rw [hcomm_eq]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    · refine ⟨1, map_one _, ?_⟩
      have h1 : (⟨φ 1, ⟨1, rfl⟩⟩ : K) = 1 := Subtype.ext (map_one φ)
      rw [h1]
      exact Subgroup.one_mem _
    · rintro _ _ _ _ ⟨w₁, hw1, hc1⟩ ⟨w₂, hw2, hc2⟩
      refine ⟨w₁ * w₂, by rw [Subgroup.coe_mul, map_mul, hw1, hw2], ?_⟩
      have hmul : (⟨φ (w₁ * w₂), ⟨w₁ * w₂, rfl⟩⟩ : K) =
          (⟨φ w₁, ⟨w₁, rfl⟩⟩ : K) * (⟨φ w₂, ⟨w₂, rfl⟩⟩ : K) := Subtype.ext (map_mul φ w₁ w₂)
      rw [hmul]
      exact Subgroup.mul_mem _ hc1 hc2
    · rintro _ _ ⟨w, hw, hc⟩
      refine ⟨w⁻¹, by rw [Subgroup.coe_inv, map_inv, hw], ?_⟩
      have hinv : (⟨φ w⁻¹, ⟨w⁻¹, rfl⟩⟩ : K) = (⟨φ w, ⟨w, rfl⟩⟩ : K)⁻¹ :=
        Subtype.ext (map_inv φ w)
      rw [hinv]
      exact Subgroup.inv_mem _ hc
  -- Show `commutator K = ⊤` (every `φ g` lies in `commutator K`).
  have hperfect : commutator K = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, ⟨g, rfl⟩⟩ _
    obtain ⟨w, hw_mod, hw_comm⟩ := hlift_comm (modNHom m g.1)
    let h : H0 := g * w⁻¹
    have hh_mod_m : h.1 ∈ Gamma m := by
      change modNHom m (g.1 * w.1⁻¹) = 1
      rw [map_mul, map_inv, hw_mod, mul_inv_cancel]
    have hh_pow_m : h.1 ^ (2 ^ a) ∈ Gamma m := (Gamma m).pow_mem hh_mod_m (2 ^ a)
    have hh_pow_2a : h.1 ^ (2 ^ a) ∈ Gamma (2 ^ a) := h0_pow_two_pow_mem_gamma a h
    have hh_pow_M : h.1 ^ (2 ^ a) ∈ Gamma M := by
      rw [hM_eq]
      exact gamma_inter_of_coprime hcop2m hh_pow_2a hh_pow_m
    have hφh_pow2 : (φ h) ^ (2 ^ a) = 1 := by
      rw [← map_pow]
      exact hMker (h ^ (2 ^ a)) hh_pow_M
    obtain ⟨b, hφh_powl⟩ := hP (φ h)
    have hcop_ord : Nat.Coprime (2 ^ a) (ℓ ^ b) :=
      ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr fun hdvd =>
        hℓ2 ((hℓ.eq_one_or_self_of_dvd 2 hdvd).resolve_left (by decide)).symm).pow a b
    have hord_dvd1 : orderOf (φ h) ∣ 2 ^ a := orderOf_dvd_of_pow_eq_one hφh_pow2
    have hord_dvd2 : orderOf (φ h) ∣ ℓ ^ b := orderOf_dvd_of_pow_eq_one hφh_powl
    have hord1 : orderOf (φ h) = 1 := Nat.eq_one_of_dvd_coprimes hcop_ord hord_dvd1 hord_dvd2
    have hφh1 : φ h = 1 := orderOf_eq_one_iff.mp hord1
    have hφg_eq : φ g = φ w := by
      have : φ g * (φ w)⁻¹ = 1 := by simpa [h] using hφh1
      exact mul_inv_eq_one.mp this
    have hkeq : (⟨φ g, ⟨g, rfl⟩⟩ : K) = ⟨φ w, ⟨w, rfl⟩⟩ := Subtype.ext hφg_eq
    rw [hkeq]
    exact hw_comm
  -- A solvable group with `commutator K = ⊤` is trivial.
  have hK_bot : (⊤ : Subgroup K) = ⊥ := by
    have : Finite K := inferInstance
    have hlt := (Group.isSolvable_iff_commutator_lt.mp ‹Group.IsSolvable K›) (⊤ : Subgroup K)
    by_contra hne
    have hlt' := hlt hne
    change commutator K < ⊤ at hlt'
    rw [hperfect] at hlt'
    exact lt_irrefl _ hlt'
  ext g
  have hgK : (⟨φ g, ⟨g, rfl⟩⟩ : K) ∈ (⊥ : Subgroup K) := by rw [← hK_bot]; trivial
  have h1 : (⟨φ g, ⟨g, rfl⟩⟩ : K) = 1 := Subgroup.mem_bot.mp hgK
  exact congrArg Subtype.val h1

/-! ### 2. Every abelian normal subgroup of `H₀` is trivial -/

/-- Every abelian normal subgroup of `H₀` is trivial. -/
theorem h0_no_nontrivial_abelian_normal_subgroup_proved
    (N : Subgroup H0) (hN : N.Normal) (hcomm : ∀ a b : N, a * b = b * a) :
    N = ⊥ := by
  rw [eq_bot_iff]
  intro g hgN
  let A : Matrix (Fin 3) (Fin 3) ℤ := g.1.1
  -- For every `i ≠ j` and `t ∈ {1, -1}`, `A` commutes with `u(t) A u(t)⁻¹`.
  have hconj_comm : ∀ (i j : Fin 3) (hij : i ≠ j) (t : ℤ),
      A * (Matrix.transvection i j (4 * t) * A * Matrix.transvection i j (-(4 * t))) =
      (Matrix.transvection i j (4 * t) * A * Matrix.transvection i j (-(4 * t))) * A := by
    intro i j hij t
    let u : H0 := ⟨slTransvection i j hij (4 * t), slTransvection_four_mem_h0 i j hij t⟩
    have hu_inv : (u⁻¹).1.1 = Matrix.transvection i j (-(4 * t)) := by
      have h1 : (slTransvection i j hij (4 * t))⁻¹ = slTransvection i j hij (-(4 * t)) := by
        apply inv_eq_of_mul_eq_one_right
        apply Subtype.ext
        change Matrix.transvection i j (4 * t) * Matrix.transvection i j (-(4 * t)) = 1
        rw [Matrix.transvection_mul_transvection_same i j hij]
        simp [Matrix.transvection]
      exact congrArg Subtype.val h1
    have hmem : u * g * u⁻¹ ∈ N := hN.conj_mem g hgN u
    have hc := congrArg (fun x : N => x.1.1.1) (hcomm ⟨g, hgN⟩ ⟨u * g * u⁻¹, hmem⟩)
    change A * (u.1.1 * A * (u⁻¹).1.1) = (u.1.1 * A * (u⁻¹).1.1) * A at hc
    rw [hu_inv] at hc
    exact hc
  -- Step 1: every off-diagonal entry `A j i` vanishes (add `t = 1` and `t = -1`).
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
      first | linear_combination hpos + hneg | linear_combination -(hpos + hneg)
  -- Step 2: diagonal entries are equal (`t = 1` on a diagonal matrix).
  have hdiag : ∀ i j : Fin 3, i ≠ j → A i i = A j j := by
    intro i j hij
    suffices h4 : (4 : ℤ) * (A i i - A j j) ^ 2 = 0 by
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h4).resolve_left (by decide)))
    have hpos := congrFun (congrFun (hconj_comm i j hij 1) i) j
    have h01 := hoff 0 1 (by decide)
    have h02 := hoff 0 2 (by decide)
    have h10 := hoff 1 0 (by decide)
    have h12 := hoff 1 2 (by decide)
    have h20 := hoff 2 0 (by decide)
    have h21 := hoff 2 1 (by decide)
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals
      simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transvection,
        Matrix.one_apply, Matrix.single_apply,
        h01, h02, h10, h12, h20, h21] at hpos
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      linear_combination -hpos
  -- Step 3: `A = d • I` with `det A = d^3 = 1` in `ℤ`, so `d = 1` and `g = 1`.
  have hd01 : A 0 0 = A 1 1 := hdiag 0 1 (by decide)
  have hd02 : A 0 0 = A 2 2 := hdiag 0 2 (by decide)
  have hdet : A.det = 1 := g.1.2
  rw [Matrix.det_fin_three, hoff 0 1 (by decide), hoff 0 2 (by decide),
    hoff 1 0 (by decide), hoff 1 2 (by decide), hoff 2 0 (by decide), hoff 2 1 (by decide),
    ← hd01, ← hd02] at hdet
  have hd3 : A 0 0 ^ 3 = 1 := by linear_combination hdet
  have hd_eq1 : A 0 0 = 1 := by nlinarith [sq_nonneg (A 0 0), sq_nonneg (A 0 0 - 1)]
  rw [Subgroup.mem_bot]
  apply Subtype.ext; apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A, hoff 0 1 (by decide), hoff 0 2 (by decide), hoff 1 0 (by decide),
      hoff 1 2 (by decide), hoff 2 0 (by decide), hoff 2 1 (by decide),
      ← hd01, ← hd02, hd_eq1]

/-! ### 3. Universal Coxeter groups contain no `ℤ²`, ruling out `UnitGen` extensions on `H₀` -/

section UniversalCoxeter

variable {ι : Type*} [DecidableEq ι]

/-- Reduced words in `*_{i : ι} C₂`: lists of `ι` with no adjacent equal letters. -/
private def IsRed : List ι → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a ≠ b ∧ IsRed (b :: t)

private lemma isRed_of_cons {a : ι} {t : List ι} (h : IsRed (a :: t)) : IsRed t := by
  cases t with
  | nil => trivial
  | cons b t' => exact h.2

private lemma isRed_append {l₁ l₂ : List ι} :
    IsRed (l₁ ++ l₂) ↔
      IsRed l₁ ∧ IsRed l₂ ∧ ∀ a ∈ l₁.getLast?, ∀ b ∈ l₂.head?, a ≠ b := by
  induction l₁ with
  | nil => simp [IsRed]
  | cons a t ih =>
    cases t with
    | nil =>
      cases l₂ with
      | nil => simp [IsRed]
      | cons b s => simp [IsRed, and_comm]
    | cons c t' =>
      change IsRed (a :: c :: (t' ++ l₂)) ↔ _
      rw [IsRed]
      have hih : IsRed (c :: (t' ++ l₂)) ↔
          IsRed (c :: t') ∧ IsRed l₂ ∧ ∀ x ∈ (c :: t').getLast?, ∀ y ∈ l₂.head?, x ≠ y := ih
      rw [hih]
      constructor
      · rintro ⟨hac, ht, hl₂, hlast⟩
        refine ⟨⟨hac, ht⟩, hl₂, ?_⟩
        intro x hx y hy
        simp only [List.getLast?_cons_cons] at hx
        exact hlast x hx y hy
      · rintro ⟨⟨hac, ht⟩, hl₂, hlast⟩
        refine ⟨hac, ht, hl₂, ?_⟩
        intro x hx y hy
        apply hlast x _ y hy
        simpa [List.getLast?_cons_cons] using hx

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

private def mulStep (i : ι) (w : RedWord ι) : RedWord ι :=
  match w with
  | ⟨[], _⟩ => ⟨[i], trivial⟩
  | ⟨a :: t, hw⟩ =>
    if h : i = a then
      ⟨t, isRed_of_cons hw⟩
    else
      ⟨i :: a :: t, ⟨h, hw⟩⟩

private lemma mulStep_involutive (i : ι) (w : RedWord ι) : mulStep i (mulStep i w) = w := by
  rcases w with ⟨l, hl⟩
  cases l with
  | nil => simp [mulStep]
  | cons a t =>
    by_cases h : i = a
    · subst h
      cases t with
      | nil => simp [mulStep]
      | cons b t' =>
        have hne : i ≠ b := hl.1
        simp [mulStep, hne]
    · simp [mulStep, h]

private def mulStepEquiv (i : ι) : Equiv.Perm (RedWord ι) where
  toFun := mulStep i
  invFun := mulStep i
  left_inv := mulStep_involutive i
  right_inv := mulStep_involutive i

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

private def mulStepHom (i : ι) : Multiplicative (ZMod 2) →* Equiv.Perm (RedWord ι) where
  toFun x := if x = 1 then 1 else mulStepEquiv i
  map_one' := by simp
  map_mul' a b := by
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective a
    obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective b
    have h10 : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
    have h11 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
      rw [← ofAdd_add]
      have : (1 : ZMod 2) + 1 = 0 := by decide
      rw [this, ofAdd_zero]
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
    · simp [ofAdd_zero]
    · simp [ofAdd_zero, h10]
    · simp [ofAdd_zero, h10]
    · simp only [h11, h10, ↓reduceIte]
      apply Equiv.ext
      intro w
      exact (mulStep_involutive i w).symm

private def redMulList (u : List ι) (v : RedWord ι) : RedWord ι :=
  u.foldr mulStep v

private lemma redMulList_append (u₁ u₂ : List ι) (v : RedWord ι) :
    redMulList (u₁ ++ u₂) v = redMulList u₁ (redMulList u₂ v) := by
  simp [redMulList, List.foldr_append]

private lemma redMulList_nil_right (w : RedWord ι) :
    redMulList w.1 ⟨[], trivial⟩ = w := by
  rcases w with ⟨l, hl⟩
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ht : IsRed t := isRed_of_cons hl
    have hstep : redMulList t ⟨[], trivial⟩ = ⟨t, ht⟩ := ih ht
    change mulStep a (redMulList t ⟨[], trivial⟩) = ⟨a :: t, hl⟩
    rw [hstep]
    cases t with
    | nil => rfl
    | cons b t' =>
      have hne : a ≠ b := hl.1
      simp [mulStep, hne]

private def coxeterToPerm :
    Monoid.CoprodI (fun _ : ι ↦ Multiplicative (ZMod 2)) →* Equiv.Perm (RedWord ι) :=
  Monoid.CoprodI.lift mulStepHom

private def coxeterToWord (x : Monoid.CoprodI (fun _ : ι ↦ Multiplicative (ZMod 2))) :
    RedWord ι :=
  coxeterToPerm x ⟨[], trivial⟩

private lemma coxeterToPerm_eq_redMulList
    (x : Monoid.CoprodI (fun _ : ι ↦ Multiplicative (ZMod 2))) (v : RedWord ι) :
    coxeterToPerm x v = redMulList (coxeterToWord x).1 v := by
  induction x using Monoid.CoprodI.induction_on generalizing v with
  | one => simp [coxeterToWord, redMulList]
  | of i a =>
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective a
    rcases zmod2_cases a with rfl | rfl
    · have h1 : (Monoid.CoprodI.of (M := fun _ : ι ↦ Multiplicative (ZMod 2)) (i := i)
          (Multiplicative.ofAdd (0 : ZMod 2))) = 1 := by
        rw [ofAdd_zero, map_one]
      rw [h1]; simp [coxeterToWord, redMulList]
    · have hact : ∀ w, coxeterToPerm
          (Monoid.CoprodI.of (M := fun _ : ι ↦ Multiplicative (ZMod 2)) (i := i)
            (Multiplicative.ofAdd (1 : ZMod 2))) w = mulStep i w := fun w => by
        simp [coxeterToPerm, mulStepHom, mulStepEquiv]
      rw [coxeterToWord, hact, hact]; rfl
  | mul x y ihx ihy =>
    have h1 : coxeterToWord (x * y) = redMulList (coxeterToWord x).1 (coxeterToWord y) := by
      rw [coxeterToWord, map_mul, Equiv.Perm.mul_apply]
      exact ihx (coxeterToWord y)
    have h2 : coxeterToPerm (x * y) v =
        redMulList (coxeterToWord x).1 (redMulList (coxeterToWord y).1 v) := by
      rw [map_mul, Equiv.Perm.mul_apply, ihy, ihx]
    -- Show `redMulList (redMulList u w).1 v = redMulList u (redMulList w.1 v)` by induction on `u`.
    have hassoc : ∀ (u : List ι) (w : RedWord ι),
        redMulList (redMulList u w).1 v = redMulList u (redMulList w.1 v) := by
      intro u
      induction u with
      | nil => intro w; rfl
      | cons a t ih =>
        intro w
        change redMulList (mulStep a (redMulList t w)).1 v =
          mulStep a (redMulList t (redMulList w.1 v))
        rw [← ih w]
        generalize redMulList t w = z
        rcases z with ⟨l, hl⟩
        cases l with
        | nil => simp [mulStep, redMulList]
        | cons b t' =>
          by_cases hab : a = b
          · subst hab
            have hm : mulStep a ⟨a :: t', hl⟩ = ⟨t', isRed_of_cons hl⟩ := by simp [mulStep]
            rw [hm]
            change redMulList t' v = mulStep a (mulStep a (redMulList t' v))
            exact (mulStep_involutive a (redMulList t' v)).symm
          · simp [mulStep, hab, redMulList]
    rw [h2, h1, hassoc]

private lemma coxeterToWord_mul
    (x y : Monoid.CoprodI (fun _ : ι ↦ Multiplicative (ZMod 2))) :
    coxeterToWord (x * y) = redMulList (coxeterToWord x).1 (coxeterToWord y) := by
  simpa [coxeterToWord, map_mul] using coxeterToPerm_eq_redMulList x (coxeterToWord y)

private lemma coxeterToWord_injective :
    Function.Injective (coxeterToWord (ι := ι)) := by
  let fromList : List ι → Monoid.CoprodI (fun _ : ι ↦ Multiplicative (ZMod 2)) :=
    List.foldr (fun i acc => Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd (1 : ZMod 2)) * acc) 1
  have hleft : ∀ x, fromList (coxeterToWord x).1 = x := by
    intro x
    induction x using Monoid.CoprodI.induction_on with
    | one => simp [coxeterToWord, fromList]
    | of i a =>
      obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective a
      rcases zmod2_cases a with rfl | rfl
      · have h1 : (Monoid.CoprodI.of (M := fun _ : ι ↦ Multiplicative (ZMod 2)) (i := i)
            (Multiplicative.ofAdd (0 : ZMod 2))) = 1 := by
          rw [ofAdd_zero, map_one]
        rw [h1]; simp [coxeterToWord, fromList]
      · have hact : coxeterToWord (Monoid.CoprodI.of (i := i)
            (Multiplicative.ofAdd (1 : ZMod 2))) = ⟨[i], trivial⟩ := by
          simp [coxeterToWord, coxeterToPerm, mulStepHom, mulStepEquiv, mulStep]
        rw [hact]; simp [fromList]
    | mul x y ihx ihy =>
      rw [coxeterToWord_mul]
      have hmul : ∀ (u : List ι) (w : RedWord ι),
          fromList (redMulList u w).1 = fromList u * fromList w.1 := by
        intro u
        induction u with
        | nil => intro w; simp [redMulList, fromList]
        | cons a t ih =>
          intro w
          change fromList (mulStep a (redMulList t w)).1 =
            (Monoid.CoprodI.of (i := a) (Multiplicative.ofAdd (1 : ZMod 2)) * fromList t) *
              fromList w.1
          rw [mul_assoc, ← ih w]
          generalize redMulList t w = z
          rcases z with ⟨l, hl⟩
          cases l with
          | nil => simp [mulStep, fromList]
          | cons b t' =>
            by_cases hab : a = b
            · subst hab
              have hsq : (Monoid.CoprodI.of (M := fun _ : ι ↦ Multiplicative (ZMod 2)) (i := a)
                    (Multiplicative.ofAdd (1 : ZMod 2))) *
                  (Monoid.CoprodI.of (M := fun _ : ι ↦ Multiplicative (ZMod 2)) (i := a)
                    (Multiplicative.ofAdd (1 : ZMod 2))) = 1 := by
                rw [← map_mul, ← ofAdd_add]
                have h11 : (1 : ZMod 2) + 1 = 0 := by decide
                rw [h11, ofAdd_zero, map_one]
              simp [mulStep, fromList, ← mul_assoc, hsq]
            · simp [mulStep, hab, fromList]
      rw [hmul, ihx, ihy]
  intro x y h
  rw [← hleft x, ← hleft y, h]

/-- Length of the longest common prefix of two lists. -/
private def commonPrefixLen : List ι → List ι → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: t₁, b :: t₂ => if a = b then 1 + commonPrefixLen t₁ t₂ else 0

private lemma commonPrefixLen_le_left (l₁ l₂ : List ι) : commonPrefixLen l₁ l₂ ≤ l₁.length := by
  induction l₁ generalizing l₂ with
  | nil => simp [commonPrefixLen]
  | cons a t₁ ih =>
    cases l₂ with
    | nil => simp [commonPrefixLen]
    | cons b t₂ =>
      simp only [commonPrefixLen, List.length_cons]
      split_ifs
      · have := ih t₂; omega
      · omega

private lemma commonPrefixLen_le_right (l₁ l₂ : List ι) : commonPrefixLen l₁ l₂ ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp [commonPrefixLen]
  | cons a t₁ ih =>
    cases l₂ with
    | nil => simp [commonPrefixLen]
    | cons b t₂ =>
      simp only [commonPrefixLen, List.length_cons]
      split_ifs
      · have := ih t₂; omega
      · omega

private lemma commonPrefixLen_take_right (l₁ l₂ : List ι) {n : ℕ} (hn : l₁.length ≤ n) :
    commonPrefixLen l₁ (l₂.take n) = commonPrefixLen l₁ l₂ := by
  induction l₁ generalizing l₂ n with
  | nil => simp [commonPrefixLen]
  | cons a t₁ ih =>
    cases l₂ with
    | nil => simp [commonPrefixLen]
    | cons b t₂ =>
      cases n with
      | zero => simp at hn
      | succ n' =>
        simp only [List.take_succ_cons, commonPrefixLen]
        split_ifs
        · congr 1
          exact ih t₂ (by simpa using hn)
        · rfl

private lemma take_commonPrefixLen_eq (l₁ l₂ : List ι) :
    l₁.take (commonPrefixLen l₁ l₂) = l₂.take (commonPrefixLen l₁ l₂) := by
  induction l₁ generalizing l₂ with
  | nil => simp [commonPrefixLen]
  | cons a t₁ ih =>
    cases l₂ with
    | nil => simp [commonPrefixLen]
    | cons b t₂ =>
      simp only [commonPrefixLen]
      split_ifs with h
      · subst h
        simp [Nat.add_comm 1, ih t₂]
      · simp

/-- Exact cancellation formula for `redMulList u.1 v`. -/
private lemma redMulList_eq_take_append_drop (u v : RedWord ι) :
    (redMulList u.1 v).1 =
      u.1.take (u.1.length - commonPrefixLen u.1.reverse v.1) ++
      v.1.drop (commonPrefixLen u.1.reverse v.1) := by
  rcases u with ⟨lu, hlu⟩
  rcases v with ⟨lv, hlv⟩
  induction lu using List.reverseRecOn generalizing lv with
  | nil => simp [redMulList, commonPrefixLen]
  | append_singleton u' a ih =>
    have hu' : IsRed u' := (isRed_append.mp hlu).1
    have hmul : redMulList (u' ++ [a]) ⟨lv, hlv⟩ = redMulList u' (mulStep a ⟨lv, hlv⟩) := by
      rw [redMulList_append]; rfl
    rw [hmul]
    cases lv with
    | nil =>
      have h1 : mulStep a ⟨[], trivial⟩ = ⟨[a], trivial⟩ := rfl
      rw [h1]
      have h2 : redMulList u' ⟨[a], trivial⟩ = ⟨u' ++ [a], hlu⟩ := by
        have := redMulList_nil_right ⟨u' ++ [a], hlu⟩
        simpa [redMulList_append, redMulList, mulStep] using this
      simp [h2, commonPrefixLen]
    | cons b t =>
      by_cases hab : a = b
      · subst hab
        have hstep : mulStep a ⟨a :: t, hlv⟩ = ⟨t, isRed_of_cons hlv⟩ := by
          simp [mulStep]
        rw [hstep, ih hu' t (isRed_of_cons hlv)]
        have hrev : (u' ++ [a]).reverse = a :: u'.reverse := by simp
        rw [hrev]
        simp only [commonPrefixLen, ↓reduceIte, List.length_append, List.length_singleton]
        have hsub : u'.length + 1 - (1 + commonPrefixLen u'.reverse t) =
            u'.length - commonPrefixLen u'.reverse t := by omega
        have htake : (u' ++ [a]).take (u'.length - commonPrefixLen u'.reverse t) =
            u'.take (u'.length - commonPrefixLen u'.reverse t) := by
          rw [List.take_append_of_le_length (Nat.sub_le _ _)]
        have hdrop : (a :: t).drop (1 + commonPrefixLen u'.reverse t) =
            t.drop (commonPrefixLen u'.reverse t) := by
          rw [Nat.add_comm 1, List.drop_succ_cons]
        rw [hsub, htake, hdrop]
      · have hrev : (u' ++ [a]).reverse = a :: u'.reverse := by simp
        have hcp0 : commonPrefixLen (u' ++ [a]).reverse (b :: t) = 0 := by
          rw [hrev]; simp [commonPrefixLen, hab]
        have hchain : IsRed ((u' ++ [a]) ++ (b :: t)) := by
          rw [isRed_append]
          refine ⟨hlu, hlv, ?_⟩
          intro x hx y hy
          simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a []),
            List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          rw [← hx, ← hy]
          exact hab
        have hres : redMulList (u' ++ [a]) ⟨b :: t, hlv⟩ = ⟨(u' ++ [a]) ++ (b :: t), hchain⟩ := by
          have := redMulList_nil_right ⟨(u' ++ [a]) ++ (b :: t), hchain⟩
          rw [redMulList_append, redMulList_nil_right ⟨b :: t, hlv⟩] at this
          exact this
        rw [← hmul, hres, hcp0]
        simp [List.take_of_length_le]

private lemma redMulList_length (u v : RedWord ι) :
    (redMulList u.1 v).1.length =
      u.1.length + v.1.length - 2 * commonPrefixLen u.1.reverse v.1 := by
  rw [redMulList_eq_take_append_drop]
  have h1 : commonPrefixLen u.1.reverse v.1 ≤ u.1.length := by
    simpa using commonPrefixLen_le_left u.1.reverse v.1
  have h2 : commonPrefixLen u.1.reverse v.1 ≤ v.1.length :=
    commonPrefixLen_le_right u.1.reverse v.1
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

/-- A reduced word is cyclically reduced if its first and last letters differ (and length ≥ 2). -/
private def IsCycRed (w : RedWord ι) : Prop :=
  2 ≤ w.1.length ∧ ∀ a b, w.1.head? = some a → w.1.getLast? = some b → a ≠ b

/-- Every element of `*_{i : ι} C₂` of order `> 2` is conjugate to a cyclically reduced element. -/
private lemma exists_conj_isCycRed
    (a : Monoid.CoprodI (fun _ : ι ↦ Multiplicative (ZMod 2)))
    (ha1 : a ≠ 1) (ha2 : a ^ 2 ≠ 1) :
    ∃ g : Monoid.CoprodI (fun _ : ι ↦ Multiplicative (ZMod 2)),
      IsCycRed (coxeterToWord (g * a * g⁻¹)) := by
  have aux : ∀ n : ℕ, ∀ x : Monoid.CoprodI (fun _ : ι ↦ Multiplicative (ZMod 2)),
      (coxeterToWord x).1.length ≤ n → x ≠ 1 → x ^ 2 ≠ 1 →
      ∃ g, IsCycRed (coxeterToWord (g * x * g⁻¹)) := by
    intro n
    induction n with
    | zero =>
      intro x hx hx1 _
      have hnil : (coxeterToWord x).1 = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hx)
      exfalso
      apply hx1
      apply coxeterToWord_injective
      apply Subtype.ext
      simpa [coxeterToWord] using hnil
    | succ n ih =>
      intro x hx hx1 hx2
      rcases hwx : coxeterToWord x with ⟨lx, hlx⟩
      cases lx with
      | nil =>
        exfalso; apply hx1; apply coxeterToWord_injective; apply Subtype.ext
        simpa [coxeterToWord] using congrArg Subtype.val hwx
      | cons i rest =>
        cases rest using List.reverseRecOn with
        | nil =>
          -- Length 1: `x = of i 1`, so `x^2 = 1`, contradiction!
          exfalso; apply hx2
          have hx_eq : x = Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd (1 : ZMod 2)) := by
            apply coxeterToWord_injective
            rw [hwx]
            apply Subtype.ext
            simp [coxeterToWord, coxeterToPerm, mulStepHom, mulStepEquiv, mulStep]
          rw [hx_eq, sq, ← map_mul, ← ofAdd_add]
          have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          rw [h11, ofAdd_zero, map_one]
        | append_singleton mid j =>
          by_cases hij : i = j
          · subst hij
            -- Conjugate by `s_i = of i 1`, shortening the length by 2.
            let s : Monoid.CoprodI (fun _ : ι ↦ Multiplicative (ZMod 2)) :=
              Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd (1 : ZMod 2))
            have hs_inv : s⁻¹ = s := by
              apply inv_eq_of_mul_eq_one_right
              simp only [s, ← map_mul, ← ofAdd_add]
              have h11 : (1 : ZMod 2) + 1 = 0 := by decide
              rw [h11, ofAdd_zero, map_one]
            have hws : coxeterToWord s = ⟨[i], trivial⟩ := by
              simp [s, coxeterToWord, coxeterToPerm, mulStepHom, mulStepEquiv, mulStep]
            have hconj_word : (coxeterToWord (s * x * s⁻¹)).1 = mid := by
              rw [hs_inv, coxeterToWord_mul, coxeterToWord_mul, hws, hwx]
              have hstep1 : redMulList [i] ⟨i :: (mid ++ [i]), hlx⟩ =
                  ⟨mid ++ [i], isRed_of_cons hlx⟩ := by
                simp [redMulList, mulStep]
              rw [hstep1, redMulList_append]
              have hstep2 : redMulList [i] ⟨[i], trivial⟩ = ⟨[], trivial⟩ := by
                simp [redMulList, mulStep]
              rw [hstep2]
              have hmid : IsRed mid := (isRed_append.mp (isRed_of_cons hlx)).1
              exact congrArg Subtype.val (redMulList_nil_right ⟨mid, hmid⟩)
            have hlen_mid : (coxeterToWord (s * x * s⁻¹)).1.length ≤ n := by
              rw [hconj_word]
              rw [hwx] at hx
              simp only [List.length_cons, List.length_append, List.length_singleton] at hx
              omega
            have hne1 : s * x * s⁻¹ ≠ 1 := by
              intro h; apply hx1; simpa [mul_assoc] using congrArg (fun z => s⁻¹ * z * s) h
            have hne2 : (s * x * s⁻¹) ^ 2 ≠ 1 := by
              intro h
              have : s * x ^ 2 * s⁻¹ = 1 := by simpa [conj_pow] using h
              apply hx2
              simpa [mul_assoc] using congrArg (fun z => s⁻¹ * z * s) this
            obtain ⟨g, hg⟩ := ih (s * x * s⁻¹) hlen_mid hne1 hne2
            refine ⟨g * s, ?_⟩
            simpa [mul_assoc] using hg
          · refine ⟨1, ?_⟩
            simp only [one_mul, inv_one, mul_one, hwx]
            refine ⟨by simp, ?_⟩
            intro a' b' ha' hb'
            simp only [List.head?_cons, Option.some.injEq] at ha'
            have hlast : (i :: (mid ++ [j])).getLast? = some j := by
              have : i :: (mid ++ [j]) = (i :: mid) ++ [j] := rfl
              rw [this, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil j []),
                List.getLast?_singleton]
            rw [hlast, Option.some.injEq] at hb'
            rw [← ha', ← hb']
            exact hij
  exact aux (coxeterToWord a).1.length a le_rfl ha1 ha2

/-- Positive powers of a cyclically reduced word undergo zero cancellation. -/
private lemma coxeterToWord_pow_of_isCycRed
    {a : Monoid.CoprodI (fun _ : ι ↦ Multiplicative (ZMod 2))}
    (ha : IsCycRed (coxeterToWord a)) (k : ℕ) :
    (coxeterToWord (a ^ k)).1 = (List.replicate k (coxeterToWord a).1).flatten := by
  induction k with
  | zero => simp [coxeterToWord]
  | succ k ih =>
    rw [pow_succ', coxeterToWord_mul, redMulList_eq_take_append_drop, ih]
    cases k with
    | zero =>
      have h0 : commonPrefixLen (coxeterToWord a).1.reverse [] = 0 := by
        cases (coxeterToWord a).1.reverse <;> rfl
      simp [h0]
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
            have hlast : (x :: xs).getLast? = some y := by
              rw [← List.head?_reverse, hrev]; rfl
            have hhead : (x :: xs).head? = some x := rfl
            have hne : x ≠ y := ha.2 x y (by simpa [hwa] using hhead) (by simpa [hwa] using hlast)
            simp [List.replicate_succ, List.flatten_cons, commonPrefixLen, hne.symm]
      rw [hcp0]
      simp [List.replicate_succ]

/-- No two commuting elements of `*_{i : ι} C₂` can generate a free abelian group `ℤ²`. -/
private lemma no_commuting_free_z2_in_coxeter
    (a b : Monoid.CoprodI (fun _ : ι ↦ Multiplicative (ZMod 2)))
    (hab : a * b = b * a)
    (hfree : ∀ p q : ℤ, a ^ p * b ^ q = 1 → p = 0 ∧ q = 0) : False := by
  have ha1 : a ≠ 1 := fun h => by
    have := (hfree 1 0 (by simp [h])).1; omega
  have ha2 : a ^ 2 ≠ 1 := fun h => by
    have := (hfree 2 0 (by simp [h])).1; omega
  obtain ⟨g, hcyc⟩ := exists_conj_isCycRed a ha1 ha2
  -- Replace `(a, b)` by their conjugates `(a₀, b₀)` so `a₀` is cyclically reduced.
  let a₀ := g * a * g⁻¹
  let b₀ := g * b * g⁻¹
  have hab₀ : a₀ * b₀ = b₀ * a₀ := by
    simp only [a₀, b₀]
    calc g * a * g⁻¹ * (g * b * g⁻¹) = g * (a * b) * g⁻¹ := by group
      _ = g * (b * a) * g⁻¹ := by rw [hab]
      _ = g * b * g⁻¹ * (g * a * g⁻¹) := by group
  have hfree₀ : ∀ p q : ℤ, a₀ ^ p * b₀ ^ q = 1 → p = 0 ∧ q = 0 := by
    intro p q hpq
    have hconj : g * (a ^ p * b ^ q) * g⁻¹ = 1 := by
      have ha_p : a₀ ^ p = g * a ^ p * g⁻¹ := conj_zpow
      have hb_q : b₀ ^ q = g * b ^ q * g⁻¹ := conj_zpow
      calc g * (a ^ p * b ^ q) * g⁻¹ = (g * a ^ p * g⁻¹) * (g * b ^ q * g⁻¹) := by group
        _ = a₀ ^ p * b₀ ^ q := by rw [← ha_p, ← hb_q]
        _ = 1 := hpq
    have h1 : a ^ p * b ^ q = 1 := by
      simpa [mul_assoc] using congrArg (fun z => g⁻¹ * z * g) hconj
    exact hfree p q h1
  let L := (coxeterToWord a₀).1.length
  have hL : 2 ≤ L := hcyc.1
  -- Prefix stability of `a₀ ^ k`: for `k₁ ≤ k₂`, `a₀ ^ k₁` is a prefix of `a₀ ^ k₂`.
  have hpow_len : ∀ k : ℕ, (coxeterToWord (a₀ ^ k)).1.length = k * L := by
    intro k
    rw [coxeterToWord_pow_of_isCycRed hcyc k, List.length_flatten, List.map_replicate,
      List.sum_replicate, smul_eq_mul]
  have hpow_take : ∀ {k₁ k₂ n : ℕ}, n ≤ k₁ * L → k₁ ≤ k₂ →
      (coxeterToWord (a₀ ^ k₁)).1.take n = (coxeterToWord (a₀ ^ k₂)).1.take n := by
    intro k₁ k₂ n hn hk
    rw [coxeterToWord_pow_of_isCycRed hcyc k₁, coxeterToWord_pow_of_isCycRed hcyc k₂]
    have hsplit : List.replicate k₂ (coxeterToWord a₀).1 =
        List.replicate k₁ (coxeterToWord a₀).1 ++ List.replicate (k₂ - k₁) (coxeterToWord a₀).1 := by
      rw [← List.replicate_add, Nat.add_sub_cancel' hk]
    rw [hsplit, List.flatten_append, List.take_append_of_le_length]
    rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
    exact hn
  -- Cancellation `cancel x k` stabilizes for `k * L ≥ |x|`.
  let cancel (x : Monoid.CoprodI (fun _ : ι ↦ Multiplicative (ZMod 2))) (k : ℕ) : ℕ :=
    commonPrefixLen (coxeterToWord x).1.reverse (coxeterToWord (a₀ ^ k)).1
  have hcancel_stable : ∀ x k₁ k₂,
      (coxeterToWord x).1.length ≤ k₁ * L → k₁ ≤ k₂ → cancel x k₁ = cancel x k₂ := by
    intro x k₁ k₂ hlen hk
    simp only [cancel]
    have hrlen : (coxeterToWord x).1.reverse.length = (coxeterToWord x).1.length := List.length_reverse
    rw [← commonPrefixLen_take_right _ _ (n := (coxeterToWord x).1.length) (by omega),
      ← commonPrefixLen_take_right _ (coxeterToWord (a₀ ^ k₂)).1 (n := (coxeterToWord x).1.length)
        (by omega), hpow_take hlen hk]
  -- Define the translation length `f(x) = |x| - 2 * cancel(x, |x| + 1)` on the centralizer of `a₀`.
  let f (x : Monoid.CoprodI (fun _ : ι ↦ Multiplicative (ZMod 2))) : ℤ :=
    ((coxeterToWord x).1.length : ℤ) - 2 * (cancel x ((coxeterToWord x).1.length + 1) : ℤ)
  have hf_eq : ∀ x k, (coxeterToWord x).1.length ≤ k * L →
      ((coxeterToWord (x * a₀ ^ k)).1.length : ℤ) = (k * L : ℤ) + f x := by
    intro x k hk
    have hlen : (coxeterToWord (x * a₀ ^ k)).1.length =
        (coxeterToWord x).1.length + k * L - 2 * cancel x k := by
      rw [coxeterToWord_mul, redMulList_length, hpow_len k]
    have hle1 : cancel x k ≤ (coxeterToWord x).1.length := by
      simpa [cancel] using commonPrefixLen_le_left (coxeterToWord x).1.reverse _
    have hle2 : cancel x k ≤ k * L := by
      rw [← hpow_len k]; exact commonPrefixLen_le_right _ _
    have hstab : cancel x k = cancel x ((coxeterToWord x).1.length + 1) := by
      by_cases hcmp : k ≤ (coxeterToWord x).1.length + 1
      · exact hcancel_stable x k _ hk hcmp
      · exact (hcancel_stable x ((coxeterToWord x).1.length + 1) k (by nlinarith) (by omega)).symm
    rw [hlen, hstab]
    have h2 : 2 * cancel x ((coxeterToWord x).1.length + 1) ≤
        (coxeterToWord x).1.length + k * L := by omega
    rw [Nat.cast_sub h2]
    dsimp only [f]
    push_cast; ring
  -- `f` is additive on elements commuting with `a₀`.
  have hf_mul : ∀ x y, x * a₀ = a₀ * x → y * a₀ = a₀ * y → f (x * y) = f x + f y := by
    intro x y hx hy
    let k := (coxeterToWord x).1.length + (coxeterToWord y).1.length +
      (coxeterToWord (x * y)).1.length + 1
    have hkx : (coxeterToWord x).1.length ≤ k * L :=
      (by dsimp [k]; omega : _ ≤ k).trans (Nat.le_mul_of_pos_right k (by omega))
    have hky : (coxeterToWord y).1.length ≤ k * L :=
      (by dsimp [k]; omega : _ ≤ k).trans (Nat.le_mul_of_pos_right k (by omega))
    have hkxy : (coxeterToWord (x * y)).1.length ≤ k * L :=
      (by dsimp [k]; omega : _ ≤ k).trans (Nat.le_mul_of_pos_right k (by omega))
    -- Since `y * a₀ ^ k = a₀ ^ k * y`, the first `|x|` letters of `y * a₀ ^ k` match `a₀ ^ k`.
    have hyk : y * a₀ ^ k = a₀ ^ k * y := (Commute.pow_right hy k)
    have hprefix : (coxeterToWord (y * a₀ ^ k)).1.take (coxeterToWord x).1.length =
        (coxeterToWord (a₀ ^ k)).1.take (coxeterToWord x).1.length := by
      rw [hyk, coxeterToWord_mul, redMulList_eq_take_append_drop]
      set c := commonPrefixLen (coxeterToWord (a₀ ^ k)).1.reverse (coxeterToWord y).1
      have hc_le : c ≤ (coxeterToWord y).1.length := commonPrefixLen_le_right _ _
      have hlen_pre : (coxeterToWord x).1.length ≤
          ((coxeterToWord (a₀ ^ k)).1.take ((coxeterToWord (a₀ ^ k)).1.length - c)).length := by
        rw [List.length_take, hpow_len k]
        have : (coxeterToWord x).1.length + (coxeterToWord y).1.length ≤ k * L :=
          (by dsimp [k]; omega : _ ≤ k).trans (Nat.le_mul_of_pos_right k (by omega))
        omega
      rw [List.take_append_of_le_length hlen_pre, List.take_take, Nat.min_eq_left]
      rw [hpow_len k]
      have : (coxeterToWord x).1.length + (coxeterToWord y).1.length ≤ k * L :=
        (by dsimp [k]; omega : _ ≤ k).trans (Nat.le_mul_of_pos_right k (by omega))
      omega
    have hcancel_eq : commonPrefixLen (coxeterToWord x).1.reverse (coxeterToWord (y * a₀ ^ k)).1 =
        cancel x k := by
      simp only [cancel]
      rw [← commonPrefixLen_take_right _ _ (n := (coxeterToWord x).1.length) (by simp),
        ← commonPrefixLen_take_right _ (coxeterToWord (a₀ ^ k)).1 (n := (coxeterToWord x).1.length)
          (by simp), hprefix]
    have hlen_assoc : (coxeterToWord (x * y * a₀ ^ k)).1.length =
        (coxeterToWord x).1.length + (coxeterToWord (y * a₀ ^ k)).1.length - 2 * cancel x k := by
      rw [mul_assoc, coxeterToWord_mul, redMulList_length, hcancel_eq]
    have h1 := hf_eq (x * y) k hkxy
    have h2 := hf_eq y k hky
    have h3 := hf_eq x k hkx
    have hcancel_le1 : cancel x k ≤ (coxeterToWord x).1.length := by
      simpa [cancel] using commonPrefixLen_le_left (coxeterToWord x).1.reverse _
    have hcancel_le2 : cancel x k ≤ (coxeterToWord (y * a₀ ^ k)).1.length := by
      rw [← hcancel_eq]; exact commonPrefixLen_le_right _ _
    have hstab_x : cancel x k = cancel x ((coxeterToWord x).1.length + 1) := by
      by_cases hcmp : k ≤ (coxeterToWord x).1.length + 1
      · exact hcancel_stable x k _ hkx hcmp
      · exact (hcancel_stable x ((coxeterToWord x).1.length + 1) k (by nlinarith) (by omega)).symm
    have hlen_z : ((coxeterToWord (x * y * a₀ ^ k)).1.length : ℤ) =
        ((coxeterToWord x).1.length : ℤ) + ((coxeterToWord (y * a₀ ^ k)).1.length : ℤ) -
          2 * (cancel x k : ℤ) := by omega
    rw [h1, h2, hstab_x] at hlen_z
    dsimp only [f] at hlen_z ⊢
    linarith
  -- `f x = 0` forces `x = 1` for `x` commuting with `a₀`.
  have hf_zero : ∀ x, x * a₀ = a₀ * x → f x = 0 → x = 1 := by
    intro x hx hfx
    let k := (coxeterToWord x).1.length + 1
    let c := cancel x k
    have hlen2c : (coxeterToWord x).1.length = 2 * c := by
      dsimp only [f, c, k] at hfx ⊢; omega
    by_cases hc0 : c = 0
    · apply coxeterToWord_injective; apply Subtype.ext
      have hlen0 : (coxeterToWord x).1.length = 0 := by omega
      simpa [coxeterToWord] using List.eq_nil_of_length_eq_zero hlen0
    · exfalso
      have hc_pos : 1 ≤ c := by omega
      have hxk : x * a₀ ^ k = a₀ ^ k * x := Commute.pow_right hx k
      have hword_eq := congrArg (fun z => (coxeterToWord z).1) hxk
      rw [coxeterToWord_mul, coxeterToWord_mul, redMulList_eq_take_append_drop,
        redMulList_eq_take_append_drop] at hword_eq
      set cR := commonPrefixLen (coxeterToWord (a₀ ^ k)).1.reverse (coxeterToWord x).1
      -- Compare lengths to get `cR = c`.
      have hlen_eq := congrArg List.length hword_eq
      simp only [List.length_append, List.length_take, List.length_drop, hpow_len k] at hlen_eq
      have hc_def : commonPrefixLen (coxeterToWord x).1.reverse (coxeterToWord (a₀ ^ k)).1 = c :=
        rfl
      rw [hc_def] at hlen_eq
      have hc_le : c ≤ (coxeterToWord x).1.length := by omega
      have hcR_le : cR ≤ (coxeterToWord x).1.length := commonPrefixLen_le_right _ _
      have hkL_ge : (coxeterToWord x).1.length ≤ k * L :=
        (by dsimp [k]; omega : _ ≤ k).trans (Nat.le_mul_of_pos_right k (by omega))
      have hc_eq_cR : c = cR := by omega
      -- Compare the first `c` elements: `x.take c = (a₀^k).take c`.
      have htake_c := congrArg (List.take c) hword_eq
      have htakeL : ((coxeterToWord x).1.take ((coxeterToWord x).1.length - c) ++
          (coxeterToWord (a₀ ^ k)).1.drop c).take c = (coxeterToWord x).1.take c := by
        rw [List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take,
          Nat.min_eq_left (by omega)]
      have htakeR : ((coxeterToWord (a₀ ^ k)).1.take ((coxeterToWord (a₀ ^ k)).1.length - cR) ++
          (coxeterToWord x).1.drop cR).take c = (coxeterToWord (a₀ ^ k)).1.take c := by
        rw [List.take_append_of_le_length (by rw [List.length_take, hpow_len k]; omega),
          List.take_take, Nat.min_eq_left (by rw [hpow_len k]; omega)]
      rw [htakeL, htakeR] at htake_c
      -- Also `x.reverse.take c = (a₀^k).take c` by definition of `c = cancel x k`.
      have hrev_c : (coxeterToWord x).1.reverse.take c = (coxeterToWord (a₀ ^ k)).1.take c :=
        take_commonPrefixLen_eq _ _
      have heq_takes : (coxeterToWord x).1.take c = (coxeterToWord x).1.reverse.take c :=
        htake_c.trans hrev_c.symm
      -- Evaluate index `c - 1` of both sides: `x[c - 1] = x.reverse[c - 1] = x[2c - 1 - (c - 1)] = x[c]`.
      have hidx : (coxeterToWord x).1[c - 1]'(by omega) = (coxeterToWord x).1[c]'(by omega) := by
        have hL1 : ((coxeterToWord x).1.take c)[c - 1]'(by rw [List.length_take]; omega) =
            (coxeterToWord x).1[c - 1]'(by omega) := List.getElem_take
        have hR1 : ((coxeterToWord x).1.reverse.take c)[c - 1]'(by rw [List.length_take, List.length_reverse]; omega) =
            (coxeterToWord x).1.reverse[c - 1]'(by rw [List.length_reverse]; omega) := List.getElem_take
        have hR2 : (coxeterToWord x).1.reverse[c - 1]'(by rw [List.length_reverse]; omega) =
            (coxeterToWord x).1[c]'(by omega) := by
          rw [List.getElem_reverse]
          congr 1
          omega
        rw [← hL1, ← hR2, ← hR1]
        simp [heq_takes]
      have hchain := isRed_getElem (coxeterToWord x).2 (i := c - 1) (by omega)
      have hsub1 : c - 1 + 1 = c := by omega
      simp only [hsub1] at hchain
      exact hchain hidx
  -- Combine into a nontrivial relation `a₀ ^ (f b₀) * b₀ ^ (- f a₀) = 1`.
  have hf_one : f 1 = 0 := by simp [f, cancel, coxeterToWord, commonPrefixLen]
  have hf_inv : ∀ x, x * a₀ = a₀ * x → f x⁻¹ = -f x := by
    intro x hx
    have hxi : x⁻¹ * a₀ = a₀ * x⁻¹ := by
      calc x⁻¹ * a₀ = x⁻¹ * (a₀ * x) * x⁻¹ := by group
        _ = x⁻¹ * (x * a₀) * x⁻¹ := by rw [← hx]
        _ = a₀ * x⁻¹ := by group
    have h0 := hf_mul x x⁻¹ hx hxi
    rw [mul_inv_cancel, hf_one] at h0
    linarith
  have hf_zpow : ∀ x (n : ℤ), x * a₀ = a₀ * x → f (x ^ n) = n * f x := by
    intro x n hx
    have hnat : ∀ k : ℕ, f (x ^ k) = (k : ℤ) * f x := by
      intro k
      induction k with
      | zero => simp [hf_one]
      | succ k ih =>
        rw [pow_succ, hf_mul (x ^ k) x (Commute.pow_left hx k) hx, ih]
        push_cast; ring
    cases n with
    | ofNat k => simpa using hnat k
    | negSucc k =>
      rw [zpow_negSucc, hf_inv (x ^ (k + 1)) (Commute.pow_left hx (k + 1)), hnat (k + 1),
        Int.negSucc_eq]
      push_cast; ring
  let p : ℤ := f b₀
  let q : ℤ := -f a₀
  have hrel_f : f (a₀ ^ p * b₀ ^ q) = 0 := by
    have hap : a₀ ^ p * a₀ = a₀ * a₀ ^ p := Commute.zpow_left rfl p
    have hbq : b₀ ^ q * a₀ = a₀ * b₀ ^ q := Commute.zpow_left hab₀.symm q
    rw [hf_mul _ _ hap hbq, hf_zpow a₀ p rfl, hf_zpow b₀ q hab₀.symm]
    dsimp only [p, q]
    ring
  have hrel_comm : (a₀ ^ p * b₀ ^ q) * a₀ = a₀ * (a₀ ^ p * b₀ ^ q) :=
    Commute.mul_left (Commute.zpow_left rfl p) (Commute.zpow_left hab₀.symm q)
  have hrel_1 : a₀ ^ p * b₀ ^ q = 1 := hf_zero _ hrel_comm hrel_f
  have hq0 : q = 0 := (hfree₀ p q hrel_1).2
  have hfa0 : f a₀ = 0 := by dsimp only [q] at hq0; omega
  have ha0_1 : a₀ = 1 := hf_zero a₀ rfl hfa0
  have ha1' : a = 1 := by
    simpa [a₀, mul_assoc] using congrArg (fun z => g⁻¹ * z * g) ha0_1
  exact ha1 ha1'

end UniversalCoxeter

/-- `H₀` admits no extension `1 → ℤⁿ → H₀ → *_{i : ι} C₂ → 1`. -/
theorem h0_no_universalCoxeter_extension_proved
    (ι : Type*) (n : ℕ)
    (π : H0 →* Monoid.CoprodI (fun _ : ι ↦ Multiplicative (ZMod 2))) :
    IsEmpty (π.ker ≃* Multiplicative (Fin n → ℤ)) := by
  classical
  refine ⟨fun e => ?_⟩
  have hcomm : ∀ a b : π.ker, a * b = b * a := by
    intro a b
    apply e.injective
    rw [map_mul, map_mul, mul_comm]
  have hker_bot : π.ker = ⊥ :=
    h0_no_nontrivial_abelian_normal_subgroup_proved π.ker π.normal_ker hcomm
  have hinj : Function.Injective π := (MonoidHom.ker_eq_bot_iff π).mp hker_bot
  -- Exhibit `ℤ² ≤ H₀` via `u = e_{20}(4)` and `v = e_{21}(4)`.
  let u : H0 := ⟨slTransvection 2 0 (by decide) (4 * 1), slTransvection_four_mem_h0 2 0 (by decide) 1⟩
  let v : H0 := ⟨slTransvection 2 1 (by decide) (4 * 1), slTransvection_four_mem_h0 2 1 (by decide) 1⟩
  have huv_mat : ∀ p q : ℤ,
      (u ^ p * v ^ q).1.1 = !![1, 0, 0; 0, 1, 0; 4 * p, 4 * q, 1] := by
    have hpow : ∀ (j : Fin 3) (h2j : (2 : Fin 3) ≠ j) (m : ℤ),
        (slTransvection 2 j h2j (4 : ℤ) ^ m).1 = Matrix.transvection 2 j (4 * m) := by
      intro j h2j m
      have hnat : ∀ k : ℕ, (slTransvection 2 j h2j (4 : ℤ) ^ k).1 =
          Matrix.transvection 2 j (4 * (k : ℤ)) := by
        intro k
        induction k with
        | zero => simp [Matrix.transvection]
        | succ k ih =>
          rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
          change Matrix.transvection 2 j (4 * (k : ℤ)) * Matrix.transvection 2 j 4 = _
          rw [Matrix.transvection_mul_transvection_same 2 j h2j]
          push_cast; ring_nf
      have hinv : ∀ c : ℤ, (slTransvection 2 j h2j c)⁻¹ = slTransvection 2 j h2j (-c) := by
        intro c
        apply inv_eq_of_mul_eq_one_right
        apply Subtype.ext
        change Matrix.transvection 2 j c * Matrix.transvection 2 j (-c) = 1
        rw [Matrix.transvection_mul_transvection_same 2 j h2j]
        simp [Matrix.transvection]
      cases m with
      | ofNat k => simpa using hnat k
      | negSucc k =>
        rw [zpow_negSucc]
        have h1 : slTransvection 2 j h2j (4 : ℤ) ^ (k + 1) =
            slTransvection 2 j h2j (4 * ((k + 1 : ℕ) : ℤ)) := Subtype.ext (hnat (k + 1))
        rw [h1, hinv]
        change Matrix.transvection 2 j (-(4 * ((k + 1 : ℕ) : ℤ))) =
          Matrix.transvection 2 j (4 * Int.negSucc k)
        apply congrArg (Matrix.transvection 2 j)
        rw [Int.negSucc_eq]; push_cast; ring
    intro p q
    have hu : (u ^ p).1.1 = Matrix.transvection 2 0 (4 * p) := by
      simpa [u] using hpow 0 (by decide) p
    have hv : (v ^ q).1.1 = Matrix.transvection 2 1 (4 * q) := by
      simpa [v] using hpow 1 (by decide) q
    change (u ^ p).1.1 * (v ^ q).1.1 = _
    rw [hu, hv]
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single]
  have huv_comm : u * v = v * u := by
    apply Subtype.ext; apply Subtype.ext
    change u.1.1 * v.1.1 = v.1.1 * u.1.1
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [u, v, slTransvection, Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.single_apply, Matrix.one_apply]
  have hfree : ∀ p q : ℤ, (π u) ^ p * (π v) ^ q = 1 → p = 0 ∧ q = 0 := by
    intro p q hpq
    have h1 : u ^ p * v ^ q = 1 := hinj (by simpa [map_mul, map_zpow] using hpq)
    have hm := congrArg (fun x : H0 => x.1.1) h1
    rw [huv_mat p q] at hm
    have h20 := congrFun (congrFun hm 2) 0
    have h21 := congrFun (congrFun hm 2) 1
    simp at h20 h21
    exact ⟨h20, h21⟩
  exact no_commuting_free_z2_in_coxeter (π u) (π v)
    (by rw [← map_mul, huv_comm, map_mul]) hfree

end H0Units
