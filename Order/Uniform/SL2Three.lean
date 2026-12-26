module

public import Order.Uniform.Statement
public import Order.Uniform.Hensel2D
public import Order.Uniform.Mod5Engine
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit `m = 9` Refutation of Craig-Linnell in `SL₂¹(ℤ₃)`

We prove `sl2PadicGamma1_three_not_uniqueProds` using the explicit length-9 word with exponents
`(2, 1, 1, 3, 3, 3, 3, 1, 1)` (palindromic form `a₀ = 1`, `mid = [1, 1, 3, 3, 3, 3, 1, 1]`).
Applying `palWord_wordMod5` directly over `ℤ[t, c]` yields
`W.imI ≡ 27 * (t + t * c) (mod 81)` and `W.imJ ≡ 27 * (2 + t^2) (mod 81)`.
Factoring out `27` and lifting `(t₀, c₀) = (1, 2)` via two-variable Hensel's lemma (`hensel_2d`)
produces exact generators `u, s ∈ SL₂¹(ℤ₃)` with `u ≠ 1`, `s ≠ 1`, and both cyclic relations,
to which the certified Two-Monoid Non-UP Theorem applies directly.
-/

@[expose] public section

namespace Collision.Uniform.Proof

open MvPolynomial

private abbrev Poly2 := MvPolynomial (Fin 2) ℤ

/-- Explicit `m = 9` palindromic middle exponents `[1, 1, 3, 3, 3, 3, 1, 1]`. -/
private def mid3 : List ℕ := [1, 1, 3, 3, 3, 3, 1, 1]

/-- Cleared-denominator `m = 9` palindrome over `MvPolynomial (Fin 2) ℤ`. -/
private noncomputable def palPoly3 : QuaternionAlgebra Poly2 1 0 (X 1) :=
  palWord (uTilde (1 : Poly2) (X 1) (C 3) (X 0)) (sTilde (1 : Poly2) (X 1) (C 3)) 1 mid3

/-- Exact congruence of `palPoly3` modulo `81` as bivariate polynomials, deduced directly from
`palWord_wordMod5` and the explicit state `accumState 1 0 0 0 0 mid3 = (17, 9, 81, 1045, -272)`. -/
private theorem palPoly3_mod81 :
    let φ := MvPolynomial.map (Int.castRingHom (ZMod 81))
    φ palPoly3.imI = φ (C 27 * (X 0 + X 0 * X 1)) ∧
    φ palPoly3.imJ = φ (C 27 * (C 2 + X 0 ^ 2)) := by
  intro φ
  have hmod5 := palWord_wordMod5 (C 3 : Poly2) (1 : Poly2) (X 1) (X 0) 1 mid3
  have hst : accumState 1 0 0 0 0 mid3 = (17, 9, 81, 1045, -272) := by decide
  rw [hst] at hmod5
  have h81_zero : φ (C (81 : ℤ)) = 0 := by
    dsimp [φ]; rw [map_C]
    have h0 : (Int.castRingHom (ZMod 81)) (81 : ℤ) = 0 := by decide
    rw [h0, map_zero]
  have hC3_5 : φ ((C (3 : ℤ) : Poly2) ^ 5) = 0 := by
    have : (C (3 : ℤ) : Poly2) ^ 5 = C 81 * C 3 := by rw [← map_pow, ← map_mul]; norm_num
    rw [this, map_mul, h81_zero, zero_mul]
  constructor
  · obtain ⟨u, hu⟩ := hmod5.himI
    have hdiff := congrArg φ hu
    rw [map_sub, map_mul, hC3_5, zero_mul, sub_eq_zero] at hdiff
    dsimp only [palPoly3]
    rw [hdiff]
    have hrem :
        (2 * ((17 + 1 : ℕ) : Poly2) * X 0 * C 3 +
          ((Nat.choose (2 * (17 + 1)) 3 : Poly2) * 1 * X 0 ^ 3 +
            2 * ((17 + 1 : ℕ) : Poly2) * (Nat.choose (2 * 9) 2 : Poly2) * X 1 * X 0 +
            16 * ((-272 : ℤ) : Poly2) * X 1 * X 0) * (C 3 : Poly2) ^ 3) -
        C 27 * (X 0 + X 0 * X 1) =
        C 81 * (C 1 * X 0 + C 2380 * X 0 ^ 3 + C 385 * X 0 * X 1) := by
      norm_num [Nat.choose, ← map_pow, ← map_mul, ← map_add, ← map_sub]
      ring
    have h0 := congrArg φ hrem
    rw [map_sub, map_mul φ (C 81), h81_zero, zero_mul] at h0
    exact sub_eq_zero.mp h0
  · obtain ⟨v, hv⟩ := hmod5.himJ
    have hdiff := congrArg φ hv
    rw [map_sub, map_mul, hC3_5, zero_mul, sub_eq_zero] at hdiff
    dsimp only [palPoly3]
    rw [hdiff]
    have hrem :
        (2 * (9 : Poly2) * C 3 +
          (1 * X 0 ^ 2 * (16 * (1045 : Poly2) - 16 * ((17 + 1 : ℕ) : Poly2) * (81 : Poly2) +
              4 * (9 : Poly2) * ((17 + 1 : ℕ) : Poly2) ^ 2 -
              2 * (9 : Poly2) * ((17 + 1 : ℕ) : Poly2)) +
            X 1 * (Nat.choose (2 * 9) 3 : Poly2)) *
            (C 3 : Poly2) ^ 3) -
        C 27 * (C 2 + X 0 ^ 2) =
        C 81 * (C 1577 * X 0 ^ 2 + C 272 * X 1) := by
      norm_num [Nat.choose, ← map_pow, ← map_mul, ← map_add, ← map_sub]
      ring
    have h0 := congrArg φ hrem
    rw [map_sub, map_mul φ (C 81), h81_zero, zero_mul] at h0
    exact sub_eq_zero.mp h0

private lemma zmod3_f2 : (2 : ZMod 3) + 1 ^ 2 = 0 := by decide

private lemma zmod3_neg_two_ne_zero : (-2 : ZMod 3) ≠ 0 := by decide

/-- **Corollary 8b (`SL₂¹(ℤ₃)` fails `UniqueProds`).** Proved directly from the explicit `m = 9`
word `(2, 1, 1, 3, 3, 3, 3, 1, 1)` via two-variable Hensel lifting over `ℤ₃` and the certified
Two-Monoid Non-UP Theorem. -/
theorem sl2PadicGamma1_three_not_uniqueProds [Fact (Nat.Prime 3)] :
    ¬ UniqueProds (SLnPadicGammaK 2 3 1) := by
  have ⟨hI81, hJ81⟩ := palPoly3_mod81
  obtain ⟨Q₁, hQ₁_eq, hQ₁_mod3⟩ :=
    mvPoly_factor_and_mod (d := 3) (by omega) 3 1 palPoly3.imI (X 0 + X 0 * X 1)
      (by simpa using hI81)
  obtain ⟨Q₂, hQ₂_eq, hQ₂_mod3⟩ :=
    mvPoly_factor_and_mod (d := 3) (by omega) 3 1 palPoly3.imJ (C 2 + X 0 ^ 2)
      (by simpa using hJ81)
  rw [pow_one] at hQ₁_mod3 hQ₂_mod3
  let ι : ℤ →+* ℤ_[3] := Int.castRingHom ℤ_[3]
  let F₁ : MvPolynomial (Fin 2) ℤ_[3] := MvPolynomial.map ι Q₁
  let F₂ : MvPolynomial (Fin 2) ℤ_[3] := MvPolynomial.map ι Q₂
  have hcomp : (PadicInt.toZMod (p := 3)).comp ι = Int.castRingHom (ZMod 3) :=
    RingHom.ext_int _ _
  have hmod3_eval : ∀ (P : Poly2) (t c : ℤ_[3]),
      PadicInt.toZMod (eval2 (MvPolynomial.map ι P) t c) =
        eval2 (MvPolynomial.map (Int.castRingHom (ZMod 3)) P)
          (PadicInt.toZMod t) (PadicInt.toZMod c) := by
    intro P t c
    dsimp [eval2]
    rw [MvPolynomial.eval_map, MvPolynomial.hom_eval₂, hcomp]
    have hvec : (fun i ↦ PadicInt.toZMod (![t, c] i)) = ![PadicInt.toZMod t, PadicInt.toZMod c] := by
      funext i; fin_cases i <;> rfl
    rw [hvec, ← MvPolynomial.eval_map]
  have hF₁_0 : ((3 : ℕ) : ℤ_[3]) ^ 1 ∣ eval2 F₁ 1 2 := by
    rw [pow_one, ← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.not_isUnit_iff,
      padicInt_isUnit_iff_toZMod_ne_zero, not_not, hmod3_eval, hQ₁_mod3]
    simp only [map_add, map_mul, map_X, eval2_add, eval2_mul, eval2_X0, eval2_X1, map_one, map_ofNat]
    rfl
  have hF₂_0 : ((3 : ℕ) : ℤ_[3]) ^ 1 ∣ eval2 F₂ 1 2 := by
    rw [pow_one, ← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.not_isUnit_iff,
      padicInt_isUnit_iff_toZMod_ne_zero, not_not, hmod3_eval, hQ₂_mod3]
    simp only [map_add, map_pow, MvPolynomial.map_X, eval2_add, eval2_pow, eval2_C, eval2_X0,
      eval2_two, eq_intCast, Int.cast_ofNat, map_one, map_ofNat]
    exact zmod3_f2
  have hJ_unit : IsUnit (eval2 (jacobianDet F₁ F₂) 1 2) := by
    rw [padicInt_isUnit_iff_toZMod_ne_zero]
    simp only [jacobianDet, F₁, F₂, MvPolynomial.pderiv_map, eval2_sub, eval2_mul, map_sub,
      map_mul, hmod3_eval]
    simp only [← MvPolynomial.pderiv_map, hQ₁_mod3, hQ₂_mod3]
    simp only [map_add, map_mul, map_pow, MvPolynomial.map_C,
      MvPolynomial.map_X, eq_intCast, Int.cast_ofNat,
      pderiv_mul, pderiv_pow, pderiv_C, pderiv_two, pderiv_X_self,
      pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      eval2_add, eval2_mul, eval2_pow, eval2_C, eval2_X0, eval2_X1, eval2_zero, eval2_one,
      eval2_two, map_one, map_ofNat, Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 from rfl, pow_one]
    have hval :
        (1 + (1 * 2 + 1 * 0)) * (0 + 2 * 1 * 0) -
          (0 + (0 * 2 + 1 * 1)) * (0 + 2 * 1 * 1) = (-2 : ZMod 3) := by ring
    rw [hval]
    exact zmod3_neg_two_ne_zero
  obtain ⟨u₀, hu₀⟩ := hJ_unit
  obtain ⟨t, c, ht1, ht2, htdiff, _⟩ :=
    hensel_2d F₁ F₂ 1 2 0 1 (by omega) hF₁_0 hF₂_0 ⟨u₀, by simp [hu₀]⟩
  have ht_ne : t ≠ 0 := by
    intro h0
    rw [h0, zero_sub, pow_one, dvd_neg] at htdiff
    exact (PadicInt.not_isUnit_iff.mpr ((PadicInt.norm_lt_one_iff_dvd 1).mpr htdiff)) isUnit_one
  let ev : Poly2 →+* ℤ_[3] := MvPolynomial.eval₂Hom ι ![t, c]
  have hev_eq : ∀ P : Poly2, ev P = eval2 (MvPolynomial.map ι P) t c := by
    intro P
    simp [ev, eval2, MvPolynomial.eval_map]
  have ⟨hI_map, hJ_map⟩ := quatMap_palWord_imI_imJ ev
    (a := (1 : Poly2)) (c := X 1) (q := C 3) (t := X 0) (a' := (1 : ℤ_[3])) (c' := c)
    (q' := (3 : ℤ_[3])) (t' := t) (map_one ev) (by simp [ev, MvPolynomial.eval₂Hom_X'])
    (by simp [ev, ι]) (by simp [ev, MvPolynomial.eval₂Hom_X']) 1 mid3
  have hI_zero : (palWord (uTilde 1 c 3 t) (sTilde 1 c 3) 1 mid3).imI = 0 := by
    rw [← hI_map]
    change ev palPoly3.imI = 0
    rw [hQ₁_eq, map_mul, hev_eq Q₁, ht1, mul_zero]
  have hJ_zero : (palWord (uTilde 1 c 3 t) (sTilde 1 c 3) 1 mid3).imJ = 0 := by
    rw [← hJ_map]
    change ev palPoly3.imJ = 0
    rw [hQ₂_eq, map_mul, hev_eq Q₂, ht2, mul_zero]
  have hdu : IsUnit (1 - (3 : ℤ_[3]) ^ 2 * t ^ 2) := by
    have : (1 : ℤ_[3]) - 3 ^ 2 * t ^ 2 = 1 + (3 : ℤ_[3]) ^ 2 * (-t ^ 2) := by ring
    rw [this]
    exact padicInt_isUnit_one_add_pow (by omega) _
  have hds : IsUnit (1 - c * (3 : ℤ_[3]) ^ 2) := by
    have : (1 : ℤ_[3]) - c * 3 ^ 2 = 1 + (3 : ℤ_[3]) ^ 2 * (-c) := by ring
    rw [this]
    exact padicInt_isUnit_one_add_pow (by omega) _
  obtain ⟨u, s, hH⟩ := exists_twoGen_sl2_not_uniqueProds_of_palWord (p := 3) (k := 1)
    (Or.inl ⟨by omega, le_rfl⟩) 3 t c
    (by rw [pow_one]; exact dvd_mul_left 3 2)
    (by norm_num)
    ht_ne hdu hds
    (by rw [pow_one]; exact dvd_pow_self 3 (by omega))
    1 le_rfl mid3 (by intro g hg; simp [mid3] at hg; omega) (by decide) hI_zero hJ_zero
  exact not_uniqueProds_of_injective (Subgroup.subtype _) Subtype.val_injective hH

end Collision.Uniform.Proof
end
