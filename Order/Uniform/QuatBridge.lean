module

public import Order.Uniform.Statement
public import Order.Uniform.QuaternionCayley
import Mathlib.Tactic.Ring

/-!
# Quaternion Embedding and Non-UP Bridge for `SL₁^{2k}(𝒪_{D_p})` and `SL₁^k(Λ₂)`

We define the ring homomorphism
`quatEmbed a c₀ x y : QuaternionAlgebra R a 0 (c₀ * (x^2 - a * y^2)) →+* QuaternionAlgebra R a 0 c₀`
sending `i ↦ i` and `j ↦ x j + y k`, and prove the general bridge reducing a vanishing Cayley
palindrome to `¬ UniqueProds (SL1QuatPadicGammaK p k a c₀)`.

Specializing `(c₀, y) = (p, y)` yields the odd-`p` division quaternion family `D_p = (a, p / ℚ_p)`,
and specializing `(a, c₀, y) = (-1, -1, 0)` yields the `2`-adic Hamilton quaternion family
`D₂ = (-1, -1 / ℚ₂)`.
-/

@[expose] public section

namespace Collision.Uniform

section QuatEmbed

variable {R : Type*} [CommRing R]

/-- Ring homomorphism `QuaternionAlgebra R a 0 (c₀ * (x² - a y²)) →+* QuaternionAlgebra R a 0 c₀`
sending `i ↦ i` and `j ↦ x j + y k`. -/
def quatEmbed (a c₀ x y : R) :
    QuaternionAlgebra R a 0 (c₀ * (x ^ 2 - a * y ^ 2)) →+* QuaternionAlgebra R a 0 c₀ where
  toFun q := ⟨q.re, q.imI, x * q.imJ + a * y * q.imK, y * q.imJ + x * q.imK⟩
  map_one' := by ext <;> simp
  map_mul' p q := by ext <;> simp <;> ring
  map_zero' := by ext <;> simp
  map_add' p q := by ext <;> simp <;> ring

theorem quatEmbed_star (a c₀ x y : R)
    (q : QuaternionAlgebra R a 0 (c₀ * (x ^ 2 - a * y ^ 2))) :
    quatEmbed a c₀ x y (star q) = star (quatEmbed a c₀ x y q) := by
  ext <;> simp [quatEmbed] <;> ring

end QuatEmbed

section QuatPadicBridge

variable {p : ℕ} [Fact p.Prime]

/-- Master bridge for `SL1QuatPadicGammaK p k a c₀`: given a palindromic word `a₀, mid`
(all entries `≥ 1`), parameters `q, t, x, y ∈ ℤ_[p]` with `c = c₀ * (x² - a y²)` such that
`2 * q * t ≠ 0`, `2 * q ≠ 0`, `x² - a y² ≠ 0`, `p ^ k ∣ 2 * q`, `p ^ k ∣ q ^ 2`, and the
cleared-denominator palindrome vanishes on `imI` and `imJ`, `SL1QuatPadicGammaK p k a c₀` fails
`UniqueProds`. -/
theorem sl1Quat_not_uniqueProds_of_palWord {k : ℕ}
    (hpk : (p ≠ 2 ∧ 1 ≤ k) ∨ (p = 2 ∧ 2 ≤ k))
    (a c₀ q t x y : ℤ_[p])
    (hq_dvd : (p : ℤ_[p]) ^ k ∣ (2 * q))
    (hq_ne : (2 : ℤ_[p]) * q ≠ 0)
    (ht_ne : t ≠ 0)
    (hxy_ne : x ^ 2 - a * y ^ 2 ≠ 0)
    (hdu_unit : IsUnit (1 - a * q ^ 2 * t ^ 2))
    (hds_unit : IsUnit (1 - c₀ * (x ^ 2 - a * y ^ 2) * q ^ 2))
    (hq2_dvd : (p : ℤ_[p]) ^ k ∣ q ^ 2)
    (a₀ : ℕ) (ha₀ : 1 ≤ a₀)
    (mid : List ℕ) (hmid_ge : ∀ g ∈ mid, 1 ≤ g) (hpal : mid.reverse = mid)
    (hI : (palWord (uTilde a (c₀ * (x ^ 2 - a * y ^ 2)) q t)
      (sTilde a (c₀ * (x ^ 2 - a * y ^ 2)) q) a₀ mid).imI = 0)
    (hJ : (palWord (uTilde a (c₀ * (x ^ 2 - a * y ^ 2)) q t)
      (sTilde a (c₀ * (x ^ 2 - a * y ^ 2)) q) a₀ mid).imJ = 0) :
    ¬ UniqueProds (SL1QuatPadicGammaK p k a c₀) := by
  let c : ℤ_[p] := c₀ * (x ^ 2 - a * y ^ 2)
  obtain ⟨du0, hdu0⟩ := hdu_unit
  obtain ⟨ds0, hds0⟩ := hds_unit
  let du : ℤ_[p]ˣ := du0⁻¹
  let ds : ℤ_[p]ˣ := ds0⁻¹
  have hdu : (du : ℤ_[p]) * (1 - a * q ^ 2 * t ^ 2) = 1 := by
    rw [← hdu0]; exact Units.inv_mul du0
  have hds : (ds : ℤ_[p]) * (1 - c * q ^ 2) = 1 := by
    rw [← hds0]; exact Units.inv_mul ds0
  let uQ := uCayleyUnit a c q t du hdu
  let sQ := sCayleyUnit a c q ds hds
  have htoZ : ∀ z : ℤ_[p], (p : ℤ_[p]) ^ k ∣ z → PadicInt.toZModPow k z = 0 := fun z hz ↦ by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    exact hz
  have hdu_mod : PadicInt.toZModPow k (du : ℤ_[p]) = 1 := by
    have h1 := congrArg (PadicInt.toZModPow k) hdu
    have hdvd : (p : ℤ_[p]) ^ k ∣ a * q ^ 2 * t ^ 2 := by
      rw [mul_assoc]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hq2_dvd _) _
    simp only [map_mul, map_sub, map_one, htoZ _ hdvd, sub_zero, mul_one] at h1
    exact h1
  have hds_mod : PadicInt.toZModPow k (ds : ℤ_[p]) = 1 := by
    have h1 := congrArg (PadicInt.toZModPow k) hds
    simp only [map_mul, map_sub, map_one, htoZ _ (dvd_mul_of_dvd_right hq2_dvd _),
      sub_zero, mul_one] at h1
    exact h1
  have huQ_mod : PadicInt.toZModPow k uQ.val.re = 1 ∧
      PadicInt.toZModPow k uQ.val.imI = 0 ∧
      PadicInt.toZModPow k uQ.val.imJ = 0 ∧
      PadicInt.toZModPow k uQ.val.imK = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change PadicInt.toZModPow k ((du : ℤ_[p]) * (1 + a * q ^ 2 * t ^ 2)) = 1
      have hdvd : (p : ℤ_[p]) ^ k ∣ a * q ^ 2 * t ^ 2 := by
        rw [mul_assoc]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hq2_dvd _) _
      simp [hdu_mod, htoZ _ hdvd]
    · change PadicInt.toZModPow k ((du : ℤ_[p]) * (2 * q * t)) = 0
      rw [map_mul, htoZ _ (dvd_mul_of_dvd_left hq_dvd _), mul_zero]
    · change PadicInt.toZModPow k ((du : ℤ_[p]) * 0) = 0; simp
    · change PadicInt.toZModPow k ((du : ℤ_[p]) * 0) = 0; simp
  have hsQ_mod : PadicInt.toZModPow k sQ.val.re = 1 ∧
      PadicInt.toZModPow k sQ.val.imI = 0 ∧
      PadicInt.toZModPow k sQ.val.imJ = 0 ∧
      PadicInt.toZModPow k sQ.val.imK = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change PadicInt.toZModPow k ((ds : ℤ_[p]) * (1 + c * q ^ 2)) = 1
      simp [hds_mod, htoZ _ (dvd_mul_of_dvd_right hq2_dvd _)]
    · change PadicInt.toZModPow k ((ds : ℤ_[p]) * 0) = 0; simp
    · change PadicInt.toZModPow k ((ds : ℤ_[p]) * (2 * q)) = 0
      rw [map_mul, htoZ _ hq_dvd, mul_zero]
    · change PadicInt.toZModPow k ((ds : ℤ_[p]) * 0) = 0; simp
  have huN : uQ.val * star uQ.val = 1 := uCayleyUnit_mul_star a c q t du hdu
  have hsN : sQ.val * star sQ.val = 1 := sCayleyUnit_mul_star a c q ds hds
  -- Show `palWord uQ sQ a₀ mid = 1`.
  have hpal_Q : palWord uQ sQ a₀ mid = 1 := by
    apply Units.ext
    have hval : (palWord uQ sQ a₀ mid).val = palWord uQ.val sQ.val a₀ mid :=
      map_palWord (Units.coeHom _) uQ sQ a₀ mid
    rw [hval, Units.val_one]
    have hsmul : palWord uQ.val sQ.val a₀ mid =
        ((du : ℤ_[p]) ^ (2 * a₀ + mid.sum) * (ds : ℤ_[p]) ^ (mid.length + 1)) •
          palWord (uTilde a c q t) (sTilde a c q) a₀ mid :=
      palWord_smul (du : ℤ_[p]) (ds : ℤ_[p]) (uTilde a c q t) (sTilde a c q) a₀ mid
    have hK_tilde : (palWord (uTilde a c q t) (sTilde a c q) a₀ mid).imK = 0 := by
      have h2 := two_mul_palWord_imK_eq_zero (u := uTilde a c q t) (s := sTilde a c q)
        rfl rfl a₀ mid hpal
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have hnorm : (palWord uQ.val sQ.val a₀ mid) * star (palWord uQ.val sQ.val a₀ mid) = 1 := by
      let N1 : Submonoid (QuaternionAlgebra ℤ_[p] a 0 c) :=
        { carrier := { z | z * star z = 1 }
          one_mem' := by simp
          mul_mem' := fun hx hy ↦ by
            change (_ * _) * star (_ * _) = 1
            rw [star_mul, mul_assoc, ← mul_assoc _ (star _), hy, one_mul, hx] }
      have hinnerN1 : ∀ l : List ℕ, innerWord uQ.val sQ.val l ∈ N1 := by
        intro l
        induction l with
        | nil => exact hsN
        | cons g rest ih => exact N1.mul_mem (N1.mul_mem hsN (N1.pow_mem huN g)) ih
      exact N1.mul_mem (N1.mul_mem (N1.pow_mem huN a₀) (hinnerN1 mid)) (N1.pow_mem huN a₀)
    have hmod_re : PadicInt.toZModPow k (palWord uQ.val sQ.val a₀ mid).re = 1 := by
      let φ := quatMap (PadicInt.toZModPow k) a c
      have hφu : φ uQ.val = 1 := by
        ext <;> simp [φ, quatMap, huQ_mod.1, huQ_mod.2.1, huQ_mod.2.2.1, huQ_mod.2.2.2]
      have hφs : φ sQ.val = 1 := by
        ext <;> simp [φ, quatMap, hsQ_mod.1, hsQ_mod.2.1, hsQ_mod.2.2.1, hsQ_mod.2.2.2]
      have hφpal : φ (palWord uQ.val sQ.val a₀ mid) = 1 := by
        change φ.toMonoidHom (palWord uQ.val sQ.val a₀ mid) = 1
        rw [map_palWord φ.toMonoidHom]
        change palWord (φ uQ.val) (φ sQ.val) a₀ mid = 1
        rw [hφu, hφs]
        have hinner1 : ∀ l : List ℕ,
            innerWord (1 : QuaternionAlgebra (ZMod (p ^ k))
              (PadicInt.toZModPow k a) 0 (PadicInt.toZModPow k c)) 1 l = 1 := by
          intro l; induction l with | nil => rfl | cons g rest ih => simp [innerWord, ih]
        simp [palWord, hinner1]
      exact congrArg QuaternionAlgebra.re hφpal
    refine quat_eq_one_of_scalar_norm_one hpk _ hnorm ?_ ?_ ?_ hmod_re
    · rw [hsmul]; simp only [QuaternionAlgebra.imI_smul, smul_eq_mul]
      dsimp only [c]; rw [hI, mul_zero]
    · rw [hsmul]; simp only [QuaternionAlgebra.imJ_smul, smul_eq_mul]
      dsimp only [c]; rw [hJ, mul_zero]
    · rw [hsmul]; simp [hK_tilde]
  -- Positive and negative cyclic relations in `(QuaternionAlgebra ℤ_[p] a 0 c)ˣ`.
  let ps : List ℕ := 2 * a₀ :: mid
  have hposQ : (ps.map fun e ↦ uQ ^ e * sQ).prod = 1 :=
    cyclic_prod_eq_one_of_palWord hpal_Q
  let τ : (QuaternionAlgebra ℤ_[p] a 0 c)ˣ →* (QuaternionAlgebra ℤ_[p] a 0 c)ˣ :=
    Units.map (quatTau a c).toMonoidHom
  have hτu : τ uQ = uQ⁻¹ := by
    apply Units.ext
    change quatTau a c uQ.val = uQ.inv
    simp only [uQ, uCayleyUnit]
    ext <;> simp [quatTau, uTilde]
  have hτs : τ sQ = sQ := by
    apply Units.ext
    change quatTau a c sQ.val = sQ.val
    simp only [sQ, sCayleyUnit]
    ext <;> simp [quatTau, sTilde]
  have hnegQ : (ps.map fun e ↦ uQ⁻¹ ^ e * sQ).prod = 1 := by
    have h1 := congrArg τ hposQ
    rw [map_one, map_list_prod, List.map_map] at h1
    have h2 : (τ ∘ fun e ↦ uQ ^ e * sQ) = fun e ↦ uQ⁻¹ ^ e * sQ := by
      funext e; simp [map_mul, map_pow, hτu, hτs]
    rwa [h2] at h1
  -- Push `(uQ, sQ)` into `SL1QuatPadicGammaK p k a c₀` via `quatEmbed a c₀ x y`.
  let emb : (QuaternionAlgebra ℤ_[p] a 0 c)ˣ →* (QuatOrderPadic p a c₀)ˣ :=
    Units.map (quatEmbed a c₀ x y).toMonoidHom
  have hmem : ∀ z : (QuaternionAlgebra ℤ_[p] a 0 c)ˣ, z.val * star z.val = 1 →
      PadicInt.toZModPow k z.val.re = 1 →
      PadicInt.toZModPow k z.val.imI = 0 →
      PadicInt.toZModPow k z.val.imJ = 0 →
      PadicInt.toZModPow k z.val.imK = 0 →
      emb z ∈ SL1QuatPadicGammaK p k a c₀ := by
    intro z hN hre' hI' hJ' hK'
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change quatEmbed a c₀ x y z.val * star (quatEmbed a c₀ x y z.val) = 1
      rw [← quatEmbed_star, ← map_mul, hN, map_one]
    · change PadicInt.toZModPow k z.val.re = 1; exact hre'
    · change PadicInt.toZModPow k z.val.imI = 0; exact hI'
    · change PadicInt.toZModPow k (x * z.val.imJ + a * y * z.val.imK) = 0
      simp [hJ', hK']
    · change PadicInt.toZModPow k (y * z.val.imJ + x * z.val.imK) = 0
      simp [hJ', hK']
  let uG : SL1QuatPadicGammaK p k a c₀ :=
    ⟨emb uQ, hmem uQ huN huQ_mod.1 huQ_mod.2.1 huQ_mod.2.2.1 huQ_mod.2.2.2⟩
  let sG : SL1QuatPadicGammaK p k a c₀ :=
    ⟨emb sQ, hmem sQ hsN hsQ_mod.1 hsQ_mod.2.1 hsQ_mod.2.2.1 hsQ_mod.2.2.2⟩
  have huG_ne : uG ≠ 1 := by
    intro h1
    have himI : (du : ℤ_[p]) * (2 * q * t) = 0 := by
      have h := congrArg (fun g : SL1QuatPadicGammaK p k a c₀ ↦ g.1.val.imI) h1
      simpa [uG, emb, quatEmbed, uQ, uCayleyUnit, uTilde] using h
    exact mul_ne_zero hq_ne ht_ne ((mul_eq_zero.mp himI).resolve_left du.ne_zero)
  have hsG_ne : sG ≠ 1 := by
    intro h1
    have himJ : x * ((ds : ℤ_[p]) * (2 * q)) = 0 := by
      have h := congrArg (fun g : SL1QuatPadicGammaK p k a c₀ ↦ g.1.val.imJ) h1
      simpa [sG, emb, quatEmbed, sQ, sCayleyUnit, sTilde] using h
    have himK : y * ((ds : ℤ_[p]) * (2 * q)) = 0 := by
      have h := congrArg (fun g : SL1QuatPadicGammaK p k a c₀ ↦ g.1.val.imK) h1
      simpa [sG, emb, quatEmbed, sQ, sCayleyUnit, sTilde] using h
    have hdsq_ne : (ds : ℤ_[p]) * (2 * q) ≠ 0 := mul_ne_zero ds.ne_zero hq_ne
    have hx0 : x = 0 := (mul_eq_zero.mp himJ).resolve_right hdsq_ne
    have hy0 : y = 0 := (mul_eq_zero.mp himK).resolve_right hdsq_ne
    apply hxy_ne
    simp [hx0, hy0]
  have hposG : (ps.map fun e ↦ uG ^ e * sG).prod = 1 := by
    apply Subtype.ext
    have h1 := congrArg emb hposQ
    rw [map_one, map_list_prod, List.map_map] at h1
    change (SL1QuatPadicGammaK p k a c₀).subtype (ps.map fun e ↦ uG ^ e * sG).prod = 1
    rw [map_list_prod, List.map_map]
    convert h1 using 2
    apply List.map_congr_left
    intro e _
    simp only [Function.comp_apply, map_mul, map_pow]
    rfl
  have hnegG : (ps.map fun e ↦ uG⁻¹ ^ e * sG).prod = 1 := by
    apply Subtype.ext
    have h1 := congrArg emb hnegQ
    rw [map_one, map_list_prod, List.map_map] at h1
    change (SL1QuatPadicGammaK p k a c₀).subtype (ps.map fun e ↦ uG⁻¹ ^ e * sG).prod = 1
    rw [map_list_prod, List.map_map]
    convert h1 using 2
    apply List.map_congr_left
    intro e _
    simp only [Function.comp_apply, map_mul, map_pow, map_inv]
    rfl
  refine HyperbolicUP.Proof.not_uniqueProds_of_twoMonoid huG_ne hsG_ne ps ps
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) ?_ ?_ hposG hnegG
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg'
    · omega
    · exact hmid_ge g hg'
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg'
    · omega
    · exact hmid_ge g hg'

end QuatPadicBridge

end Collision.Uniform
end
