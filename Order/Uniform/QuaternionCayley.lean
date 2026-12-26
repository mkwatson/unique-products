module

public import Order.Uniform.Statement
public import Order.Hyperbolic3.Criteria.TwoMonoid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Palindromic Cayley Words in Quaternion Algebras and Embeddings into `SL₂^k(ℤ_p)`

We build the algebraic machinery shared by all four `p`-adic congruence families:
1. The ring automorphism `quatTau` (`i ↦ -i, j ↦ j, k ↦ -k`) and ring anti-automorphism
   `quatSigma` (`i ↦ i, j ↦ j, k ↦ -k`) on `QuaternionAlgebra R a 0 c`.
2. Palindromic words `palWord u s a₀ mid` and the proof that `imK = 0` identically whenever
   `mid.reverse = mid`, together with the cyclic conjugation to `((2 * a₀ :: mid).map ...).prod`.
3. Cleared-denominator Cayley elements `uTilde`, `sTilde` and normalized norm-1 elements
   `uCayley`, `sCayley` in `QuaternionAlgebra ℤ_[p] a 0 c`.
4. The algebra embedding `quatToMat c : QuaternionAlgebra R 1 0 c →+* Matrix (Fin 2) (Fin 2) R`
   and the reduction from a vanishing Cayley palindrome to `¬ UniqueProds (Subgroup.closure {u, s})`
   inside `SLnPadicGammaK 2 p k`.
-/

@[expose] public section

namespace Collision.Uniform

section QuatSymmetries

variable {R : Type*} [CommRing R]

/-- Ring homomorphism `i ↦ -i, j ↦ j, k ↦ -k` on `QuaternionAlgebra R a 0 c` (conj. by `j`). -/
def quatTau (a c : R) : QuaternionAlgebra R a 0 c →+* QuaternionAlgebra R a 0 c where
  toFun x := ⟨x.re, -x.imI, x.imJ, -x.imK⟩
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext <;> simp <;> ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp <;> ring

/-- Anti-automorphism `i ↦ i, j ↦ j, k ↦ -k` on `QuaternionAlgebra R a 0 c`. -/
def quatSigma {a c : R} (x : QuaternionAlgebra R a 0 c) : QuaternionAlgebra R a 0 c :=
  ⟨x.re, x.imI, x.imJ, -x.imK⟩

@[simp]
theorem quatSigma_one {a c : R} : quatSigma (1 : QuaternionAlgebra R a 0 c) = 1 := by
  ext <;> simp [quatSigma]

theorem quatSigma_mul {a c : R} (x y : QuaternionAlgebra R a 0 c) :
    quatSigma (x * y) = quatSigma y * quatSigma x := by
  ext <;> simp [quatSigma] <;> ring

theorem quatSigma_pow {a c : R} (x : QuaternionAlgebra R a 0 c) (n : ℕ) :
    quatSigma (x ^ n) = (quatSigma x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, quatSigma_mul, ih, pow_succ']

/-- Inner alternating word `s * u^{g₁} * s * ... * u^{g_r} * s`. -/
def innerWord {M : Type*} [Monoid M] (u s : M) : List ℕ → M
  | [] => s
  | g :: rest => s * u ^ g * innerWord u s rest

theorem innerWord_eq_s_mul_prod {M : Type*} [Monoid M] (u s : M) (mid : List ℕ) :
    innerWord u s mid = s * (mid.map fun g ↦ u ^ g * s).prod := by
  induction mid with
  | nil => simp [innerWord]
  | cons g rest ih =>
    simp only [innerWord, List.map_cons, List.prod_cons, ih, mul_assoc]

theorem innerWord_append_singleton {M : Type*} [Monoid M] (u s : M) (l : List ℕ) (g : ℕ) :
    innerWord u s (l ++ [g]) = innerWord u s l * u ^ g * s := by
  induction l with
  | nil => simp [innerWord, mul_assoc]
  | cons a rest ih => simp [innerWord, ih, mul_assoc]

/-- Palindromic word `u^{a₀} * s * u^{g₁} * s * ... * u^{g_r} * s * u^{a₀}`. -/
def palWord {M : Type*} [Monoid M] (u s : M) (a₀ : ℕ) (mid : List ℕ) : M :=
  u ^ a₀ * innerWord u s mid * u ^ a₀

theorem quatSigma_innerWord {a c : R} {u s : QuaternionAlgebra R a 0 c}
    (hu : quatSigma u = u) (hs : quatSigma s = s) (mid : List ℕ) :
    quatSigma (innerWord u s mid) = innerWord u s mid.reverse := by
  induction mid with
  | nil => simp [innerWord, hs]
  | cons g rest ih =>
    simp only [innerWord, List.reverse_cons, innerWord_append_singleton]
    rw [quatSigma_mul, quatSigma_mul, ih, quatSigma_pow, hu, hs, mul_assoc]

theorem quatSigma_palWord {a c : R} {u s : QuaternionAlgebra R a 0 c}
    (hu : quatSigma u = u) (hs : quatSigma s = s) (a₀ : ℕ) (mid : List ℕ)
    (hpal : mid.reverse = mid) :
    quatSigma (palWord u s a₀ mid) = palWord u s a₀ mid := by
  simp only [palWord]
  rw [quatSigma_mul, quatSigma_mul, quatSigma_pow, hu, quatSigma_innerWord hu hs, hpal, mul_assoc]

/-- Any palindromic word in `u, s` with `u.imK = s.imK = 0` has `2 * imK = 0`. -/
theorem two_mul_palWord_imK_eq_zero {a c : R} {u s : QuaternionAlgebra R a 0 c}
    (hu : u.imK = 0) (hs : s.imK = 0) (a₀ : ℕ) (mid : List ℕ)
    (hpal : mid.reverse = mid) :
    2 * (palWord u s a₀ mid).imK = 0 := by
  have hsu : quatSigma u = u := by ext <;> simp [quatSigma, hu]
  have hss : quatSigma s = s := by ext <;> simp [quatSigma, hs]
  have hfix := congrArg QuaternionAlgebra.imK (quatSigma_palWord hsu hss a₀ mid hpal)
  simp only [quatSigma] at hfix
  linear_combination -hfix

/-- Scalar homogeneity of `innerWord`. -/
theorem innerWord_smul {a c : R} (du ds : R) (u s : QuaternionAlgebra R a 0 c)
    (mid : List ℕ) :
    innerWord (du • u) (ds • s) mid =
      (du ^ mid.sum * ds ^ (mid.length + 1)) • innerWord u s mid := by
  induction mid with
  | nil => simp [innerWord]
  | cons g rest ih =>
    simp only [innerWord, ih, List.sum_cons, List.length_cons, smul_pow, smul_mul_assoc,
      mul_smul_comm, smul_smul]
    congr 1
    rw [pow_add, pow_succ]
    ring

/-- Scalar homogeneity of `palWord`. -/
theorem palWord_smul {a c : R} (du ds : R) (u s : QuaternionAlgebra R a 0 c)
    (a₀ : ℕ) (mid : List ℕ) :
    palWord (du • u) (ds • s) a₀ mid =
      (du ^ (2 * a₀ + mid.sum) * ds ^ (mid.length + 1)) • palWord u s a₀ mid := by
  simp only [palWord, innerWord_smul, smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  rw [pow_add, two_mul, pow_add]
  ring

/-- Pushing `innerWord` and `palWord` along any `MonoidHom`. -/
theorem map_innerWord {M N : Type*} [Monoid M] [Monoid N] (f : M →* N)
    (u s : M) (mid : List ℕ) :
    f (innerWord u s mid) = innerWord (f u) (f s) mid := by
  induction mid with
  | nil => simp [innerWord]
  | cons g rest ih => simp [innerWord, map_mul, map_pow, ih]

theorem map_palWord {M N : Type*} [Monoid M] [Monoid N] (f : M →* N)
    (u s : M) (a₀ : ℕ) (mid : List ℕ) :
    f (palWord u s a₀ mid) = palWord (f u) (f s) a₀ mid := by
  simp [palWord, map_mul, map_pow, map_innerWord]

/-- If `palWord u s a₀ mid = 1` in a group (or for units), then the cyclic word
`((2 * a₀ :: mid).map fun e ↦ u ^ e * s).prod = 1`. -/
theorem cyclic_prod_eq_one_of_palWord {G : Type*} [Group G] {u s : G}
    {a₀ : ℕ} {mid : List ℕ} (hpal : palWord u s a₀ mid = 1) :
    ((2 * a₀ :: mid).map fun e ↦ u ^ e * s).prod = 1 := by
  simp only [List.map_cons, List.prod_cons, two_mul, pow_add, mul_assoc]
  rw [← innerWord_eq_s_mul_prod]
  have h1 : u ^ a₀ * (palWord u s a₀ mid) * (u ^ a₀)⁻¹ = 1 := by rw [hpal, mul_one, mul_inv_cancel]
  simpa [palWord, mul_assoc] using h1

end QuatSymmetries

section CayleyElements

variable {R : Type*} [CommRing R]

/-- Cleared-denominator Cayley element `ũ = (1 + a q² t²) + (2 q t) i`. -/
def uTilde (a c q t : R) : QuaternionAlgebra R a 0 c :=
  ⟨1 + a * q ^ 2 * t ^ 2, 2 * q * t, 0, 0⟩

/-- Cleared-denominator Cayley element `s̃ = (1 + c q²) + (2 q) j`. -/
def sTilde (a c q : R) : QuaternionAlgebra R a 0 c :=
  ⟨1 + c * q ^ 2, 0, 2 * q, 0⟩

theorem uTilde_mul_star (a c q t : R) :
    uTilde a c q t * star (uTilde a c q t) =
      ⟨(1 - a * q ^ 2 * t ^ 2) ^ 2, 0, 0, 0⟩ := by
  ext <;> simp [uTilde] <;> ring

theorem star_mul_uTilde (a c q t : R) :
    star (uTilde a c q t) * uTilde a c q t =
      ⟨(1 - a * q ^ 2 * t ^ 2) ^ 2, 0, 0, 0⟩ := by
  ext <;> simp [uTilde] <;> ring

theorem sTilde_mul_star (a c q : R) :
    sTilde a c q * star (sTilde a c q) =
      ⟨(1 - c * q ^ 2) ^ 2, 0, 0, 0⟩ := by
  ext <;> simp [sTilde] <;> ring

theorem star_mul_sTilde (a c q : R) :
    star (sTilde a c q) * sTilde a c q =
      ⟨(1 - c * q ^ 2) ^ 2, 0, 0, 0⟩ := by
  ext <;> simp [sTilde] <;> ring

theorem quatTau_uTilde (a c q t : R) :
    quatTau a c (uTilde a c q t) = star (uTilde a c q t) := by
  ext <;> simp [quatTau, uTilde]

theorem quatTau_sTilde (a c q : R) :
    quatTau a c (sTilde a c q) = sTilde a c q := by
  ext <;> simp [quatTau, sTilde]

/-- Ring homomorphism `QuaternionAlgebra R 1 0 c →+* Matrix (Fin 2) (Fin 2) R` sending
`i ↦ diag(1, -1)` and `j ↦ [[0, 1], [c, 0]]`. -/
def quatToMat (c : R) : QuaternionAlgebra R 1 0 c →+* Matrix (Fin 2) (Fin 2) R where
  toFun x := !![x.re + x.imI, x.imJ + x.imK; c * (x.imJ - x.imK), x.re - x.imI]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

theorem det_quatToMat (c : R) (x : QuaternionAlgebra R 1 0 c) :
    (quatToMat c x).det = (x * star x).re := by
  rw [Matrix.det_fin_two]
  simp [quatToMat]
  ring

/-- Ring homomorphism induced by a base-ring homomorphism `φ : R →+* S` on `QuaternionAlgebra`. -/
def quatMap {S : Type*} [CommRing S] (φ : R →+* S) (a c : R) :
    QuaternionAlgebra R a 0 c →+* QuaternionAlgebra S (φ a) 0 (φ c) where
  toFun x := ⟨φ x.re, φ x.imI, φ x.imJ, φ x.imK⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

theorem quatMap_uTilde {S : Type*} [CommRing S] (φ : R →+* S) (a c q t : R) :
    quatMap φ a c (uTilde a c q t) = uTilde (φ a) (φ c) (φ q) (φ t) := by
  ext <;> simp [quatMap, uTilde, map_ofNat]

theorem quatMap_sTilde {S : Type*} [CommRing S] (φ : R →+* S) (a c q : R) :
    quatMap φ a c (sTilde a c q) = sTilde (φ a) (φ c) (φ q) := by
  ext <;> simp [quatMap, sTilde, map_ofNat]

/-- Pushing `imI` and `imJ` of a Cayley palindrome along any ring homomorphism `φ : R →+* S`. -/
theorem quatMap_palWord_imI_imJ {S : Type*} [CommRing S] (φ : R →+* S)
    {a c q t : R} {a' c' q' t' : S}
    (ha : φ a = a') (hc : φ c = c') (hq : φ q = q') (ht : φ t = t')
    (a₀ : ℕ) (mid : List ℕ) :
    φ (palWord (uTilde a c q t) (sTilde a c q) a₀ mid).imI =
      (palWord (uTilde a' c' q' t') (sTilde a' c' q') a₀ mid).imI ∧
    φ (palWord (uTilde a c q t) (sTilde a c q) a₀ mid).imJ =
      (palWord (uTilde a' c' q' t') (sTilde a' c' q') a₀ mid).imJ := by
  subst ha hc hq ht
  have h := map_palWord (quatMap φ a c).toMonoidHom (uTilde a c q t) (sTilde a c q) a₀ mid
  change quatMap φ a c (palWord (uTilde a c q t) (sTilde a c q) a₀ mid) =
    palWord (quatMap φ a c (uTilde a c q t)) (quatMap φ a c (sTilde a c q)) a₀ mid at h
  rw [quatMap_uTilde, quatMap_sTilde] at h
  exact ⟨congrArg QuaternionAlgebra.imI h, congrArg QuaternionAlgebra.imJ h⟩

end CayleyElements

section PadicBridge

variable {p : ℕ} [Fact p.Prime]

/-- Normalized Cayley unit `u = (1 - a q² t²)⁻¹ • ũ` in `QuaternionAlgebra ℤ_[p] a 0 c`,
whenever `1 - a q² t²` is a unit in `ℤ_[p]`. -/
noncomputable def uCayleyUnit (a c q t : ℤ_[p]) (du : ℤ_[p]ˣ)
    (hdu : (du : ℤ_[p]) * (1 - a * q ^ 2 * t ^ 2) = 1) :
    (QuaternionAlgebra ℤ_[p] a 0 c)ˣ where
  val := (du : ℤ_[p]) • uTilde a c q t
  inv := (du : ℤ_[p]) • star (uTilde a c q t)
  val_inv := by
    rw [smul_mul_smul_comm, uTilde_mul_star]
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
    · change (du : ℤ_[p]) * (du : ℤ_[p]) * (1 - a * q ^ 2 * t ^ 2) ^ 2 = 1
      calc (du : ℤ_[p]) * (du : ℤ_[p]) * (1 - a * q ^ 2 * t ^ 2) ^ 2
          = ((du : ℤ_[p]) * (1 - a * q ^ 2 * t ^ 2)) ^ 2 := by ring
        _ = 1 := by rw [hdu, one_pow]
    · change (du : ℤ_[p]) * (du : ℤ_[p]) * 0 = 0; ring
    · change (du : ℤ_[p]) * (du : ℤ_[p]) * 0 = 0; ring
    · change (du : ℤ_[p]) * (du : ℤ_[p]) * 0 = 0; ring
  inv_val := by
    rw [smul_mul_smul_comm, star_mul_uTilde]
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
    · change (du : ℤ_[p]) * (du : ℤ_[p]) * (1 - a * q ^ 2 * t ^ 2) ^ 2 = 1
      calc (du : ℤ_[p]) * (du : ℤ_[p]) * (1 - a * q ^ 2 * t ^ 2) ^ 2
          = ((du : ℤ_[p]) * (1 - a * q ^ 2 * t ^ 2)) ^ 2 := by ring
        _ = 1 := by rw [hdu, one_pow]
    · change (du : ℤ_[p]) * (du : ℤ_[p]) * 0 = 0; ring
    · change (du : ℤ_[p]) * (du : ℤ_[p]) * 0 = 0; ring
    · change (du : ℤ_[p]) * (du : ℤ_[p]) * 0 = 0; ring

theorem uCayleyUnit_mul_star (a c q t : ℤ_[p]) (du : ℤ_[p]ˣ)
    (hdu : (du : ℤ_[p]) * (1 - a * q ^ 2 * t ^ 2) = 1) :
    (uCayleyUnit a c q t du hdu).val * star (uCayleyUnit a c q t du hdu).val = 1 := by
  have hstar : star (uCayleyUnit a c q t du hdu).val = (uCayleyUnit a c q t du hdu).inv := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [uCayleyUnit, uTilde]
  rw [hstar]
  exact (uCayleyUnit a c q t du hdu).val_inv

/-- Normalized Cayley unit `s = (1 - c q²)⁻¹ • s̃` in `QuaternionAlgebra ℤ_[p] a 0 c`,
whenever `1 - c q²` is a unit in `ℤ_[p]`. -/
noncomputable def sCayleyUnit (a c q : ℤ_[p]) (ds : ℤ_[p]ˣ)
    (hds : (ds : ℤ_[p]) * (1 - c * q ^ 2) = 1) :
    (QuaternionAlgebra ℤ_[p] a 0 c)ˣ where
  val := (ds : ℤ_[p]) • sTilde a c q
  inv := (ds : ℤ_[p]) • star (sTilde a c q)
  val_inv := by
    rw [smul_mul_smul_comm, sTilde_mul_star]
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
    · change (ds : ℤ_[p]) * (ds : ℤ_[p]) * (1 - c * q ^ 2) ^ 2 = 1
      calc (ds : ℤ_[p]) * (ds : ℤ_[p]) * (1 - c * q ^ 2) ^ 2
          = ((ds : ℤ_[p]) * (1 - c * q ^ 2)) ^ 2 := by ring
        _ = 1 := by rw [hds, one_pow]
    · change (ds : ℤ_[p]) * (ds : ℤ_[p]) * 0 = 0; ring
    · change (ds : ℤ_[p]) * (ds : ℤ_[p]) * 0 = 0; ring
    · change (ds : ℤ_[p]) * (ds : ℤ_[p]) * 0 = 0; ring
  inv_val := by
    rw [smul_mul_smul_comm, star_mul_sTilde]
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
    · change (ds : ℤ_[p]) * (ds : ℤ_[p]) * (1 - c * q ^ 2) ^ 2 = 1
      calc (ds : ℤ_[p]) * (ds : ℤ_[p]) * (1 - c * q ^ 2) ^ 2
          = ((ds : ℤ_[p]) * (1 - c * q ^ 2)) ^ 2 := by ring
        _ = 1 := by rw [hds, one_pow]
    · change (ds : ℤ_[p]) * (ds : ℤ_[p]) * 0 = 0; ring
    · change (ds : ℤ_[p]) * (ds : ℤ_[p]) * 0 = 0; ring
    · change (ds : ℤ_[p]) * (ds : ℤ_[p]) * 0 = 0; ring

theorem sCayleyUnit_mul_star (a c q : ℤ_[p]) (ds : ℤ_[p]ˣ)
    (hds : (ds : ℤ_[p]) * (1 - c * q ^ 2) = 1) :
    (sCayleyUnit a c q ds hds).val * star (sCayleyUnit a c q ds hds).val = 1 := by
  have hstar : star (sCayleyUnit a c q ds hds).val = (sCayleyUnit a c q ds hds).inv := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [sCayleyUnit, sTilde]
  rw [hstar]
  exact (sCayleyUnit a c q ds hds).val_inv

/-- If `x ∈ QuaternionAlgebra ℤ_[p] a 0 c` is a scalar with `x * star x = 1` and
`x.re ≡ 1 (mod p ^ k)` (with `p ^ k ≥ 3`), then `x = 1`. -/
theorem quat_eq_one_of_scalar_norm_one {a c : ℤ_[p]} {k : ℕ}
    (hpk : (p ≠ 2 ∧ 1 ≤ k) ∨ (p = 2 ∧ 2 ≤ k))
    (x : QuaternionAlgebra ℤ_[p] a 0 c)
    (hnorm : x * star x = 1)
    (hI : x.imI = 0) (hJ : x.imJ = 0) (hK : x.imK = 0)
    (hre : PadicInt.toZModPow k x.re = 1) :
    x = 1 := by
  have hsq : x.re * x.re = 1 := by
    have h1 := congrArg QuaternionAlgebra.re hnorm
    simpa [hI, hJ, hK] using h1
  have hfac : (x.re - 1) * (x.re + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with h1 | hneg
  · have hre1 : x.re = 1 := sub_eq_zero.mp h1
    ext <;> simp [hre1, hI, hJ, hK]
  · exfalso
    have hre_neg : x.re = -1 := eq_neg_of_add_eq_zero_left hneg
    rw [hre_neg, map_neg, map_one] at hre
    have h2 : (2 : ZMod (p ^ k)) = 0 := by
      have : (-1 : ZMod (p ^ k)) - 1 = 0 := by rw [hre, sub_self]
      linear_combination -this
    have hdvd : p ^ k ∣ 2 := by
      have h2' : ((2 : ℕ) : ZMod (p ^ k)) = 0 := by simpa using h2
      exact (ZMod.natCast_eq_zero_iff 2 (p ^ k)).mp h2'
    have hle : p ^ k ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    have hp : p.Prime := Fact.out
    rcases hpk with ⟨hp2, hk1⟩ | ⟨rfl, hk2⟩
    · have hp3 : 3 ≤ p := by
        have := hp.two_le; omega
      have : 3 ≤ p ^ k := le_trans hp3 (Nat.le_self_pow (by omega) p)
      omega
    · have : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk2
      omega

/-- Master bridge for `SL₂^k(ℤ_p)`: given a palindromic word `a₀, mid` (all entries `≥ 1`),
parameters `q, t, c ∈ ℤ_[p]` such that `2 * q * t` and `2 * q` are nonzero and divisible by
`p ^ k` (with `p ^ k ≥ 3`), and the cleared-denominator palindrome vanishes on `imI` and `imJ`,
there exist `u, s ∈ SLnPadicGammaK 2 p k` whose 2-generated subgroup fails `UniqueProds`
(and hence `SLnPadicGammaK 2 p k` itself fails `UniqueProds`). -/
theorem exists_twoGen_sl2_not_uniqueProds_of_palWord {k : ℕ}
    (hpk : (p ≠ 2 ∧ 1 ≤ k) ∨ (p = 2 ∧ 2 ≤ k))
    (q t c : ℤ_[p])
    (hq_dvd : (p : ℤ_[p]) ^ k ∣ (2 * q))
    (hq_ne : (2 : ℤ_[p]) * q ≠ 0)
    (ht_ne : t ≠ 0)
    (hdu_unit : IsUnit (1 - q ^ 2 * t ^ 2))
    (hds_unit : IsUnit (1 - c * q ^ 2))
    (hq2_dvd : (p : ℤ_[p]) ^ k ∣ q ^ 2)
    (a₀ : ℕ) (ha₀ : 1 ≤ a₀)
    (mid : List ℕ) (hmid_ge : ∀ g ∈ mid, 1 ≤ g) (hpal : mid.reverse = mid)
    (hI : (palWord (uTilde 1 c q t) (sTilde 1 c q) a₀ mid).imI = 0)
    (hJ : (palWord (uTilde 1 c q t) (sTilde 1 c q) a₀ mid).imJ = 0) :
    ∃ u s : SLnPadicGammaK 2 p k,
      ¬ UniqueProds (Subgroup.closure ({u, s} : Set (SLnPadicGammaK 2 p k))) := by
  obtain ⟨du0, hdu0⟩ := hdu_unit
  obtain ⟨ds0, hds0⟩ := hds_unit
  let du : ℤ_[p]ˣ := du0⁻¹
  let ds : ℤ_[p]ˣ := ds0⁻¹
  have hdu : (du : ℤ_[p]) * (1 - 1 * q ^ 2 * t ^ 2) = 1 := by
    rw [one_mul, ← hdu0]
    exact Units.inv_mul du0
  have hds : (ds : ℤ_[p]) * (1 - c * q ^ 2) = 1 := by
    rw [← hds0]
    exact Units.inv_mul ds0
  let uQ := uCayleyUnit 1 c q t du hdu
  let sQ := sCayleyUnit 1 c q ds hds
  -- Congruence mod `p ^ k` for `du` and `ds`.
  have htoZ : ∀ x : ℤ_[p], (p : ℤ_[p]) ^ k ∣ x → PadicInt.toZModPow k x = 0 := fun x hx ↦ by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    exact hx
  have hdu_mod : PadicInt.toZModPow k (du : ℤ_[p]) = 1 := by
    have h1 := congrArg (PadicInt.toZModPow k) hdu
    simp only [one_mul, map_mul, map_sub, map_one, htoZ _ (dvd_mul_of_dvd_left hq2_dvd _),
      sub_zero, mul_one] at h1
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
    · change PadicInt.toZModPow k ((du : ℤ_[p]) * (1 + 1 * q ^ 2 * t ^ 2)) = 1
      simp [hdu_mod, htoZ _ (dvd_mul_of_dvd_left hq2_dvd _)]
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
  -- Show `palWord uQ sQ a₀ mid = 1` in `(QuaternionAlgebra ℤ_[p] 1 0 c)ˣ`.
  have huN : uQ.val * star uQ.val = 1 := uCayleyUnit_mul_star 1 c q t du hdu
  have hsN : sQ.val * star sQ.val = 1 := sCayleyUnit_mul_star 1 c q ds hds
  have hpal_Q : palWord uQ sQ a₀ mid = 1 := by
    apply Units.ext
    have hval : (palWord uQ sQ a₀ mid).val = palWord uQ.val sQ.val a₀ mid :=
      map_palWord (Units.coeHom _) uQ sQ a₀ mid
    rw [hval, Units.val_one]
    have hsmul : palWord uQ.val sQ.val a₀ mid =
        ((du : ℤ_[p]) ^ (2 * a₀ + mid.sum) * (ds : ℤ_[p]) ^ (mid.length + 1)) •
          palWord (uTilde 1 c q t) (sTilde 1 c q) a₀ mid :=
      palWord_smul (du : ℤ_[p]) (ds : ℤ_[p]) (uTilde 1 c q t) (sTilde 1 c q) a₀ mid
    have hK_tilde : (palWord (uTilde 1 c q t) (sTilde 1 c q) a₀ mid).imK = 0 := by
      have h2 := two_mul_palWord_imK_eq_zero (u := uTilde 1 c q t) (s := sTilde 1 c q)
        rfl rfl a₀ mid hpal
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have hnorm : (palWord uQ.val sQ.val a₀ mid) * star (palWord uQ.val sQ.val a₀ mid) = 1 := by
      let N1 : Submonoid (QuaternionAlgebra ℤ_[p] 1 0 c) :=
        { carrier := { x | x * star x = 1 }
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
      let φ := quatMap (PadicInt.toZModPow k) (1 : ℤ_[p]) c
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
              (PadicInt.toZModPow k 1) 0 (PadicInt.toZModPow k c)) 1 l = 1 := by
          intro l; induction l with | nil => rfl | cons g rest ih => simp [innerWord, ih]
        simp [palWord, hinner1]
      exact congrArg QuaternionAlgebra.re hφpal
    refine quat_eq_one_of_scalar_norm_one hpk _ hnorm ?_ ?_ ?_ hmod_re
    · rw [hsmul]; simp [hI]
    · rw [hsmul]; simp [hJ]
    · rw [hsmul]; simp [hK_tilde]
  -- Cyclic positive relation in `uQ, sQ`.
  let ps : List ℕ := 2 * a₀ :: mid
  have hposQ : (ps.map fun e ↦ uQ ^ e * sQ).prod = 1 :=
    cyclic_prod_eq_one_of_palWord hpal_Q
  -- Apply `quatTau` to get the cyclic negative relation in `uQ, sQ`.
  let τ : (QuaternionAlgebra ℤ_[p] 1 0 c)ˣ →* (QuaternionAlgebra ℤ_[p] 1 0 c)ˣ :=
    Units.map (quatTau (1 : ℤ_[p]) c).toMonoidHom
  have hτu : τ uQ = uQ⁻¹ := by
    apply Units.ext
    change quatTau (1 : ℤ_[p]) c uQ.val = uQ.inv
    simp only [uQ, uCayleyUnit]
    ext <;> simp [quatTau, uTilde]
  have hτs : τ sQ = sQ := by
    apply Units.ext
    change quatTau (1 : ℤ_[p]) c sQ.val = sQ.val
    simp only [sQ, sCayleyUnit]
    ext <;> simp [quatTau, sTilde]
  have hnegQ : (ps.map fun e ↦ uQ⁻¹ ^ e * sQ).prod = 1 := by
    have h1 := congrArg τ hposQ
    rw [map_one, map_list_prod, List.map_map] at h1
    have h2 : (τ ∘ fun e ↦ uQ ^ e * sQ) = fun e ↦ uQ⁻¹ ^ e * sQ := by
      funext e; simp [map_mul, map_pow, hτu, hτs]
    rwa [h2] at h1
  -- Map `uQ, sQ` into `SLnPadicGammaK 2 p k` via `quatToMat c`.
  let htoSL : ∀ x : (QuaternionAlgebra ℤ_[p] 1 0 c)ˣ, x.val * star x.val = 1 →
      PadicInt.toZModPow k x.val.re = 1 →
      PadicInt.toZModPow k x.val.imI = 0 →
      PadicInt.toZModPow k x.val.imJ = 0 →
      PadicInt.toZModPow k x.val.imK = 0 →
      SLnPadicGammaK 2 p k := fun x hN hre' hI' hJ' hK' ↦
    ⟨⟨quatToMat c x.val, by rw [det_quatToMat, hN]; rfl⟩, by
      change (Matrix.SpecialLinearGroup.map (PadicInt.toZModPow k))
        ⟨quatToMat c x.val, _⟩ = 1
      ext i j
      change PadicInt.toZModPow k ((quatToMat c x.val) i j) =
        (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) i j
      fin_cases i <;> fin_cases j <;>
        simp [quatToMat, hre', hI', hJ', hK']⟩
  let uSL : SLnPadicGammaK 2 p k :=
    htoSL uQ huN huQ_mod.1 huQ_mod.2.1 huQ_mod.2.2.1 huQ_mod.2.2.2
  let sSL : SLnPadicGammaK 2 p k :=
    htoSL sQ hsN hsQ_mod.1 hsQ_mod.2.1 hsQ_mod.2.2.1 hsQ_mod.2.2.2
  let H := Subgroup.closure ({uSL, sSL} : Set (SLnPadicGammaK 2 p k))
  let uH : H := ⟨uSL, Subgroup.subset_closure (by simp)⟩
  let sH : H := ⟨sSL, Subgroup.subset_closure (by simp)⟩
  -- Verify `uH ≠ 1` and `sH ≠ 1`.
  have huH_ne : uH ≠ 1 := by
    intro h1
    have h00 : (du : ℤ_[p]) * (1 + 1 * q ^ 2 * t ^ 2) + (du : ℤ_[p]) * (2 * q * t) = 1 := by
      have h := congrArg (fun g : H ↦ (g.1.1.1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) 0 0) h1
      simpa [uH, uSL, htoSL, quatToMat, uQ, uCayleyUnit, uTilde] using h
    have h11 : (du : ℤ_[p]) * (1 + 1 * q ^ 2 * t ^ 2) - (du : ℤ_[p]) * (2 * q * t) = 1 := by
      have h := congrArg (fun g : H ↦ (g.1.1.1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) 1 1) h1
      simpa [uH, uSL, htoSL, quatToMat, uQ, uCayleyUnit, uTilde] using h
    have h2 : (du : ℤ_[p]) * (2 * q * t) = 0 := by
      have h2' : 2 * ((du : ℤ_[p]) * (2 * q * t)) = 0 := by linear_combination h00 - h11
      exact (mul_eq_zero.mp h2').resolve_left two_ne_zero
    have h3 : 2 * q * t = 0 := (mul_eq_zero.mp h2).resolve_left du.ne_zero
    exact mul_ne_zero hq_ne ht_ne h3
  have hsH_ne : sH ≠ 1 := by
    intro h1
    have h01 : (ds : ℤ_[p]) * (2 * q) = 0 := by
      have h := congrArg (fun g : H ↦ (g.1.1.1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) 0 1) h1
      simpa [sH, sSL, htoSL, quatToMat, sQ, sCayleyUnit, sTilde] using h
    exact hq_ne ((mul_eq_zero.mp h01).resolve_left ds.ne_zero)
  -- Push both relations from `(QuaternionAlgebra ℤ_[p] 1 0 c)ˣ` into `H` via `quatToMat c`.
  let toMatH : H →* Matrix (Fin 2) (Fin 2) ℤ_[p] :=
    { toFun := fun g ↦ g.1.1.1
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have htoMatH_inj : Function.Injective toMatH := fun x y hxy ↦
    Subtype.ext (Subtype.ext (Subtype.ext hxy))
  let toMatQ : (QuaternionAlgebra ℤ_[p] 1 0 c)ˣ →* Matrix (Fin 2) (Fin 2) ℤ_[p] :=
    (quatToMat c).toMonoidHom.comp (Units.coeHom _)
  have htoMat_u : toMatH uH = toMatQ uQ := rfl
  have htoMat_s : toMatH sH = toMatQ sQ := rfl
  have hposH : (ps.map fun e ↦ uH ^ e * sH).prod = 1 := by
    apply htoMatH_inj
    rw [map_one, map_list_prod, List.map_map]
    have hQ := congrArg toMatQ hposQ
    rw [map_one, map_list_prod, List.map_map] at hQ
    convert hQ using 2
    apply List.map_congr_left
    intro e _
    simp [map_mul, map_pow, htoMat_u, htoMat_s]
  have hnegH : (ps.map fun e ↦ uH⁻¹ ^ e * sH).prod = 1 := by
    apply htoMatH_inj
    rw [map_one, map_list_prod, List.map_map]
    have hQ := congrArg toMatQ hnegQ
    rw [map_one, map_list_prod, List.map_map] at hQ
    convert hQ using 2
    apply List.map_congr_left
    intro e _
    have hu_inv : toMatH uH⁻¹ = toMatQ uQ⁻¹ := by
      have h1 : toMatH uH * toMatH uH⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      have h2 : toMatQ uQ⁻¹ * toMatQ uQ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      calc toMatH uH⁻¹ = 1 * toMatH uH⁻¹ := (one_mul _).symm
        _ = (toMatQ uQ⁻¹ * toMatQ uQ) * toMatH uH⁻¹ := by rw [h2]
        _ = toMatQ uQ⁻¹ * (toMatH uH * toMatH uH⁻¹) := by rw [htoMat_u, mul_assoc]
        _ = toMatQ uQ⁻¹ := by rw [h1, mul_one]
    simp only [Function.comp_apply, map_mul, map_pow, hu_inv, htoMat_s]
  refine ⟨uSL, sSL, HyperbolicUP.Proof.not_uniqueProds_of_twoMonoid huH_ne hsH_ne ps ps
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) ?_ ?_ hposH hnegH⟩
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg'
    · omega
    · exact hmid_ge g hg'
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg'
    · omega
    · exact hmid_ge g hg'

/-- If `f : H →* G` is injective and `H` fails `UniqueProds`, then `G` fails `UniqueProds`. -/
theorem not_uniqueProds_of_injective {H G : Type*} [Monoid H] [Monoid G]
    (f : H →* G) (hf : Function.Injective f) (hH : ¬ UniqueProds H) :
    ¬ UniqueProds G := by
  classical
  intro hG
  apply hH
  refine ⟨fun {A B} hA hB ↦ ?_⟩
  obtain ⟨ga, hga, gb, hgb, huniq⟩ := hG.uniqueMul_of_nonempty (hA.image f) (hB.image f)
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hga
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hgb
  refine ⟨a, ha, b, hb, fun x y hx hy hxy ↦ ?_⟩
  have hfg : f x * f y = f a * f b := by rw [← map_mul, ← map_mul, hxy]
  have ⟨hx', hy'⟩ := huniq (Finset.mem_image_of_mem f hx) (Finset.mem_image_of_mem f hy) hfg
  exact ⟨hf hx', hf hy'⟩

end PadicBridge

end Collision.Uniform
end
