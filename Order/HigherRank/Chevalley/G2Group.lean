/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.HigherRank.Chevalley.Uniform

/-!
# Concrete split Chevalley group `G₂(ℤ)` and principal congruence subgroups `G2Gamma N`

Embeds the six `SL₃(ℤ)` long-root one-parameter subgroups explicitly into `G2 ℤ ≤ GL₈(ℤ)`
preserving Zorn's split octonion multiplication `zornMul`, and proves Headlines 9–12:
* `g2Gamma_finiteIndex`
* `g2Gamma_exists_ravel`
* `g2_finiteIndex_exists_ravel`
* `g2_finiteIndex_not_diffuse`
-/

@[expose] public section

namespace Collision.Chevalley.Proof

open Matrix Finset

/-! ### Coordinate indices and matrix unit algebra in `M₈(ℤ)` -/

private def uIdx (p : Fin 3) : Fin 8 := ⟨1 + p.val, by omega⟩
private def vIdx (p : Fin 3) : Fin 8 := ⟨4 + p.val, by omega⟩

private lemma uIdx_ne_vIdx (p q : Fin 3) : uIdx p ≠ vIdx q := by
  intro h; have := congrArg Fin.val h; dsimp [uIdx, vIdx] at this; omega

private lemma vIdx_ne_uIdx (p q : Fin 3) : vIdx p ≠ uIdx q :=
  (uIdx_ne_vIdx q p).symm

private lemma uIdx_inj {p q : Fin 3} (h : uIdx p = uIdx q) : p = q := by
  have := congrArg Fin.val h; dsimp [uIdx] at this; exact Fin.ext (by omega)

private lemma vIdx_inj {p q : Fin 3} (h : vIdx p = vIdx q) : p = q := by
  have := congrArg Fin.val h; dsimp [vIdx] at this; exact Fin.ext (by omega)

private lemma single_mul_single_eq (i j k : Fin 8) (a b : ℤ) :
    Matrix.single i j a * Matrix.single j k b = Matrix.single i k (a * b) := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply]
  rw [Finset.sum_eq_single j]
  · by_cases hr : i = r <;> by_cases hc : k = c <;> simp [hr, hc]
  · intro x _ hxj; simp [Ne.symm hxj]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma single_mul_single_ne {i j k l : Fin 8} (hjk : j ≠ k) (a b : ℤ) :
    Matrix.single i j a * Matrix.single k l b = 0 := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro x _
  by_cases h1 : j = x
  · subst h1; simp [hjk.symm]
  · simp [h1]

private lemma single_add_single (i j : Fin 8) (a b : ℤ) :
    Matrix.single i j a + Matrix.single i j b = Matrix.single i j (a + b) := by
  ext r c
  simp only [Matrix.add_apply, Matrix.single, Matrix.of_apply]
  split_ifs <;> simp

private lemma single_zero_val (i j : Fin 8) : Matrix.single i j (0 : ℤ) = 0 := by
  ext r c
  simp [Matrix.single]

private lemma single_u_mul_v (p q r s : Fin 3) (a b : ℤ) :
    Matrix.single (uIdx p) (uIdx q) a * Matrix.single (vIdx r) (vIdx s) b = 0 :=
  single_mul_single_ne (uIdx_ne_vIdx q r) a b

private lemma single_v_mul_u (p q r s : Fin 3) (a b : ℤ) :
    Matrix.single (vIdx p) (vIdx q) a * Matrix.single (uIdx r) (uIdx s) b = 0 :=
  single_mul_single_ne (vIdx_ne_uIdx q r) a b

/-! ### Explicit `SL₃(ℤ)` long-root unipotent matrices in `G₂(ℤ)` -/

/-- The `8 × 8` integer matrix embedding the elementary transvection `I + t E_{p,q} ∈ SL₃(ℤ)` into
`G₂(ℤ)` via `(a, u, v, d) ↦ (a, g u, (g⁻¹)ᵀ v, d)`. -/
private def g2LongMat (p q : Fin 3) (t : ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  1 + Matrix.single (uIdx p) (uIdx q) t + Matrix.single (vIdx q) (vIdx p) (-t)

private lemma g2LongMat_zero (p q : Fin 3) : g2LongMat p q 0 = 1 := by
  simp [g2LongMat]

private lemma g2LongMat_mul (p q : Fin 3) (hpq : p ≠ q) (t u : ℤ) :
    g2LongMat p q t * g2LongMat p q u = g2LongMat p q (t + u) := by
  have hu : uIdx q ≠ uIdx p := fun h => hpq (uIdx_inj h).symm
  have hv : vIdx p ≠ vIdx q := fun h => hpq (vIdx_inj h)
  simp only [g2LongMat, add_mul, mul_add, one_mul, mul_one,
    single_mul_single_ne hu, single_mul_single_ne hv,
    single_u_mul_v, single_v_mul_u, add_zero]
  rw [show (1 : Matrix (Fin 8) (Fin 8) ℤ) + Matrix.single (uIdx p) (uIdx q) t +
      Matrix.single (vIdx q) (vIdx p) (-t) + Matrix.single (uIdx p) (uIdx q) u +
      Matrix.single (vIdx q) (vIdx p) (-u) =
      1 + (Matrix.single (uIdx p) (uIdx q) t + Matrix.single (uIdx p) (uIdx q) u) +
        (Matrix.single (vIdx q) (vIdx p) (-t) + Matrix.single (vIdx q) (vIdx p) (-u)) by abel,
    single_add_single, single_add_single, show -t + -u = -(t + u) by ring]

private lemma g2LongMat_comm {p q r s : Fin 3} (hqr : q ≠ r) (hps : p ≠ s) (t u : ℤ) :
    g2LongMat p q t * g2LongMat r s u = g2LongMat r s u * g2LongMat p q t := by
  have h1 : uIdx q ≠ uIdx r := fun h => hqr (uIdx_inj h)
  have h2 : vIdx p ≠ vIdx s := fun h => hps (vIdx_inj h)
  have h3 : uIdx s ≠ uIdx p := fun h => hps (uIdx_inj h).symm
  have h4 : vIdx r ≠ vIdx q := fun h => hqr (vIdx_inj h).symm
  simp only [g2LongMat, add_mul, mul_add, one_mul, mul_one,
    single_mul_single_ne h1, single_mul_single_ne h2,
    single_mul_single_ne h3, single_mul_single_ne h4,
    single_u_mul_v, single_v_mul_u, add_zero]
  abel

private lemma g2LongMat_commutator_eq {p q r : Fin 3}
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (t u : ℤ) :
    g2LongMat p q t * g2LongMat q r u =
      g2LongMat p r (t * u) * g2LongMat q r u * g2LongMat p q t := by
  have hpr_u : uIdx r ≠ uIdx p := fun h => hpr (uIdx_inj h).symm
  have hpr_v : vIdx p ≠ vIdx r := fun h => hpr (vIdx_inj h)
  have hrq_u : uIdx r ≠ uIdx q := fun h => hqr (uIdx_inj h).symm
  have hpq_v : vIdx p ≠ vIdx q := fun h => hpq (vIdx_inj h)
  have hL : g2LongMat p q t * g2LongMat q r u =
      1 + Matrix.single (uIdx p) (uIdx q) t + Matrix.single (vIdx q) (vIdx p) (-t) +
      Matrix.single (uIdx q) (uIdx r) u + Matrix.single (vIdx r) (vIdx q) (-u) +
      Matrix.single (uIdx p) (uIdx r) (t * u) := by
    simp only [g2LongMat, add_mul, mul_add, one_mul, mul_one,
      single_mul_single_eq, single_mul_single_ne hpr_v,
      single_u_mul_v, single_v_mul_u, add_zero]
    abel
  have hR1 : g2LongMat p r (t * u) * g2LongMat q r u =
      1 + Matrix.single (uIdx p) (uIdx r) (t * u) + Matrix.single (vIdx r) (vIdx p) (-(t * u)) +
      Matrix.single (uIdx q) (uIdx r) u + Matrix.single (vIdx r) (vIdx q) (-u) := by
    simp only [g2LongMat, add_mul, mul_add, one_mul, mul_one,
      single_mul_single_ne hrq_u, single_mul_single_ne hpr_v,
      single_u_mul_v, single_v_mul_u, add_zero]
  have hR : g2LongMat p r (t * u) * g2LongMat q r u * g2LongMat p q t =
      1 + Matrix.single (uIdx p) (uIdx r) (t * u) + Matrix.single (vIdx r) (vIdx p) (-(t * u)) +
      Matrix.single (uIdx q) (uIdx r) u + Matrix.single (vIdx r) (vIdx q) (-u) +
      Matrix.single (uIdx p) (uIdx q) t + Matrix.single (vIdx q) (vIdx p) (-t) +
      Matrix.single (vIdx r) (vIdx p) ((-u) * (-t)) := by
    rw [hR1]
    simp only [g2LongMat, add_mul, mul_add, one_mul, mul_one,
      single_mul_single_eq, single_mul_single_ne hpr_u,
      single_mul_single_ne hpq_v, single_u_mul_v, single_v_mul_u, add_zero]
    abel
  rw [hL, hR]
  have hcancel : Matrix.single (vIdx r) (vIdx p) (-(t * u)) +
      Matrix.single (vIdx r) (vIdx p) ((-u) * (-t)) = 0 := by
    rw [single_add_single, show -(t * u) + (-u) * (-t) = 0 by ring, single_zero_val]
  calc
    (1 : Matrix (Fin 8) (Fin 8) ℤ) + Matrix.single (uIdx p) (uIdx q) t +
        Matrix.single (vIdx q) (vIdx p) (-t) + Matrix.single (uIdx q) (uIdx r) u +
        Matrix.single (vIdx r) (vIdx q) (-u) + Matrix.single (uIdx p) (uIdx r) (t * u)
        = 1 + Matrix.single (uIdx p) (uIdx q) t + Matrix.single (vIdx q) (vIdx p) (-t) +
          Matrix.single (uIdx q) (uIdx r) u + Matrix.single (vIdx r) (vIdx q) (-u) +
          Matrix.single (uIdx p) (uIdx r) (t * u) +
          (Matrix.single (vIdx r) (vIdx p) (-(t * u)) +
            Matrix.single (vIdx r) (vIdx p) ((-u) * (-t))) := by rw [hcancel, add_zero]
    _ = 1 + Matrix.single (uIdx p) (uIdx r) (t * u) + Matrix.single (vIdx r) (vIdx p) (-(t * u)) +
          Matrix.single (uIdx q) (uIdx r) u + Matrix.single (vIdx r) (vIdx q) (-u) +
          Matrix.single (uIdx p) (uIdx q) t + Matrix.single (vIdx q) (vIdx p) (-t) +
          Matrix.single (vIdx r) (vIdx p) ((-u) * (-t)) := by abel

private lemma g2LongMat_mulVec (p q : Fin 3) (t : ℤ) (x : Fin 8 → ℤ) (k : Fin 8) :
    (g2LongMat p q t).mulVec x k =
      x k + (if k = uIdx p then t * x (uIdx q) else 0) +
        (if k = vIdx q then (-t) * x (vIdx p) else 0) := by
  rw [g2LongMat, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.single, Matrix.of_apply]
  congr 1
  · congr 1
    rw [Finset.sum_eq_single (uIdx q)]
    · by_cases hk : uIdx p = k
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single (vIdx p)]
    · by_cases hk : vIdx q = k
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Every elementary long-root matrix `g2LongMat p q t` (`p ≠ q`) preserves Zorn's split octonion
multiplication `zornMul`. -/
private lemma g2LongMat_zorn (p q : Fin 3) (hpq : p ≠ q) (t : ℤ) (x y : Fin 8 → ℤ) :
    (g2LongMat p q t).mulVec (zornMul x y) =
      zornMul ((g2LongMat p q t).mulVec x) ((g2LongMat p q t).mulVec y) := by
  funext k
  fin_cases p <;> fin_cases q <;>
    first
    | exact absurd rfl hpq
    | (fin_cases k <;> simp [g2LongMat_mulVec, zornMul, uIdx, vIdx] <;> ring)

/-- Elementary long-root element `x_{p,q}(t) ∈ G₂(ℤ)` for `p ≠ q ∈ Fin 3`. -/
private def g2LongElem (p q : Fin 3) (hpq : p ≠ q) (t : ℤ) : G2 ℤ :=
  ⟨{ val := g2LongMat p q t
     inv := g2LongMat p q (-t)
     val_inv := by rw [g2LongMat_mul p q hpq, add_neg_cancel, g2LongMat_zero]
     inv_val := by rw [g2LongMat_mul p q hpq, neg_add_cancel, g2LongMat_zero] },
   g2LongMat_zorn p q hpq t⟩

private lemma g2LongElem_mul (p q : Fin 3) (hpq : p ≠ q) (t u : ℤ) :
    g2LongElem p q hpq t * g2LongElem p q hpq u = g2LongElem p q hpq (t + u) := by
  apply Subtype.ext; apply Units.ext
  exact g2LongMat_mul p q hpq t u

private lemma g2LongElem_zero (p q : Fin 3) (hpq : p ≠ q) :
    g2LongElem p q hpq 0 = 1 := by
  apply Subtype.ext; apply Units.ext
  exact g2LongMat_zero p q

private lemma g2LongElem_zpow (p q : Fin 3) (hpq : p ≠ q) (t n : ℤ) :
    g2LongElem p q hpq t ^ n = g2LongElem p q hpq (n * t) := by
  let φ : Multiplicative ℤ →* G2 ℤ :=
    { toFun := fun m => g2LongElem p q hpq (Multiplicative.toAdd m)
      map_one' := g2LongElem_zero p q hpq
      map_mul' := fun a b => (g2LongElem_mul p q hpq _ _).symm }
  have h1 : φ ((Multiplicative.ofAdd t) ^ n) = φ (Multiplicative.ofAdd (n * t)) := by
    congr 1
  rw [map_zpow] at h1
  exact h1

private lemma g2LongElem_inv (p q : Fin 3) (hpq : p ≠ q) (t : ℤ) :
    (g2LongElem p q hpq t)⁻¹ = g2LongElem p q hpq (-t) := by
  rw [← _root_.zpow_neg_one, g2LongElem_zpow]
  simp

private lemma g2LongElem_comm {p q r s : Fin 3} (hpq : p ≠ q) (hrs : r ≠ s)
    (hqr : q ≠ r) (hps : p ≠ s) (t u : ℤ) :
    Commute (g2LongElem p q hpq t) (g2LongElem r s hrs u) := by
  change g2LongElem p q hpq t * g2LongElem r s hrs u = g2LongElem r s hrs u * g2LongElem p q hpq t
  apply Subtype.ext; apply Units.ext
  exact g2LongMat_comm hqr hps t u

private lemma g2LongElem_commutator {p q r : Fin 3}
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (t u : ℤ) :
    g2LongElem p q hpq t * g2LongElem q r hqr u *
      (g2LongElem p q hpq t)⁻¹ * (g2LongElem q r hqr u)⁻¹ =
      g2LongElem p r hpr (t * u) := by
  have heq : g2LongElem p q hpq t * g2LongElem q r hqr u =
      g2LongElem p r hpr (t * u) * g2LongElem q r hqr u * g2LongElem p q hpq t := by
    apply Subtype.ext; apply Units.ext
    exact g2LongMat_commutator_eq hpq hqr hpr t u
  rw [heq]; simp [mul_assoc]

private lemma g2LongElem_ne_one (p q : Fin 3) (hpq : p ≠ q) {t : ℤ} (ht : t ≠ 0) :
    g2LongElem p q hpq t ≠ 1 := by
  intro h
  have hm : g2LongMat p q t = (1 : Matrix (Fin 8) (Fin 8) ℤ) :=
    congrArg (fun g : G2 ℤ => g.1.1) h
  have hent := congrFun (congrFun hm (uIdx p)) (uIdx q)
  have hu : uIdx p ≠ uIdx q := fun he => hpq (uIdx_inj he)
  have hL : g2LongMat p q t (uIdx p) (uIdx q) = t := by
    simp [g2LongMat, Matrix.one_apply_ne hu, Matrix.single, vIdx_ne_uIdx]
  have hR : (1 : Matrix (Fin 8) (Fin 8) ℤ) (uIdx p) (uIdx q) = 0 := Matrix.one_apply_ne hu
  rw [hL, hR] at hent
  exact ht hent

private lemma g2LongElem_mem_g2Gamma (p q : Fin 3) (hpq : p ≠ q) (N : ℕ) (k : ℤ) :
    g2LongElem p q hpq (k * (N : ℤ)) ∈ G2Gamma N := by
  change g2ModNHom N (g2LongElem p q hpq (k * (N : ℤ))) = 1
  apply Subtype.ext; apply Units.ext
  ext i j
  change (Int.castRingHom (ZMod N)) (g2LongMat p q (k * (N : ℤ)) i j) =
    (1 : Matrix (Fin 8) (Fin 8) (ZMod N)) i j
  simp only [g2LongMat, Matrix.add_apply, Matrix.one_apply, Matrix.single, Matrix.of_apply,
    map_add]
  split_ifs <;> simp

/-! ### The six-generator long-root Heisenberg hexagon inside `G₂(ℤ)` -/

/-- Six long-root generators in `G₂(ℤ)` scaled by `t : ℤ`, forming a Heisenberg hexagon with
constant commutator exponent `t`. -/
private def g2LongHex (t : ℤ) : ZMod 6 → G2 ℤ
  | ⟨0, _⟩ => g2LongElem 0 1 (by decide) t
  | ⟨1, _⟩ => g2LongElem 0 2 (by decide) t
  | ⟨2, _⟩ => g2LongElem 1 2 (by decide) t
  | ⟨3, _⟩ => g2LongElem 1 0 (by decide) (-t)
  | ⟨4, _⟩ => g2LongElem 2 0 (by decide) (-t)
  | ⟨5, _⟩ => g2LongElem 2 1 (by decide) (-t)

private lemma g2LongHex_zpow (t n : ℤ) (i : ZMod 6) :
    g2LongHex t i ^ n = g2LongHex (n * t) i := by
  fin_cases i <;> simp [g2LongHex, g2LongElem_zpow]

private lemma g2LongHex_comm_adj (t : ℤ) (i : ZMod 6) :
    Commute (g2LongHex t i) (g2LongHex t (i + 1)) := by
  fin_cases i
  · change Commute (g2LongHex t 0) (g2LongHex t 1)
    exact g2LongElem_comm (by decide) (by decide) (by decide) (by decide) _ _
  · change Commute (g2LongHex t 1) (g2LongHex t 2)
    exact g2LongElem_comm (by decide) (by decide) (by decide) (by decide) _ _
  · change Commute (g2LongHex t 2) (g2LongHex t 3)
    exact g2LongElem_comm (by decide) (by decide) (by decide) (by decide) _ _
  · change Commute (g2LongHex t 3) (g2LongHex t 4)
    exact g2LongElem_comm (by decide) (by decide) (by decide) (by decide) _ _
  · change Commute (g2LongHex t 4) (g2LongHex t 5)
    exact g2LongElem_comm (by decide) (by decide) (by decide) (by decide) _ _
  · change Commute (g2LongHex t 5) (g2LongHex t 0)
    exact g2LongElem_comm (by decide) (by decide) (by decide) (by decide) _ _

private lemma g2LongHex_comm_dist2 (t : ℤ) (i : ZMod 6) :
    g2LongHex t (i - 1) * g2LongHex t (i + 1) *
      (g2LongHex t (i - 1))⁻¹ * (g2LongHex t (i + 1))⁻¹ =
      g2LongHex t i ^ t := by
  rw [g2LongHex_zpow]
  fin_cases i
  · change g2LongHex t 5 * g2LongHex t 1 * (g2LongHex t 5)⁻¹ * (g2LongHex t 1)⁻¹ =
      g2LongHex (t * t) 0
    have h := commutator_swap (e := 1) (by
      simpa using g2LongElem_commutator (p := 0) (q := 2) (r := 1)
        (by decide) (by decide) (by decide) t (-t))
    simpa [g2LongHex, g2LongElem_inv] using h
  · change g2LongHex t 0 * g2LongHex t 2 * (g2LongHex t 0)⁻¹ * (g2LongHex t 2)⁻¹ =
      g2LongHex (t * t) 1
    simpa [g2LongHex] using g2LongElem_commutator (p := 0) (q := 1) (r := 2)
      (by decide) (by decide) (by decide) t t
  · change g2LongHex t 1 * g2LongHex t 3 * (g2LongHex t 1)⁻¹ * (g2LongHex t 3)⁻¹ =
      g2LongHex (t * t) 2
    have h := commutator_swap (e := 1) (by
      simpa using g2LongElem_commutator (p := 1) (q := 0) (r := 2)
        (by decide) (by decide) (by decide) (-t) t)
    simpa [g2LongHex, g2LongElem_inv] using h
  · change g2LongHex t 2 * g2LongHex t 4 * (g2LongHex t 2)⁻¹ * (g2LongHex t 4)⁻¹ =
      g2LongHex (t * t) 3
    simpa [g2LongHex, mul_neg] using g2LongElem_commutator (p := 1) (q := 2) (r := 0)
      (by decide) (by decide) (by decide) t (-t)
  · change g2LongHex t 3 * g2LongHex t 5 * (g2LongHex t 3)⁻¹ * (g2LongHex t 5)⁻¹ =
      g2LongHex (t * t) 4
    have h := commutator_swap (e := 1) (by
      simpa using g2LongElem_commutator (p := 2) (q := 1) (r := 0)
        (by decide) (by decide) (by decide) (-t) (-t))
    simpa [g2LongHex, g2LongElem_inv] using h
  · change g2LongHex t 4 * g2LongHex t 0 * (g2LongHex t 4)⁻¹ * (g2LongHex t 0)⁻¹ =
      g2LongHex (t * t) 5
    simpa [g2LongHex, neg_mul] using g2LongElem_commutator (p := 2) (q := 0) (r := 1)
      (by decide) (by decide) (by decide) (-t) t

private lemma g2LongHex_inf {t : ℤ} (ht : t ≠ 0) (i : ZMod 6) (n : ℤ) (hn : n ≠ 0) :
    g2LongHex t i ^ n ≠ 1 := by
  rw [g2LongHex_zpow]
  fin_cases i <;>
    exact g2LongElem_ne_one _ _ (by decide) (by
      have hnt : n * t ≠ 0 := mul_ne_zero hn ht
      first | exact hnt | exact neg_ne_zero.mpr hnt)

private lemma g2LongHex_mem_g2Gamma (N : ℕ) (i : ZMod 6) :
    g2LongHex (N : ℤ) i ∈ G2Gamma N := by
  fin_cases i
  · simpa [g2LongHex] using g2LongElem_mem_g2Gamma 0 1 (by decide) N 1
  · simpa [g2LongHex] using g2LongElem_mem_g2Gamma 0 2 (by decide) N 1
  · simpa [g2LongHex] using g2LongElem_mem_g2Gamma 1 2 (by decide) N 1
  · simpa [g2LongHex] using g2LongElem_mem_g2Gamma 1 0 (by decide) N (-1)
  · simpa [g2LongHex] using g2LongElem_mem_g2Gamma 2 0 (by decide) N (-1)
  · simpa [g2LongHex] using g2LongElem_mem_g2Gamma 2 1 (by decide) N (-1)

/-! ### Headlines 9–12: Concrete `G₂(ℤ)` theorems -/

/-- For every `N ≥ 1`, `G2Gamma N` has finite index in `G₂(ℤ)` (Headline 9). -/
theorem g2Gamma_finiteIndex {N : ℕ} (hN : 1 ≤ N) : (G2Gamma N).FiniteIndex := by
  have : NeZero N := ⟨by omega⟩
  have : Finite (G2 (ZMod N)) := inferInstance
  exact Subgroup.finiteIndex_ker (g2ModNHom N)

/-- For every `N ≥ 1`, `G2Gamma N ≤ G₂(ℤ)` contains a ravel of size at most
`920 * Nat.log 2 N + 1610` (Headline 10). -/
theorem g2Gamma_exists_ravel {N : ℕ} (hN : 1 ≤ N) :
    ∃ A : Finset (G2Gamma N), Collision.IsRavel A ∧
      A.card ≤ 920 * Nat.log 2 N + 1610 := by
  let s : ZMod 6 → G2Gamma N := fun i => ⟨g2LongHex (N : ℤ) i, g2LongHex_mem_g2Gamma N i⟩
  have hhex : HigherRank.IsHeisenbergHexagon s (fun _ => (N : ℤ)) := by
    refine ⟨?_, ?_, fun _ => by omega, ⟨0, ?_⟩⟩
    · intro i; apply Subtype.ext; exact (g2LongHex_comm_adj (N : ℤ) i).eq
    · intro i; apply Subtype.ext
      simpa [s, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow] using
        g2LongHex_comm_dist2 (N : ℤ) i
    · intro h0
      exact g2LongHex_inf (by omega : (N : ℤ) ≠ 0) 0 1 one_ne_zero
        (by simpa [s] using congrArg Subtype.val h0)
  have hinf : ∀ i : ZMod 6, ∀ n : ℤ, n ≠ 0 → s i ^ n ≠ 1 := by
    intro i n hn heq
    exact g2LongHex_inf (by omega : (N : ℤ) ≠ 0) i n hn
      (by simpa [s, Subgroup.coe_zpow] using congrArg Subtype.val heq)
  obtain ⟨A, hA, hcard⟩ := heisenbergHexagon_exists_ravel hhex hinf
  have hsup : (Finset.univ.sup fun _ : ZMod 6 => ((N : ℤ)).natAbs) = N := by
    simp [Finset.sup_const]
  rw [hsup] at hcard
  exact ⟨A, hA, hcard⟩

/-- Every finite-index subgroup `H ≤ G₂(ℤ)` contains a ravel of size at most
`920 * Nat.log 2 (H.index ^ 6) + 1610` (Headline 11). -/
theorem g2_finiteIndex_exists_ravel (H : Subgroup (G2 ℤ)) [H.FiniteIndex] :
    ∃ A : Finset H, Collision.IsRavel A ∧
      A.card ≤ 920 * Nat.log 2 (H.index ^ 6) + 1610 := by
  obtain ⟨D, hD1, hDle, hDmem⟩ :=
    exists_common_pow_mem_of_finiteIndex H (g2LongHex 1)
  have hDle6 : D ≤ H.index ^ 6 := by simpa [ZMod.card] using hDle
  have hmem : ∀ i : ZMod 6, g2LongHex (D : ℤ) i ∈ H := fun i => by
    have hpow := g2LongHex_zpow 1 (D : ℤ) i
    rw [mul_one, zpow_natCast] at hpow
    rw [← hpow]
    exact hDmem i
  let s : ZMod 6 → H := fun i => ⟨g2LongHex (D : ℤ) i, hmem i⟩
  have hhex : HigherRank.IsHeisenbergHexagon s (fun _ => (D : ℤ)) := by
    refine ⟨?_, ?_, fun _ => by omega, ⟨0, ?_⟩⟩
    · intro i; apply Subtype.ext; exact (g2LongHex_comm_adj (D : ℤ) i).eq
    · intro i; apply Subtype.ext
      simpa [s, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow] using
        g2LongHex_comm_dist2 (D : ℤ) i
    · intro h0
      exact g2LongHex_inf (by omega : (D : ℤ) ≠ 0) 0 1 one_ne_zero
        (by simpa [s] using congrArg Subtype.val h0)
  have hinf : ∀ i : ZMod 6, ∀ n : ℤ, n ≠ 0 → s i ^ n ≠ 1 := by
    intro i n hn heq
    exact g2LongHex_inf (by omega : (D : ℤ) ≠ 0) i n hn
      (by simpa [s, Subgroup.coe_zpow] using congrArg Subtype.val heq)
  obtain ⟨A, hA, hcard⟩ := heisenbergHexagon_exists_ravel hhex hinf
  have hsup : (Finset.univ.sup fun _ : ZMod 6 => ((D : ℤ)).natAbs) = D := by
    simp [Finset.sup_const]
  rw [hsup] at hcard
  have hlog : Nat.log 2 D ≤ Nat.log 2 (H.index ^ 6) := Nat.log_mono_right hDle6
  exact ⟨A, hA, by omega⟩

/-- No finite-index subgroup of `G₂(ℤ)` is diffuse (Headline 12). -/
theorem g2_finiteIndex_not_diffuse (H : Subgroup (G2 ℤ)) [H.FiniteIndex] :
    ¬ Collision.Diffuse H := by
  obtain ⟨A, hA, _⟩ := g2_finiteIndex_exists_ravel H
  exact not_diffuse_of_isRavel hA

end Collision.Chevalley.Proof
