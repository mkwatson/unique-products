module

public import Order.Binary.Detect
public import Order.Classification

/-! Norms of translations over the two cyclic factors. -/

@[expose] public section

namespace Cross
open Inversion
variable {G P : Type} [Group G] [Group P] [Finite P]

theorem long_of_ne [IsMulTorsionFree G] {a : G} (ha : a ≠ 1) : InfinitePowers a := by
  have ord (i j : ℕ) (h : i ≤ j) (e : a ^ i = a ^ j) : i = j := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add] at e
    have eq : a ^ d = 1 := mul_left_cancel (e.symm.trans (mul_one _).symm)
    rw [(pow_eq_one_iff.mp eq).resolve_left ha, add_zero]
  intro i j h
  rcases le_total i j with l | l
  · exact ord i j l h
  · exact (ord j i l h.symm).symm

/-- A central element of the kernel is fixed in every summand of the transfer. -/
theorem central [IsMulTorsionFree G] (π : G →* P) [IsMulCommutative π.ker]
    (onto : Function.Surjective π) [Finite (Abelianization G)]
    {t : G} (ht : π t = 1) (c : ∀ g, Commute t g) : t = 1 := by
  classical
  let _ := Fintype.ofFinite P
  let _ : CommGroup π.ker := { (inferInstance : Group π.ker) with mul_comm := mul_comm' }
  choose r sec using onto
  let C := Fibres.chart π r sec (AddEquiv.refl (Additive π.ker))
  let v := Additive.ofMul (⟨t, ht⟩ : π.ker)
  have fixed (p : P) : C.turn p v = v := by
    apply C.inj
    rw [C.turn_val, show C.tr v = t from rfl, (c _).inv_right.symm.eq,
      mul_assoc, inv_mul_cancel, mul_one]
  have h := C.transfer v
  simp only [fixed, Finset.sum_const, Finset.card_univ] at h
  have hv := (nsmul_eq_zero_iff.mp h).resolve_right Fintype.card_pos.ne'
  change C.tr v = 1
  rw [hv, C.tr_zero]

variable (π : G →* P) [IsMulCommutative π.ker]

omit [Finite P] in
theorem kernel_commute (u v : G) (hu : π u = 1) (hv : π v = 1) : Commute u v :=
  congrArg Subtype.val (mul_comm' (⟨u, hu⟩ : π.ker) ⟨v, hv⟩)

omit [Finite P] in
theorem same_action {t x y : G} (ht : π t = 1) (h : π x = π y)
    (q : Commute t x) : Commute t y := by
  have r := kernel_commute π _ (x⁻¹ * y) ht (by rw [map_mul, map_inv, h, inv_mul_cancel])
  simpa only [mul_inv_cancel_left] using q.mul_right r

omit [Finite P] in
theorem norm_fixed (a z g : G) (hz : π z = 1)
    (c : Commute (π g) (π a)) (q : Commute z g) (m : ℕ) :
    Commute ((z * a) ^ m * (a ^ m)⁻¹) g := by
  induction m generalizing g with
  | zero => simp
  | succ m ih =>
    have e : π (a⁻¹ * g * a) = π g := by
      rw [map_mul, map_mul, map_inv, mul_assoc, c.eq, inv_mul_cancel_left]
    have r := ih _ (by rwa [e]) (same_action π hz e.symm q)
    have t : Commute (a * ((z * a) ^ m * (a ^ m)⁻¹) * a⁻¹) g := by
      have w := congrArg (fun x => a * x * a⁻¹) r.eq
      change _ * _ = _ * _
      simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using w
    rw [pow_succ' (z * a), pow_succ' a, mul_inv_rev]
    simpa only [Commute, SemiconjBy, mul_assoc] using q.mul_left t

theorem norm_eq [IsMulTorsionFree G] (onto : Function.Surjective π)
    [Finite (Abelianization G)] (a b z : G)
    (hz : π z = 1) (bz : Commute z b)
    (c : Commute (π a) (π b))
    (span : ∀ p : P, ∃ i j : ℕ, p = π a ^ i * π b ^ j)
    (m : ℕ) (am : π a ^ m = 1) :
    (z * a) ^ m = a ^ m := by
  have ta : π (a ^ m) = 1 := by rwa [map_pow]
  have tb : π ((z * a) ^ m) = 1 := by rw [map_pow, map_mul, hz, one_mul, am]
  have nt : π ((z * a) ^ m * (a ^ m)⁻¹) = 1 := by rw [map_mul, map_inv, ta, tb, inv_one, one_mul]
  have ca : Commute ((z * a) ^ m * (a ^ m)⁻¹) a :=
    (same_action π tb (by rw [map_mul, hz, one_mul] : π (z * a) = π a)
      (Commute.pow_self _ _)).mul_left (Commute.pow_self _ _).inv_left
  have cb := norm_fixed π a z b hz c.symm bz m
  apply mul_inv_eq_one.mp
  apply central π onto nt
  intro g
  obtain ⟨i, j, h⟩ := span (π g)
  exact same_action π nt (by rw [map_mul, map_pow, map_pow, ← h])
    ((ca.pow_right i).mul_right (cb.pow_right j))

end Cross
