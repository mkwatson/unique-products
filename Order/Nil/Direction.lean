module

public import Order.Nil.Integral

@[expose] public section

namespace Nil.Glide
open Inversion
variable {G : Type*} [Group G] (d : Glide G)
local notation "z" => (d.c * d.c)
local notation "a" => ((d.p : ℤ) - 1)

theorem zyG : Commute z d.y := by
  have j := (show SemiconjBy d.c d.y d.y⁻¹ from d.flip)
  have v := j.inv_right
  rw [inv_inv] at v
  exact v.mul_left j

theorem zInj {g : G} (p : InfinitePowers g) {i j : ℤ} (h : g ^ i = g ^ j) : i = j := by
  let n := max (-i) (-j)
  have r : g ^ (i + n).toNat = g ^ (j + n).toNat := by
    rw [← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg (by unfold n; omega),
      Int.toNat_of_nonneg (by unfold n; omega), zpow_add, zpow_add, h]
  have := p r
  unfold n at *
  omega

def coord (i j : ℤ) := z ^ i * d.y ^ j

theorem cacts (i j : ℤ) : SemiconjBy d.c (d.coord i j) (d.coord i (-j)) := by
  have f := (show SemiconjBy d.c d.y d.y⁻¹ from d.flip).zpow_right j
  rw [inv_zpow, ← zpow_neg] at f
  exact SemiconjBy.mul_right (((Commute.refl d.c).mul_right (.refl _)).zpow_right i) f

theorem coordInj {i j k l : ℤ} (q : d.coord i j = d.coord k l) : i = k ∧ j = l := by
  have u : d.coord i (-j) = d.coord k (-l) := by
    apply mul_right_cancel (b := d.c)
    rw [← (d.cacts i j).eq, ← (d.cacts k l).eq, q]
  have dbl (m n : ℤ) : d.coord m n * d.coord m (-n) = z ^ (m + m) := by
    unfold coord
    rw [mul_assoc, ← mul_assoc (d.y ^ n), ((d.zyG.zpow_left m).zpow_right n).symm.eq,
      mul_assoc _ (d.y ^ n), ← zpow_add (d.y), add_neg_cancel, zpow_zero, mul_one, ← zpow_add]
  have h := zInj d.longZ (show z ^ (i + i) = z ^ (k + k) by rw [← dbl i j, ← dbl k l, q, u])
  have p : i = k := by omega
  subst k
  exact ⟨rfl, zInj d.longY (mul_left_cancel q)⟩

theorem bacts (i j : ℤ) : SemiconjBy d.b (d.coord i j) (d.coord (-i) (a * i + j)) := by
  have b : SemiconjBy d.b z (z⁻¹ * d.y ^ a) := by
    have q : d.b * z * d.b = d.y ^ d.p * z⁻¹ := by rw [← d.second]; group
    have p : d.y ^ a = d.y ^ d.p * d.y⁻¹ := by rw [zpow_sub, zpow_natCast, zpow_one]
    change d.b * z = z⁻¹ * d.y ^ a * d.b
    apply mul_right_cancel (b := d.b)
    rw [q, mul_assoc _ d.b, d.sq, p, mul_assoc, inv_mul_cancel_right,
        (d.zyG.inv_left.pow_right _).eq]
  have h := (b.zpow_right i).mul_right (d.byG.zpow_right j)
  rw [(d.zyG.inv_left.zpow_right a).mul_zpow, inv_zpow, ← zpow_neg, ← zpow_mul,
    mul_assoc, ← zpow_add] at h
  exact h

theorem yacts (i j : ℤ) : Commute d.y (d.coord i j) :=
  (d.zyG.symm.zpow_right i).mul_right ((Commute.refl _).zpow_right j)

theorem changes {i j k l : ℤ} {w : G} (f : SemiconjBy w (d.coord i j) (d.coord k l))
    (different : i ≠ k ∨ j ≠ l) : Moves (d.coord i j) w := by
  intro n m eq
  let r : ℤ := (n : ℤ) - m
  have h : (d.coord k l) ^ r = (d.coord i j) ^ r := by
    apply mul_right_cancel (b := w)
    rw [← (f.zpow_right r).eq]
    unfold r
    rw [zpow_sub, zpow_natCast, zpow_natCast]
    let v := d.coord i j
    change (w * v ^ n)⁻¹ * v ^ n = (w * v ^ m)⁻¹ * v ^ m at eq
    change w * (v ^ n * (v ^ m)⁻¹) = v ^ n * (v ^ m)⁻¹ * w
    calc
      _ = w * v ^ n * ((w * v ^ m)⁻¹ * v ^ m) * (v ^ m)⁻¹ * w := by group
      _ = _ := by rw [← eq]; group
  have prod (s t : ℤ) : (d.coord s t) ^ r = d.coord (s * r) (t * r) := by
    unfold coord
    rw [((d.zyG.zpow_left _).zpow_right _).mul_zpow, zpow_mul, zpow_mul]
  rw [prod, prod] at h
  obtain ⟨p, q⟩ := d.coordInj h
  by_contra ne
  have nr : r ≠ 0 := by unfold r; omega
  exact different.elim (fun e => e (mul_right_cancel₀ nr p.symm))
    (fun e => e (mul_right_cancel₀ nr q.symm))

theorem direction (hp : 1 < d.p) : d.Direction (d.coord 2 (-a)) := by
  have cy := (d.yacts 2 (-a)).symm
  have cz : Commute (d.coord 2 (-a)) z :=
    ((Commute.refl _).zpow_left _).mul_left (d.zyG.symm.zpow_left _)
  have b := d.bacts 2 (-a)
  have c := d.cacts 2 (-a)
  have bc := (d.bacts _ _).mul_left c
  have cb := (d.cacts _ _).mul_left b
  have cbc := (d.cacts _ _).mul_left bc
  have flip := b.mul_left (show SemiconjBy z (d.coord 2 (-a)) _ from cz.symm)
  have f : d.coord (-2) (a * 2 + -a) = (d.coord 2 (-a))⁻¹ := by
    unfold coord
    rw [mul_inv_rev, ← zpow_neg, ← zpow_neg, ((d.zyG.zpow_left _).zpow_right _).symm.eq]
    congr 2
    omega
  rw [f] at flip
  refine ⟨cy, cz, flip, d.changes b (by omega), ?_, ?_, d.changes bc (by omega),
    d.changes c (by omega), ?_⟩
  · rw [mul_assoc, mul_assoc]
    exact d.changes (SemiconjBy.mul_left (d.yacts _ _) cbc) (by omega)
  · exact d.changes (SemiconjBy.mul_left (d.yacts _ _) c) (by omega)
  · rw [mul_assoc]
    exact d.changes (SemiconjBy.mul_left (d.yacts _ _) cb) (by omega)

theorem allRings (R : Type*) [Ring R] [Nontrivial R] (hp : 1 < d.p) :
    TraceUnit R ((d.y ^ d.p) ^ 9) := d.integral R (d.direction hp)

end Nil.Glide
