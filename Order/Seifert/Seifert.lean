module

public import Order.Seifert.Arithmetic
public import Order.Seifert.Farey
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.GCD.Basic

@[expose] public section

namespace Seifert
variable {G : Type*} [Group G] {h g x y z : G} {p q r a e c : ℕ}

lemma extractRoot (hc : Central h) (cop : Nat.Coprime a p) (rel : x ^ p = h ^ a) :
    ∃ s : G, s ^ p = h ∧ s ^ a = x := by
  let j := Nat.gcdA a p
  let k := Nat.gcdB a p
  have bez : (a : ℤ) * j + (p : ℤ) * k = 1 := by
    rw [show (a : ℤ) * j + (p : ℤ) * k = ↑(a.gcd p) from (Nat.gcd_eq_gcd_ab a p).symm,
        cop.gcd_eq_one]; rfl
  have powc (w : G) (i : ℤ) (n : ℕ) : (w ^ i) ^ n = (w ^ n) ^ i := by
    rw [← zpow_natCast, zpow_comm, zpow_natCast]
  have endpow (w : G) : (w ^ a) ^ j * (w ^ p) ^ k = w := by
    rw [← zpow_natCast w a, ← zpow_natCast w p, ← zpow_mul, ← zpow_mul, ← zpow_add, bez, zpow_one]
  refine ⟨x ^ j * h ^ k, ?_, ?_⟩
  · rw [((hc x).symm.zpow_zpow j k).mul_pow, powc, powc, rel, endpow]
  · rw [((hc x).symm.zpow_zpow j k).mul_pow, powc, powc, ← rel, endpow]

lemma Root.mono (rg : Root h g) (hc : Central h) {i j : ℕ} (le : i ≤ j) :
    Reach h (g ^ i) (g ^ j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  simpa [pow_add] using (((Reach.step rg).pow hc k).left (g ^ i))

/-- Cone lifts. The total product is supplied separately in the theorems below. -/
structure Fibres (h x y z : G) (p q r a e c : ℕ) : Prop where
  ppos : 0 < p
  qpos : 0 < q
  rpos : 0 < r
  aok : a < p
  hc : Central h
  hn : h ≠ 1
  ax : Nat.Coprime a p
  ey : Nat.Coprime e q
  cz : Nat.Coprime c r
  xp : x ^ p = h ^ a
  yq : y ^ q = h ^ e
  zr : z ^ r = h ^ c
  nc : ¬ Commute x y

namespace Fibres
variable (F : Fibres h x y z p q r a e c)
include F

theorem outer {d : ℤ} (hd : d ≤ 0) (rel : x * y * z = h ^ d) : ¬ UniqueProds G := by
  have pos {g : G} {n i : ℕ} (np : 0 < n) (co : i.Coprime n) (eq : g ^ n = h ^ i) :
      Reach h 1 g := by
    obtain ⟨s, hs, he⟩ := extractRoot F.hc co eq
    simpa [he] using (Reach.step (show Root h s from ⟨n, np, hs⟩)).pow F.hc i
  have nx := pos F.ppos F.ax F.xp
  have ny := pos F.qpos F.ey F.yq
  have nz := pos F.rpos F.cz F.zr
  have le : Reach h x (h ^ d) := by
    rw [← rel]
    simpa [mul_assoc] using (ny.mul F.hc nz).left x
  have neg : Reach h (h ^ d) 1 := by
    have hh : Root h h := ⟨1, by decide, pow_one _⟩
    rw [zpow_eq_inv_pow_natAbs h hd, inv_pow]
    simpa using ((Reach.step hh).pow F.hc d.natAbs).inv F.hc
  intro up
  have one := nx.antisymm F.hc F.hn up (le.trans neg)
  apply F.nc
  rw [← one]
  exact Commute.one_left _

theorem innerAt {u b v f : ℕ} (T : Bracket p q r a e c u b v f)
    (rel : x * y * z = h) : ¬ UniqueProds G := by
  obtain ⟨s, hs, hx⟩ := extractRoot F.hc F.ax F.xp
  obtain ⟨t, ht, hy⟩ := extractRoot F.hc F.ey F.yq
  obtain ⟨w, hw, hz⟩ := extractRoot F.hc F.cz F.zr
  have rs : Root h s := ⟨p, F.ppos, hs⟩
  have rt : Root h t := ⟨q, F.qpos, ht⟩
  have rw' : Root h w := ⟨r, F.rpos, hw⟩
  let P := x⁻¹ * h
  let Q := y⁻¹
  have wz : Q * P = z := by
    dsimp [P, Q]
    rw [← rel]; group
  have px : P = s ^ (p - a) := by
    apply mul_left_cancel (a := x)
    dsimp [P]
    rw [mul_inv_cancel_left, ← hx, ← pow_add, Nat.add_sub_of_le F.aok.le, hs]
  have B : Bounds h P Q (h ^ v) ((h ^ u)⁻¹) b f := by
    refine ⟨F.hc, F.hc.pow _, (F.hc.pow _).inv, ?_, ?_, ?_, T.bf, T.ff, T.coprime⟩
    · rw [wz]
      simpa [hz] using (Reach.step rw').pow F.hc c
    · rw [px, ← hs, ← pow_mul, ← pow_mul, Nat.mul_comm p v, hs]
      exact rs.mono F.hc T.high
    · change Reach h ((y⁻¹) ^ b) _
      rw [inv_pow]
      apply Reach.inv _ F.hc
      rw [← ht, ← hy, ← pow_mul, ← pow_mul, Nat.mul_comm q u, ht]
      exact rt.mono F.hc T.low
  have full : (h ^ v) ^ b * ((h ^ u)⁻¹) ^ f = h := by
    rw [inv_pow, ← pow_mul, ← pow_mul, T.det, pow_succ', mul_inv_cancel_right]
  have big : Reach h ((h ^ v) ^ b * ((h ^ u)⁻¹) ^ f) ((Q * P) ^ (b + f)) := by
    rw [full, wz, ← hz, ← pow_mul]
    simpa only [hw] using rw'.mono F.hc T.endpt
  have cq : Central (Q ^ q) := by
    change Central ((y⁻¹) ^ q)
    rw [inv_pow, F.yq]
    exact (F.hc.pow _).inv
  intro up
  have eq : Commute P Q := cycle F.hc F.hn up F.qpos cq (B.compare big)
  apply F.nc
  have eq' : Commute (P * h⁻¹) Q := eq.mul_left (F.hc.inv Q)
  dsimp [P, Q] at eq'
  rw [mul_inv_cancel_right, Commute.inv_left_iff, Commute.inv_right_iff] at eq'
  exact eq'

theorem inner (S : Sorted p q r a e c) (nr : ¬ Realizes p q r a e c) (rel : x * y * z = h) :
    ¬ UniqueProds G := by
  obtain ⟨_, _, _, _, T⟩ := bracket S nr
  exact F.innerAt T rel

/-- Fibre reversal keeps the lifts normalized and changes d to 3-d. -/
theorem flip (ap : 0 < a) (eq : e < q) (cr : c < r) :
    Fibres h⁻¹ (x * h⁻¹) (y * h⁻¹) (z * h⁻¹) p q r (p - a) (q - e) (r - c) := by
  have rev {g : G} {n i : ℕ} (hi : i < n) (hg : g ^ n = h ^ i) :
      (g * h⁻¹) ^ n = (h⁻¹) ^ (n - i) := by
    rw [(F.hc.inv g).symm.mul_pow, hg, inv_pow, inv_pow]
    apply mul_right_cancel (b := h ^ n)
    rw [inv_mul_cancel_right, show h ^ n = h ^ (n - i) * h ^ i
      by rw [← pow_add, Nat.sub_add_cancel hi.le],
        inv_mul_cancel_left]
  have shift (g k : G) : g * h⁻¹ * (k * h⁻¹) = g * k * (h⁻¹ * h⁻¹) := by
    rw [← mul_assoc, mul_assoc g, (F.hc.inv k).eq, ← mul_assoc, ← mul_assoc]
  refine ⟨F.ppos, F.qpos, F.rpos, by have := F.aok; omega, F.hc.inv,
    inv_ne_one.mpr F.hn, (Nat.coprime_self_sub_left F.aok.le).mpr F.ax,
    (Nat.coprime_self_sub_left eq.le).mpr F.ey, (Nat.coprime_self_sub_left cr.le).mpr F.cz,
    rev F.aok F.xp, rev eq F.yq, rev cr F.zr, ?_⟩
  intro comm
  have t := comm.eq
  rw [shift, shift] at t
  exact F.nc (mul_right_cancel t)

theorem reversed {d : ℤ} (rel : x * y * z = h ^ d) :
    x * h⁻¹ * (y * h⁻¹) * (z * h⁻¹) = (h⁻¹) ^ ((3 : ℤ) - d) := by
  calc
    _ = x * y * z * (h⁻¹) ^ 3 := by
      rw [mul_assoc x h⁻¹, ← mul_assoc h⁻¹, (F.hc.inv y).eq, ← mul_assoc x,
          ← mul_assoc, ← mul_assoc, mul_assoc _ h⁻¹ z, (F.hc.inv z).eq, ← mul_assoc,
          mul_assoc _ h⁻¹ z, (F.hc.inv z).eq]
      group
    _ = _ := by rw [rel]; group

/-- Orient and order the three pairs so that the inner test uses decreasing fractions
after normalization. There is no restriction on the integer d. -/
theorem allEuler (ap : 0 < a) (eq : e < q) (cr : c < r) {d : ℤ} (rel : x * y * z = h ^ d)
    (one : d = 1 → Sorted p q r a e c ∧ ¬ Realizes p q r a e c)
    (two : d = 2 → Sorted p q r (p - a) (q - e) (r - c) ∧
      ¬ Realizes p q r (p - a) (q - e) (r - c)) :
    ¬ UniqueProds G := by
  by_cases low : d ≤ 0
  · exact F.outer low rel
  by_cases d1 : d = 1
  · exact F.inner (one d1).1 (one d1).2 (by simpa [d1] using rel)
  have R := F.flip ap eq cr
  by_cases d2 : d = 2
  · exact R.inner (two d2).1 (two d2).2 (by
      rw [F.reversed rel, show (3 : ℤ) - d = 1 by omega, zpow_one])
  exact R.outer (by omega : (3 : ℤ) - d ≤ 0) (F.reversed rel)

end Fibres

end Seifert
