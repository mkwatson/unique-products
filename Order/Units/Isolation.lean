module

public import Order.Units.Mixing

/-! Remove a finite list of nonzero displacement modes, one at a time.
Only the differences from the distinguished mode need to be regular. -/

@[expose] public section
noncomputable section

namespace Coincide.Roots
open Inversion MonoidAlgebra Finset

theorem isolate {B : Type*} [Ring B] (s : Finset ℕ) (z : B) (r : ℕ → B)
    (zr : ∀ i, Commute z (r i)) (rr : ∀ i j, Commute (r i) (r j))
    (reg : ∀ i ∈ s, IsRightRegular (z - r i))
    (e : B) (t : ℕ → B) (ce : Commute e z)
    (ct : ∀ i ∈ s, SemiconjBy (t i) (r i) z)
    (eq : e + ∑ i ∈ s, t i = 0) : e = 0 := by
  induction s using Finset.induction_on generalizing e t with
  | empty => simpa using eq
  | @insert j s hj ih =>
    have h := ct j (mem_insert_self _ _)
    rw [sum_insert hj] at eq
    apply (reg j (mem_insert_self _ _)).mul_right_eq_zero_iff.mp
    apply ih (fun i hi => reg i (mem_insert_of_mem hi)) _
      (fun i => z * t i - t i * r j)
      (ce.mul_left ((Commute.refl z).sub_left (zr j).symm))
    · intro i hi
      have p := ct i (mem_insert_of_mem hi)
      exact ((show SemiconjBy z z z from Commute.refl z).mul_left p).sub_left
        (p.mul_left (rr j i))
    · rw [sum_sub_distrib, ← mul_sum, ← sum_mul, mul_sub, ce.eq]
      have a := congrArg (fun x => z * x - x * r j) eq
      simpa only [mul_add, add_mul, h.eq, mul_zero, zero_mul, sub_self,
        add_sub_add_comm, zero_add] using a

variable {G : Type*} [Group G]

/-- Data in addition to the two roots. The list r starts at the
conjugate by a, not the identity. -/
structure Orbit (d : Roots G) where
  b : G
  w : G
  r : ℕ → G
  sq : b * b = d.y
  turn : w * b * w = b
  wc : Commute w d.c
  wy : Commute w d.y
  aw : ¬ Commute d.a w
  lift : ∀ i, d.a ^ (i + 1) * r i = d.z * d.a ^ (i + 1)
  rz : ∀ i, Commute d.z (r i)
  rr : ∀ i j, Commute (r i) (r j)
  rw' : ∀ i, Commute w (r i)
  ry : ∀ i, Commute d.y (r i)
  long : ∀ i < d.n - 1, InfinitePowers (d.z⁻¹ * r i)
  diag : InfinitePowers (d.y * d.z)

variable (R : Type*) [Ring R] (d : Roots G)
local notation "ι" => of R G
local notation "A" => ι d.a
local notation "Y" => ι d.y
local notation "V" => ι (d.y⁻¹)
local notation "Z" => ι d.z
local notation "M" => MonoidAlgebra R G

theorem sigma_comm {a : M} (s : Split Y V a) : Commute a (d.σ R) := by
  rw [d.σeq R]
  exact ((Commute.one_right _).add_right (Commute.one_right _)).sub_right s.symmPoly

theorem sigma_reg : IsRegular (d.σ R) := by
  have e : 1 - V = -(V * (1 - Y)) := by rw [mul_sub, d.vy R, mul_one, neg_sub]
  unfold σ
  rw [e]
  have reg := (monoReg R d.y⁻¹).mul (diffReg R d.longY)
  apply (diffReg R d.longY).mul
  constructor
  · intro a b h; exact reg.left (by simpa only [neg_mul, neg_inj] using h)
  · intro a b h; exact reg.right (by simpa only [mul_neg, neg_inj] using h)

theorem rho_decompose :
    d.ρ R = 1 - Y * Z + ∑ i ∈ range (d.n - 1), A ^ (i + 1) * (1 - Z) := by
  have h : geom A d.n * A = (∑ i ∈ range (d.n - 1), A ^ (i + 1)) + Y := by
    unfold geom
    rw [sum_mul]
    simp only [← pow_succ]
    nth_rw 1 [← Nat.sub_add_cancel d.degree]
    rw [sum_range_succ, Nat.sub_add_cancel d.degree, d.an R]
  rw [d.expand R, h, ← sum_mul]
  noncomm_ring

variable {d} (u : Orbit d)
local notation "W" => ι u.w

theorem Orbit.wz : Commute u.w d.z := by
  rw [← d.top]; exact u.wc.pow_right _

theorem Orbit.movement [Nontrivial R] : ¬Commute (d.ρ R) W := by
  intro h
  rw [d.expand R] at h
  let P := geom A d.n
  have cD : Commute (1 - Y) W := (Commute.one_left _).sub_left (u.wy.symm.map _)
  have x : Commute (P * A) W := by
    apply commute_cancel (diffReg R d.longZ).right
      ((Commute.one_left _).sub_left (u.wz.symm.map _))
    simpa only [add_sub_cancel_left] using h.sub_left cD
  have pe : P * (1 - A) = 1 - Y := by unfold P geom; rw [geom_sum_mul_neg, d.an R]
  have pf : (1 - A) * P = 1 - Y := by unfold P geom; rw [mul_neg_geom_sum, d.an R]
  have pc : Commute P W := by
    rw [mul_sub, mul_one] at pe
    have k := cD.add_left x
    rw [← pe, sub_add_cancel] at k
    exact k
  have reg := (diffReg R d.longY).left
  rw [← pf] at reg
  have eq := (commute_cancel_left reg.of_mul pc x).eq
  rw [← map_mul, ← map_mul] at eq
  exact u.aw (of_injective (R := R) eq)

def Orbit.P : M := d.ρ R * W * d.ρ' R

theorem Orbit.obstruction [Nontrivial R] : ¬Commute (u.P R) Z := by
  intro hp
  let D := 1 - Y * Z
  let F := fun i : ℕ => A ^ (i + 1) * (1 - Z)
  let T := W * d.σ R
  have rd : IsRightRegular D := by
    have h := (diffReg R u.diag).right
    rw [map_mul] at h; exact h
  have cd : Commute D Z :=
    (Commute.one_left _).sub_left (((d.yz.map ι)).mul_left (Commute.refl _))
  have ct (g : G) (hw : Commute u.w g) (hy : Commute d.y g) : Commute T (ι g) :=
    (hw.map ι).mul_left ((d.sigma_comm R (even (hy.symm.map _) (hy.symm.inv_right.map _))).symm)
  have eq : u.P R * d.ρ R = d.ρ R * T := by
    rw [P, mul_assoc _ (d.ρ' R), d.mr R, mul_assoc]
  have r : u.P R * D - D * T = 0 := by
    apply isolate (range (d.n - 1)) Z (fun i => ι (u.r i))
      (fun i => (u.rz i).map _) (fun i j => (u.rr i j).map _)
      _ _ (fun i => u.P R * F i - F i * T)
      ((hp.mul_left cd).sub_left (cd.mul_left (ct _ u.wz d.yz)))
    · intro i hi
      have a : SemiconjBy (A ^ (i + 1)) (ι (u.r i)) Z := by
        rw [← map_pow]
        exact (show SemiconjBy (d.a ^ (i + 1)) (u.r i) d.z from u.lift i).map _
      have f : SemiconjBy (F i) (ι (u.r i)) Z :=
        a.mul_left ((Commute.one_left _).sub_left ((u.rz i).map ι))
      exact ((show SemiconjBy (u.P R) Z Z from hp).mul_left f).sub_left
        (f.mul_left (ct _ (u.rw' i) (u.ry i)))
    · rw [sum_sub_distrib, ← mul_sum, ← sum_mul _ F T, sub_add_sub_comm,
        ← mul_add, ← add_mul]
      change u.P R * (1 - Y * Z + ∑ i ∈ range (d.n - 1), A ^ (i + 1) * (1 - Z)) -
        (1 - Y * Z + ∑ i ∈ range (d.n - 1), A ^ (i + 1) * (1 - Z)) * T = 0
      rw [← d.rho_decompose R, eq, sub_self]
    · intro i hi
      have q := ((monoReg R d.z).mul (diffReg R (u.long i (mem_range.mp hi)))).right
      rw [mul_sub, mul_one, ← map_mul, mul_inv_cancel_left] at q
      exact q
  have dt : Commute D T := by
    have ty := ct d.y u.wy (.refl _)
    exact (Commute.one_left _).sub_left (ty.symm.mul_left (ct _ u.wz d.yz).symm)
  have pt : u.P R = T := rd ((sub_eq_zero.mp r).trans dt.eq)
  have pc : Commute (d.ρ R) T := (eq.symm.trans (congrArg (· * d.ρ R) pt))
  exact u.movement R (commute_cancel (d.sigma_reg R).right
    (d.sigma_comm R (even (d.ry R) (d.rv R))).symm pc.symm |>.symm)

end Coincide.Roots
end
