module

public import Order.Binary.Cut

/-! Projections onto two subgroup rings detect the identity component
and then detect a noncommuting geometric sum. -/

@[expose] public section
noncomputable section

namespace Cross
open Inversion MonoidAlgebra Coincide.Roots
variable {G : Type*} [Group G] {a b y z : G} {m n : ℕ} {S T : Subgroup G}

structure Marked (a y z : G) (m : ℕ) (T : Subgroup G) extends Leg a y z m where
  axis : y ∈ T
  other : z ∈ T
  order : ∀ i : ℕ, 0 < i → i < m → a ^ i ∉ T
  product : InfinitePowers (y * z ^ 2)

namespace Marked
variable (d : Marked a y z m T)
include d in
theorem pos : 0 < m := by
  by_contra! h
  have e := d.pow
  rw [Nat.eq_zero_of_le_zero h, pow_zero] at e
  exact d.long.ne_inv (by rw [← e, inv_one])

include d in
theorem slice {A : Side (D y) (D z)} (h : A.K = e a * geom (e a) m) :
    cut T A.α = D (y * z ^ 2) ∧ cut T A.k = D (y * z ^ 2) := by
  have cy := Inside.diff d.axis
  have cz := Inside.diff d.other
  have p : cut T A.K = e y := by
    rw [h, cut_series d.pos d.order (by rw [d.pow]; exact d.axis), d.pow]
  have f : Commute (D z) (e y) :=
    (Commute.one_left _).sub_left (d.yz.symm.map _)
  have v : D y + e y * D z ^ 2 = D (y * z ^ 2) := by
    let : CharP (RingG G) 2 := binaryChar
    have c : (2 : RingG G) = 0 := by rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
    unfold D e
    rw [map_mul, map_pow, CharTwo.sub_eq_add _ (of (ZMod 2) G z), (Commute.one_left _).add_sq,
      one_pow, c, zero_mul, zero_mul, add_zero, mul_add, mul_one, ← add_assoc, sub_add_cancel,
      CharTwo.sub_eq_add]
  rw [Side.α, Side.k, map_add, map_add, cy.fixed, cz.right, cz.left, (cz.pow _).right, p, f.eq]
  exact ⟨by rw [mul_assoc, ← pow_two]; exact v, v⟩

include d in
theorem outside (hz : InfinitePowers z) {K : RingG G}
    (h : K = e a * geom (e a) m) : ¬ Commute K (e z) := by
  intro ck
  have cg : Commute (geom (e a) m) (e z) := by
    have r : D y + K = geom (e a) m := by
      have r : (1 - e a) * geom (e a) m = D y := by
        rw [geom, mul_neg_geom_sum, e, ← map_pow, d.pow]; rfl
      rw [← r, h, sub_mul, one_mul, sub_add_cancel]
    rw [← r]
    exact ((Commute.one_left _).sub_left (d.yz.map _)).add_left ck
  have r : (1 - e a) * geom (e a) m = D y := by
    rw [geom, mul_neg_geom_sum, e, ← map_pow, d.pow]; rfl
  have reg : IsLeftRegular (D y) := (diffReg _ d.long).left
  rw [← r] at reg
  rw [h, (gcom (Commute.refl (e a)) m).symm.eq] at ck
  have az : Commute a z := of_injective (R := ZMod 2)
    (by rw [map_mul, map_mul]; exact (commute_cancel_left reg.of_mul cg ck).eq)
  have q := d.alt
  rw [(az.symm.pow_left 2).mul_pow, d.pow, ← pow_mul] at q
  have eq : z ^ (2 * m) = z ^ 0 := by
    rw [pow_zero]; exact mul_right_cancel (q.trans (one_mul y).symm)
  exact (Nat.mul_pos (by decide : 0 < 2) d.pos).ne' (hz eq)

end Marked

theorem mono_inside (A : Side (D y) (D z)) (B : Side (D z) (D y))
    {g : G} {r : ZMod 2} (h : A.U B = single g r) (py : y ∈ S) (pz : z ∈ S) :
    Inside S (A.U B) := by
  have t : ∀ u : RingG G, aug (cut S (A.α * u)) = 0 := by
    intro u
    rw [Side.α, add_mul, mul_assoc, mul_assoc, map_add, (Inside.diff py).left,
      (Inside.diff pz).left, map_add, map_mul, map_mul, aug_D, aug_D, zero_mul, zero_mul, zero_add]
  rw [h]
  apply inside_of_single
  rw [← h, Side.U, mul_assoc (D z * A.K), mul_assoc (D z), mul_assoc _ A.I, mul_assoc A.α,
    map_add, map_sub, (Inside.diff pz).left, map_add, map_sub, cut_one, map_one, map_mul,
    aug_D, t, zero_mul, sub_zero, add_zero]

theorem compare_terms (A : Side (D y) (D z)) (hyz : Commute y z)
    (hy : InfinitePowers y) (hz : InfinitePowers z)
    (h : D (z * y ^ 2) * A.k = A.α * D (z * y ^ 2)) : Commute A.K (e z) := by
  let : CharP (RingG G) 2 := binaryChar
  have p : D (z * y ^ 2) = D z + e z * D y ^ 2 := by
    have c : (2 : RingG G) = 0 := by rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
    unfold D e
    rw [map_mul, map_pow, CharTwo.sub_eq_add _ (of (ZMod 2) G y), (Commute.one_left _).add_sq,
      one_pow, c, zero_mul, zero_mul, add_zero, mul_add, mul_one, ← add_assoc, sub_add_cancel,
      CharTwo.sub_eq_add]
  rw [p, add_mul, mul_add, A.shift] at h
  have m : Commute (D y) (e z) := (Commute.one_left _).sub_left (hyz.map _)
  have k : Commute (D y) A.k := (Commute.refl _).add_right
    (A.ck.mul_right (A.yz.pow_right 2))
  have s := add_left_cancel h
  rw [mul_assoc, (k.pow_left 2).eq, ← mul_assoc, ← mul_assoc] at s
  have g := (IsRegular.pow 2 (diffReg _ hy)).right s
  change e z * A.k = A.α * e z at g
  have zz : Commute (D z) (e z) := (Commute.one_left _).sub_left (Commute.refl _)
  rw [Side.k, Side.α, mul_add, add_mul, m.eq, pow_two, ← mul_assoc, ← mul_assoc,
    mul_assoc (D z * A.K), zz.eq, ← mul_assoc] at g
  have q := (diffReg _ hz).right (add_left_cancel g)
  change e z * A.K * D z = D z * A.K * e z at q
  unfold D at q
  rw [mul_sub, sub_mul, mul_one, one_mul, sub_mul] at q
  rw [sub_left_inj] at q
  exact q.symm

theorem double (d : Marked a y z m T) (f : Marked b z y n S) (ha : a ∈ S) :
    ∃ u v : RingG G, u * v = 1 ∧ v * u = 1 ∧ ∀ g c, u ≠ single g c := by
  obtain ⟨A, p⟩ := d.toLeg.side
  obtain ⟨B, q⟩ := f.toLeg.side
  refine ⟨A.U B, B.U A, A.pair B, B.pair A, ?_⟩
  intro g c eq
  have us := mono_inside A B eq f.other f.axis
  have ut := mono_inside A B eq d.axis d.other
  have ink : Inside S A.K := by
    rw [p]
    exact (Inside.basic ha).mul ((Inside.basic ha).series m)
  have ik : Inside S A.k :=
    (Inside.diff f.other).add (ink.mul ((Inside.diff f.axis).pow 2))
  have ia : Inside S A.α := (Inside.diff f.other).add
    (((Inside.diff f.axis).mul ink).mul (Inside.diff f.axis))
  have side := congrArg (cut S) (A.identity B)
  rw [Side.H, Side.H, us.left, ik.right, ia.left, (f.slice q).1, (f.slice q).2] at side
  have top := congrArg (cut T) side
  have ij : Inside T (D (z * y ^ 2)) := Inside.diff (T.mul_mem d.other (T.pow_mem d.axis 2))
  rw [ut.left, ij.left, ij.right, (d.slice p).1, (d.slice p).2] at top
  have com : Commute (D (y * z ^ 2)) (D (z * y ^ 2)) := by
    have y0 := d.yz
    have v : Commute (y * z ^ 2) (z * y ^ 2) :=
      (y0.mul_right (Commute.self_pow _ _)).mul_left
        ((Commute.pow_self _ _).mul_right ((y0.symm.pow_left _).pow_right _))
    exact (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (v.map _))
  rw [com.eq] at top
  have t : A.U B = 1 := ((diffReg _ f.product).mul (diffReg _ d.product)).right
    (top.trans (one_mul _).symm)
  rw [t, one_mul] at side
  exact d.outside f.long p (compare_terms A d.yz d.long f.long side)

end Cross
