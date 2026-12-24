module

public import Order.Join

/-! A finite thickening. An exposed pair can be used everywhere
after multiplying the right factor by a sufficiently large lattice ball. -/

@[expose] public section

namespace Odd
noncomputable section
open Finset

variable {rlen : ℕ} {P H C : Type} [Fintype P] [DecidableEq P]
    [AddCommGroup H] [Fintype H] [DecidableEq H] [AddCommGroup C]

/-- The integer pairing of a linear functional with a lattice vector. -/
def dot (q : P → ℤ) : (P → ℤ) →+ ℤ where
  toFun v := ∑ i, q i * v i
  map_zero' := by simp
  map_add' := by intro x y; simp [mul_add, sum_add_distrib]

/-- The squared Euclidean length of the coefficient vector. -/
def energy (q : P → ℤ) : ℤ := dot q q

omit [DecidableEq P] in
theorem energy_add (q v : P → ℤ) :
    energy (q + v) = energy q + 2 * dot q v + energy v := by
  simp only [energy, dot, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply,
    mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

omit [DecidableEq P] in
theorem energy_le (q : P → ℤ) (a : ℤ) (h : ∀ i, |q i| ≤ a) :
    energy q ≤ Fintype.card P * a ^ 2 := by
  calc
    _ ≤ ∑ _i : P, a ^ 2 := by
      apply sum_le_sum
      intro i _
      nlinarith [sq_abs (q i), abs_nonneg (q i), h i]
    _ = _ := by simp

theorem finite_ball (B : ℤ) : {q : P → ℤ | energy q ≤ B}.Finite := by
  classical
  refine (Set.finite_Icc (fun _ : P => -B) (fun _ : P => B)).subset ?_
  intro q h
  have le (i : P) : q i * q i ≤ B :=
    (single_le_sum (f := fun j => q j * q j) (fun j _ => mul_self_nonneg _) (mem_univ i)).trans h
  constructor
  · intro i
    change -B ≤ q i
    have hr := le i
    by_cases d : q i < 0
    · nlinarith [show q i ≤ -1 by omega]
    nlinarith [sq_nonneg (q i)]
  · intro i
    change q i ≤ B
    have hr := le i
    by_cases d : 0 < q i
    · nlinarith [show 1 ≤ q i by omega]
    nlinarith [sq_nonneg (q i)]

variable {F : Frame H (P → ℤ) C} {D E : Rotor F rlen}

omit [Fintype H] [DecidableEq H] in
theorem coord_bound (c : Control D E) :
    ∃ u : ℕ, ∀ q : P → ℤ, dot q ≠ 0 → ∀ i, |q i| ≤ u * c.size (dot q) := by
  let base (i : P) := fun j : P => if j = i then (1 : ℤ) else 0
  obtain ⟨u, hu⟩ := c.uniform (fun p : P × Bool => if p.2 then base p.1 else -base p.1)
  refine ⟨u, fun q h i => abs_le.mpr ⟨?_, ?_⟩⟩
  · have e := hu (dot q) h (i, false)
    have t : dot q (base i) = q i := by simp [dot, base]
    simp only [Bool.false_eq_true, ↓reduceIte, map_neg, t] at e
    omega
  · have t : dot q (base i) = q i := by simp [dot, base]
    simpa only [↓reduceIte, t] using hu (dot q) h (i, true)

omit [Fintype H] [DecidableEq H] in
/-- A radius chosen once, before the cell or the direction is known. -/
theorem radius [Nonempty P] (c : Control D E) {J : Type} [Fintype J] (diff : J → P → ℤ) :
    ∃ B : ℤ, 0 ≤ B ∧ ∀ q : P → ℤ, energy q ≤ B →
      ∃ L : (P → ℤ) →+ ℤ, L ≠ 0 ∧ ∀ j, L (diff j) + c.size L ≤ 0 →
        energy (q + diff j) ≤ B := by
  obtain ⟨u, hu⟩ := coord_bound c
  let b := (univ.sup fun j => (energy (diff j)).toNat : ℕ)
  have hb (j) : energy (diff j) ≤ b := by
    have t := le_sup (s := univ) (f := fun j => (energy (diff j)).toNat) (mem_univ j)
    change (energy (diff j)).toNat ≤ b at t
    omega
  let B : ℤ := (Fintype.card P : ℤ) * ((u : ℤ) * b) ^ 2 + b
  have bb : (b : ℤ) ≤ B := le_add_of_nonneg_left (by positivity)
  refine ⟨B, by omega, fun q h => ?_⟩
  by_cases z : dot q = 0
  · obtain ⟨i⟩ := ‹Nonempty P›
    let L : (P → ℤ) →+ ℤ := { toFun := fun x => x i, map_zero' := rfl, map_add' := by intros; rfl }
    have ne : L ≠ 0 := by
      intro e
      have h1 : (1 : ℤ) = 0 := congrArg (fun f : (P → ℤ) →+ ℤ => f (fun _ => 1)) e
      contradiction
    refine ⟨L, ne, fun j _ => ?_⟩
    rw [energy_add, show energy q = 0 by simp [energy, z], z]
    simpa using (hb j).trans bb
  refine ⟨dot q, z, fun j hj => ?_⟩
  rw [energy_add]
  have pos := c.pos _ z
  have bj := hb j
  by_cases hi : b ≤ c.size (dot q)
  · omega
  have small := energy_le q ((u : ℤ) * b) fun i =>
    (hu q z i).trans (mul_le_mul_of_nonneg_left (le_of_not_ge hi) (by positivity))
  unfold B
  omega

theorem witness [Nonempty P] (D E : Rotor F rlen)
    (hd : F.grade D.v = F.mark D.d) (he : F.grade E.v = -F.mark E.d)
    (c : Control D E) :
    ∃ A B : Finset F.Point, A.Nonempty ∧ B.Nonempty ∧ A.card ≤ Fintype.card H * ((rlen + 1) * (rlen
        + 1)) ∧
      ∀ a ∈ A, ∀ b ∈ B, ¬UniqueMul A B a b := by
  classical
  obtain ⟨N, M, hitAll⟩ := joined D E c
  let s : Ticket H rlen → H := col E.d
  let z := shift D E N M
  let a (h : H) (i : CardIndex rlen) : F.Point := ⟨h, W D E N h 0 i, by
    simpa using W_grade D E hd he N h 0 i⟩
  let b (j : Ticket H rlen) : F.Point := ⟨s j, z j, shift_grade D E hd he N M j⟩
  let left (k : H) (j : Ticket H rlen) i := a (k - s j) i
  let out k j i := W D E N k (s j) i + z j
  have calcZ (k j i) : (left k j i * b j).z = out k j i := by
    change F.R (s j) (W D E N (k - s j) 0 i) + z j = _
    rw [← W_add, sub_add_cancel, zero_add]
  have calcH (k j i) : (left k j i * b j).h = k := sub_add_cancel _ _
  have ok (k j i) : F.grade (out k j i) = F.mark k := by
    rw [← calcZ, Frame.Point.ok, calcH]
  let diff (p : H × Ticket H rlen × CardIndex rlen × Ticket H rlen × CardIndex rlen) :=
    out p.1 p.2.1 p.2.2.1 - out p.1 p.2.2.2.1 p.2.2.2.2
  obtain ⟨R, hR, step⟩ := radius c diff
  let ball := {q : P → ℤ | energy q ≤ R ∧ F.grade q = 0}
  have fin : ball.Finite := (finite_ball R).subset fun q hq => hq.1
  let _ := fin.fintype
  let tr (q : ball) : F.Point := ⟨0, q.val, by rw [q.prop.2, F.origin]⟩
  let A := univ.image fun p : H × CardIndex rlen => a p.1 p.2
  let B := univ.image fun p : Ticket H rlen × ball => b p.1 * tr p.2
  have inA (h i) : a h i ∈ A := mem_image_of_mem _ (mem_univ (h, i))
  have inB (j q) : b j * tr q ∈ B := mem_image_of_mem _ (mem_univ (j, q))
  have sumH (k j i) (q : ball) : (left k j i * (b j * tr q)).h = k := by
    rw [← mul_assoc, Frame.mul_h, calcH]; exact add_zero _
  have sumZ (k j i) (q : ball) : (left k j i * (b j * tr q)).z = out k j i + q.val := by
    rw [← mul_assoc, Frame.mul_z, calcZ]
    change F.R 0 _ + _ = _
    rw [F.id]
  have repeatCell (k j i) (q : ball) : ¬UniqueMul A B (left k j i) (b j * tr q) := by
    obtain ⟨L, nz, small⟩ := step q.val q.prop.1
    obtain ⟨u, ⟨p, t, l, v, ne, ep, et⟩, up⟩ := hitAll L nz k j i
    change s p ≠ s t at ne
    change out k p l = u at ep
    change out k t v = u at et
    let w := out k j i - u
    have hw : q.val + w ∈ ball := by
      constructor
      · rcases up with eq | big
        · change u = out k j i at eq
          simpa [w, eq] using q.prop.1
        · change L (out k j i) + c.size L ≤ L u at big
          unfold w
          rw [← ep]
          apply small (k, j, i, p, l)
          change L (out k j i - out k p l) + c.size L ≤ 0
          rw [map_sub, ep]
          omega
      · simp only [w, map_add, map_sub, q.prop.2, ← ep, ok, sub_self, zero_add]
    let y : ball := ⟨_, hw⟩
    intro un
    have same (f g) (e : out k f g = u) : s f = s j := by
      have eq : left k f g * (b f * tr y) = left k j i * (b j * tr q) := by
        apply Frame.Point.ext
        · rw [sumH, sumH]
        rw [sumZ, sumZ, e]
        change u + (q.val + (out k j i - u)) = _
        abel
      have e' := (un (inA (k - s f) g) (inB f y) eq).2
      have heq := congrArg Frame.Point.h e'
      change s f + 0 = s j + 0 at heq
      exact add_right_cancel heq
    exact ne ((same p l ep).trans (same t v et).symm)
  refine ⟨A, B, ⟨_, inA 0 default⟩, ⟨_, inB (.inr (0, false)) ⟨0, by simp [ball, energy, hR]⟩⟩, ?_,
      ?_⟩
  · exact card_image_le.trans (by simp [CardIndex, Slot])
  intro x hx y hy
  obtain ⟨⟨h, i⟩, _, rfl⟩ := mem_image.mp hx
  obtain ⟨⟨j, q⟩, _, rfl⟩ := mem_image.mp hy
  simpa only [left, add_sub_cancel_right] using repeatCell (h + s j) j i q

end

end Odd
