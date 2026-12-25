module

public import Order.Manifold.TwoCones

/-! Lifting complementary factors across a regular denominator. -/

@[expose] public section

namespace Geo
open MonoidAlgebra Inversion
noncomputable section

section Algebra
variable {A : Type*} [Ring A] {K J N S W B : A}

def liftFactor (K J S W : A) := S + K * W * J

lemma lift_step (kj : K * J = N) (jk : J * K = N)
    (eq : B = S + W * N) (comm : Commute S K) :
    liftFactor K J S W * N = K * B * J := by
  unfold liftFactor
  rw [eq, mul_add K, add_mul, add_mul, ← comm.eq, mul_assoc S, kj,
    mul_assoc (K * W) J, show J * N = N * J by rw [← kj, ← mul_assoc, jk, kj],
    ← mul_assoc (K * W), mul_assoc K W]

lemma lift_pair {S' W' B' P : A} (kj : K * J = N) (jk : J * K = N)
    (reg : IsRightRegular N) (eq : B = S + W * N) (comm : Commute S K)
    (eq' : B' = S' + W' * N) (comm' : Commute S' K)
    (cp : Commute P K) (cn' : Commute B' N) (prod : B * B' = P) :
    liftFactor K J S W * liftFactor K J S' W' = P := by
  have k : N * K = K * N := by rw [← kj, mul_assoc, jk, kj]
  have a := lift_step kj jk eq comm
  have b := lift_step kj jk eq' comm'
  apply reg
  apply reg
  change liftFactor K J S W * liftFactor K J S' W' * N * N = P * N * N
  have e : K * B' * J * N = N * (K * B' * J) := by
    rw [mul_assoc (K * B') J, show J * N = N * J by rw [← kj, ← mul_assoc, jk, kj],
      ← mul_assoc (K * B'), mul_assoc K B', cn'.eq, ← mul_assoc K N, ← k, ← mul_assoc, ← mul_assoc]
  have h : K * B * J * (K * B' * J) = P * N * N := by
    rw [← mul_assoc, ← mul_assoc, mul_assoc (K * B) J, jk, mul_assoc (K * B) N, cn'.eq.symm,
      ← mul_assoc (K * B), mul_assoc K B, prod, ← cp.eq, mul_assoc P,
      mul_assoc _ N, ← k, mul_assoc P, mul_assoc N, kj]
  rw [mul_assoc _ (liftFactor _ _ _ _), b, mul_assoc, e, ← mul_assoc, a, h]

end Algebra

variable {R G : Type*} [Ring R] [Nontrivial R] [Group G]
local notation "ι" => of R G
local notation "A" => MonoidAlgebra R G

/-- A scalar congruence for complementary Laurent factors, with the two
nonzero parity tests made on the product before division. -/
theorem liftUnit {t : G} {K J N S W B S' W' B' P H : A}
    (ht : InfinitePowers t) (kj : K * J = N) (jk : J * K = N)
    (reg : IsRightRegular N) (eq : B = S + W * N) (comm : Commute S K)
    (eq' : B' = S' + W' * N) (comm' : Commute S' K)
    (cp : Commute P K) (cn : Commute B N) (cn' : Commute B' N)
    (prod : B * B' = P) (prod' : B' * B = P)
    (hp : H * P = ι t - ι t⁻¹) (ph : P * H = ι t - ι t⁻¹)
    (s : Split (ι t) (ι t⁻¹) (liftFactor K J S W))
    (nt : Commute N (ι t))
    (pos : ¬ Commute (K * B * J) (ι t)) (neg : ¬ SemiconjBy (K * B * J) (ι t) (ι t⁻¹)) :
    TraceUnit R t := by
  have l := lift_step kj jk eq comm
  refine conjugate ht (lift_pair kj jk reg eq comm eq' comm' cp cn' prod)
    (lift_pair kj jk reg eq' comm' eq comm cp cn prod') hp ph s ?_ ?_
  · intro e
    exact pos (l ▸ e.mul_left nt)
  intro e
  exact neg (l ▸ e.mul_left nt)

end

end Geo
