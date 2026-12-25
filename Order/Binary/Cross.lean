module

public import Order.Units.Powers

/-! A polynomial commutator. No localization or domain assumption. -/

@[expose] public section

namespace Cross
variable {R : Type*} [Ring R] {Y Z : R}

/-- The intermediate products are written with the common right
denominator removed. The two denominators need not be central. -/
structure Side (Y Z : R) where
  K : R
  I : R
  reg : IsRegular Y
  yz : Commute Y Z
  ck : Commute Y K
  ci : Commute Y I
  ik : I * (Y + Z ^ 2 * K) = -(Y * K)
  ki : K * (Y + Z ^ 2 * I) = -(Y * I)

namespace Side
variable (a : Side Y Z) (b : Side Z Y)
def k := Y + a.K * Z ^ 2
def k' := Y + a.I * Z ^ 2
def α := Y + Z * a.K * Z
def α' := Y + Z * a.I * Z
def H := a.α * b.k
def U := 1 - Z * a.K * b.I * Y + a.α * b.K * a.I * b.α'

theorem iz : a.I * Z * a.α = -(Y * a.K * Z) := by
  have h : Z * a.α = (Y + Z ^ 2 * a.K) * Z := by
    unfold α
    rw [mul_add, add_mul, a.yz.symm.eq]
    simp only [pow_two, mul_assoc]
  rw [mul_assoc, h, ← mul_assoc, a.ik, neg_mul]

theorem prod : a.k' * a.k = Y ^ 2 := by
  have h : a.I * Z ^ 2 * a.k = -(Y * a.K) * Z ^ 2 := by
    rw [mul_assoc, show Z ^ 2 * a.k = (Y + Z ^ 2 * a.K) * Z ^ 2 by
      unfold k
      rw [mul_add, add_mul, (a.yz.pow_right _).symm.eq, mul_assoc],
      ← mul_assoc, a.ik]
  rw [k', add_mul, h, k, mul_add, ← mul_assoc Y a.K, ← pow_two, neg_mul, add_neg_cancel_right]

theorem rightProd : a.k * a.k' = Y ^ 2 := by
  exact (Side.mk a.I a.K a.reg a.yz a.ci a.ck a.ki a.ik).prod

theorem shift : Z * a.k = a.α * Z := by
  rw [k, α, mul_add, add_mul, a.yz.symm.eq, pow_two]
  simp only [mul_assoc]

theorem prodα : a.α' * a.α = Y ^ 2 := by
  rw [α', add_mul, mul_assoc Z a.I, mul_assoc Z, a.iz, α, mul_add,
    mul_neg, mul_assoc Z a.K, ← mul_assoc Y Z, a.yz.eq]
  simp only [mul_assoc, add_neg_cancel_right, pow_two]

theorem rightProdα : a.α * a.α' = Y ^ 2 :=
  (Side.mk a.I a.K a.reg a.yz a.ci a.ck a.ki a.ik).prodα

theorem first : a.U b * b.α = Z + a.α * b.K * a.k' := by
  have h : Z * a.K * b.I * Y * b.α = -(Z * a.K * Z * b.K * Y) := by
    rw [mul_assoc (Z * a.K) b.I, mul_assoc (Z * a.K), b.iz, mul_neg]
    simp only [mul_assoc]
  rw [U, add_mul, sub_mul, h, one_mul, mul_assoc _ b.α', b.prodα, k', mul_add,
      sub_neg_eq_add, ← mul_assoc _ a.I, ← add_assoc]
  rw [α, α, add_mul, add_mul]
  simp only [add_mul, mul_assoc, add_assoc]

theorem identity : a.U b * b.H a = a.H b := by
  rw [H, ← mul_assoc, a.first, add_mul, a.shift, mul_assoc _ a.k', a.prod, H, k,
      mul_add, mul_assoc]

theorem regH : IsRightRegular (a.H b) := by
  have r : IsRightRegular (a.α * a.α') := by
    rw [a.rightProdα, pow_two]
    exact (a.reg.mul a.reg).right
  have s : IsRightRegular (b.k * b.k') := by
    rw [b.rightProd, pow_two]
    exact (b.reg.mul b.reg).right
  exact r.of_mul.mul s.of_mul

theorem pair : a.U b * b.U a = 1 := by
  apply a.regH b
  dsimp only
  rw [mul_assoc, b.identity, a.identity, one_mul]

end Side

end Cross
