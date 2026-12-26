module

public import Order.HigherRank.Gamma3Props
public import Order.HigherRank.SL3UP.Basic

/-!
# The principal congruence subgroup `Γ(4) ≤ SL₃(ℤ)`

Defines the level-`4` principal congruence subgroup `Gamma4 = ker (SL₃(ℤ) → SL₃(ℤ/4ℤ))` and
proves `SL3UP.gamma4_finiteIndex` (by finiteness of `SL₃(ℤ/4ℤ)`) and `SL3UP.gamma4_torsionFree`
as an instance of Minkowski's theorem `HigherRank.Proved.minkowski_matrix_pow_eq_one` at `p = 2`,
`e = 2`.
-/

@[expose] public section

namespace SL3UP

/-- Reduction modulo `4` from `SL₃(ℤ)` to `SL₃(ℤ/4ℤ)`. -/
def mod4Hom : SL3Z →* Matrix.SpecialLinearGroup (Fin 3) (ZMod 4) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 4))

/-- The principal congruence subgroup `Γ(4) = ker(SL₃(ℤ) → SL₃(ℤ/4ℤ))`. -/
def Gamma4 : Subgroup SL3Z :=
  mod4Hom.ker

/-- `Γ(4)` has finite index in `SL₃(ℤ)` because `SL₃(ℤ/4ℤ)` is finite. -/
theorem gamma4_finiteIndex : Gamma4.FiniteIndex := by
  have : Finite (SL3Z ⧸ Gamma4) :=
    Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange mod4Hom).symm.toEquiv
  exact ⟨Nat.card_pos.ne'⟩

/-- A group in which no nontrivial element has finite positive order is torsion-free. -/
theorem isMulTorsionFree_of_pow_eq_one {G : Type*} [Group G]
    (h : ∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1) : IsMulTorsionFree G where
  eq_of_pow_eq_pow_of_commute n hn a b hab hpow := by
    have h1 : (a * b⁻¹) ^ n = 1 := by
      rw [hab.inv_right.mul_pow, hpow, inv_pow, mul_inv_cancel]
    exact mul_inv_eq_one.mp (h (a * b⁻¹) n (Nat.pos_of_ne_zero hn) h1)

/-- No nontrivial element of `Γ(4)` has finite positive order (Minkowski 1887). -/
theorem gamma4_pow_eq_one :
    ∀ g : Gamma4, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1 := by
  intro g n hn hgn
  have hcong : ∀ i j : Fin 3, ((2 : ℕ) : ℤ) ^ 2 ∣ (g.1.1 - 1) i j := fun i j => by
    have hent := congrArg (fun x : Matrix.SpecialLinearGroup (Fin 3) (ZMod 4) => x.1 i j) g.2
    have h0 : (((g.1.1 - 1) i j : ℤ) : ZMod 4) = 0 := by
      simp only [Matrix.sub_apply, Int.cast_sub]
      have h1 : ((1 : Matrix (Fin 3) (Fin 3) ℤ) i j : ZMod 4) =
          (1 : Matrix (Fin 3) (Fin 3) (ZMod 4)) i j := by fin_cases i <;> fin_cases j <;> simp
      rw [h1]; simpa [mod4Hom, sub_eq_zero] using hent
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp h0
  have hpow : g.1.1 ^ n = 1 := by simpa using congrArg (fun x : Gamma4 => x.1.1) hgn
  exact Subtype.ext (Subtype.ext (HigherRank.Proved.minkowski_matrix_pow_eq_one
    (by decide : Nat.Prime 2) (by decide) (fun _ => le_rfl) g.1.1 hcong hn hpow))

/-- `Γ(4)` is torsion-free (Minkowski 1887). -/
theorem gamma4_torsionFree : IsMulTorsionFree Gamma4 :=
  isMulTorsionFree_of_pow_eq_one gamma4_pow_eq_one

end SL3UP