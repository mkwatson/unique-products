module

public import Order.Kappa.Modular
public import Order.Kappa.PromislowData

/-!
# Direct powers of Promislow's group

Using the exact direct-product formula and the fact that Promislow's group attains its diffuse
index `κ(P) = δ(P) = 2`, we evaluate `collisionCapacity (Fin n → PromislowGroup) = 2ⁿ` for every
`n : ℕ`.
-/

@[expose] public section

namespace Kappa

open Collision KappaLaws

/-- **Infinite hierarchy of torsion-free capacities**: for every `n : ℕ`, the `3n`-dimensional
Bieberbach group `Pⁿ` has `collisionCapacity (Fin n → PromislowGroup) = 2ⁿ`. -/
theorem collisionCapacity_promislow_pow (n : ℕ) :
    collisionCapacity (Fin n → PromislowGroup) = ((2 ^ n : ℕ) : ℕ∞) := by
  induction n with
  | zero =>
    have h := collisionCapacity_of_fintype (Fin 0 → PromislowGroup)
    simpa using h
  | succ n ih =>
    let e : (Fin (n + 1) → PromislowGroup) ≃* PromislowGroup × (Fin n → PromislowGroup) :=
      { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun f ↦ by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨g, f⟩ ↦ by
          ext <;> simp
        map_mul' := fun _ _ ↦ rfl }
    rw [collisionCapacity_congr e]
    have hD : collisionCapacity PromislowGroup = (promislowIndex2.index : ℕ∞) := by
      rw [collisionCapacity_promislow, promislowIndex2_index]
      rfl
    rw [collisionCapacity_prod_eq_of_diffuse_index PromislowGroup (Fin n → PromislowGroup)
      promislowIndex2 hD, collisionCapacity_promislow, ih]
    rw [pow_succ']
    push_cast
    rfl

end Kappa
