module

public import Order.Kappa.Statement
public import Order.Kappa.Strojnowski
public import Order.Kappa.CoprodWord
public import Order.Kappa.Coprod
public import Order.Kappa.DiffuseExt
public import Order.Kappa.Extensions
public import Order.Kappa.Modular
public import Order.Kappa.Promislow
public import Order.Kappa.PromislowData
public import Order.Kappa.Powers
public import Order.Kappa.HantzscheWendt
public import Order.Kappa.BieberbachA4
public import Order.Kappa.Wreath

/-!
# Structural laws and exact evaluations for collision capacity

This barrel module re-exports the 23 headline theorems in `namespace Kappa` on top of the shared
`Collision` library:

* Quantitative Strojnowski (two-floor) theorem and `2 * m2 G 2 ≤ mUnit G * mUnit G`
  (`Order.Kappa.Strojnowski`).
* Exact free-product law `κ(G ∗ H) = max (κ G) (κ H)` (`Order.Kappa.Coprod`,
  `Order.Kappa.CoprodWord`) and the modular model `C₂ ∗ C₃` (`Order.Kappa.Modular`).
* Unique-product quotient invariance, diffuse-subgroup extension ceiling, and direct-product laws
  (`Order.Kappa.Extensions`, `Order.Kappa.DiffuseExt`).
* Exact evaluations on Promislow's group `P` (`Order.Kappa.Promislow`, `Order.Kappa.PromislowData`),
  direct powers `Pⁿ` (`Order.Kappa.Powers`), odd-dimensional generalized Hantzsche–Wendt groups
  `G_{2m+1}` (`Order.Kappa.HantzscheWendt`), the `4`-dimensional `A₄` Bieberbach group `G_{A₄}`
  (`Order.Kappa.BieberbachA4`), and the wreath product `P ≀ ℤ` (`Order.Kappa.Wreath`).
-/
