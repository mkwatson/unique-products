module

public import Order.Kappa.Geom.TreeAction
public import Order.Kappa.Geom.ModularTree
public import Order.Kappa.Geom.SL2C
public import Order.Kappa.Geom.Cocompact
public import Order.Kappa.Geom.Statement

/-!
# Geometric upper bounds for collision capacity

Re-exports all 12 headline theorems in `namespace KappaGeom.Proved`, stated on the definitions of
`Order.Kappa.Geom.Statement`, `Collision`, and `Order.Kappa`:

* Tree-action stabilizer theorem and exact virtually free capacity law
  (`Order.Kappa.Geom.TreeAction`).
* Exact evaluations `κ(SL₂(ℤ)) = 6 < 12 ≤ δ(SL₂(ℤ))` and `κ(GL₂(ℤ)) = 12 < 24 ≤ δ(GL₂(ℤ))` via
  the bipartite Bass–Serre tree of `C₂ ∗ C₃` (`Order.Kappa.Geom.BassSerreTree`,
  `Order.Kappa.Geom.ModularTree`).
* `SL₂(ℂ)` Frobenius-trace extremal lemma, trace-clique ceiling `κ(G) ≤ ω_{<2}(G)`, and complex
  trace diffuseness criterion (`Order.Kappa.Geom.SL2C`).
* Direct cocompact finiteness `ω_{<2}(G) < ⊤` and `κ(G) < ⊤` (`Order.Kappa.Geom.Cocompact`).
-/
