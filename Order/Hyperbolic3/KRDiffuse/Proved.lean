/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.KRDiffuse.Statement
public import Order.Hyperbolic3.KRDiffuse.NormBound
public import Order.Hyperbolic3.KRDiffuse.Diffuseness
public import Order.Hyperbolic3.KRDiffuse.Sharpness

/-!
# Diffuseness of torsion-free Kleinian groups with quadratic integer traces

This module exports the seven theorems in `namespace KRDiffuse.Proved`:

* `quadInt_norm_ge_two_of_le_neg15`: non-real norm lower bound for `D ≤ -15` and equivalence
  `D ≤ -15 ↔ D ∉ exceptionalDiscs` for fundamental negative discriminants.
* `exceptional_nonreal_witnesses`: non-real elements of squared norm `1, 1, 2, 2, 3` for
  `D ∈ {-3, -4, -7, -8, -11}`.
* `fundamentalNegDisc_nonreal_norm_ge_two_iff`: characterization of fundamental negative
  discriminants whose non-real quadratic integers all have norm at least `2`.
* `sl2C_diffuse_of_torsionFree_quadInt_trace`: trace bound, depth-`0` peak-freeness,
  diffuseness, and unique products for torsion-free subgroups of `SL(2, ℂ)` with traces in
  `IsQuadInt D` (`D ≤ -15`).
* `psl2C_diffuse_of_torsionFree_fundamentalNegDisc`: diffuseness and unique products for
  torsion-free subgroups of `PSL(2, ℂ)` with lift traces in `IsQuadInt D` for fundamental
  negative discriminants `D ∉ exceptionalDiscs`.
* `exceptional_sl2C_trace_realizability`: torsion-free subgroups of `SL(2, ℂ)` with entries in
  `IsQuadInt D` and a nontrivial element of non-real trace of norm less than `2` for every
  `D ∈ exceptionalDiscs`.
* `exceptional_nonDiffuse_neg3_and_neg7`: torsion-free non-diffuse subgroups of `SL(2, ℂ)`
  with traces in `IsQuadInt D` for `D = -3` and `D = -7`.
-/

@[expose] public section

namespace KRDiffuse.Proved

open Complex Matrix UPMech KRDiffuse

/-- For every `D ≤ -15` with `IsQuadDisc D` and every `a, b : ℤ` with `2 ∣ (a - b * D)` and
`b ≠ 0`, `16 ≤ a ^ 2 - D * b ^ 2`, `4 ≤ ‖quadInt D a b‖ ^ 2`, and
`2 ≤ ‖quadInt D a b‖`; every `IsFundamentalNegDisc D` satisfies `IsQuadDisc D` and
`D ≤ -15 ↔ D ∉ exceptionalDiscs`. -/
theorem quadInt_norm_ge_two_of_le_neg15 :
    (∀ D : ℤ, IsQuadDisc D → D ≤ -15 →
      ∀ a b : ℤ, 2 ∣ (a - b * D) → b ≠ 0 →
        16 ≤ a ^ 2 - D * b ^ 2 ∧
          (4 : ℝ) ≤ ‖quadInt D a b‖ ^ 2 ∧
          (2 : ℝ) ≤ ‖quadInt D a b‖) ∧
    (∀ D : ℤ, IsFundamentalNegDisc D →
      IsQuadDisc D ∧ (D ≤ -15 ↔ D ∉ exceptionalDiscs)) :=
  KRDiffuse.NormBound.quadInt_norm_ge_two_of_le_neg15

/-- For each `D ∈ {-3, -4, -7, -8, -11}`, exhibits a non-real element of `IsQuadInt D` with
squared norm `1`, `1`, `2`, `2`, and `3` respectively. -/
theorem exceptional_nonreal_witnesses :
    (IsFundamentalNegDisc (-3) ∧ IsQuadInt (-3) (quadInt (-3) 1 1) ∧
      (quadInt (-3) 1 1).im ≠ 0 ∧ ‖quadInt (-3) 1 1‖ ^ 2 = (1 : ℝ)) ∧
    (IsFundamentalNegDisc (-4) ∧ IsQuadInt (-4) (quadInt (-4) 0 1) ∧
      (quadInt (-4) 0 1).im ≠ 0 ∧ ‖quadInt (-4) 0 1‖ ^ 2 = (1 : ℝ)) ∧
    (IsFundamentalNegDisc (-7) ∧ IsQuadInt (-7) (quadInt (-7) 1 1) ∧
      (quadInt (-7) 1 1).im ≠ 0 ∧ ‖quadInt (-7) 1 1‖ ^ 2 = (2 : ℝ)) ∧
    (IsFundamentalNegDisc (-8) ∧ IsQuadInt (-8) (quadInt (-8) 0 1) ∧
      (quadInt (-8) 0 1).im ≠ 0 ∧ ‖quadInt (-8) 0 1‖ ^ 2 = (2 : ℝ)) ∧
    (IsFundamentalNegDisc (-11) ∧ IsQuadInt (-11) (quadInt (-11) 1 1) ∧
      (quadInt (-11) 1 1).im ≠ 0 ∧ ‖quadInt (-11) 1 1‖ ^ 2 = (3 : ℝ)) :=
  KRDiffuse.NormBound.exceptional_nonreal_witnesses

/-- For a fundamental negative discriminant `D`, every non-real element of `IsQuadInt D` has
norm at least `2` if and only if `D ∉ exceptionalDiscs`. -/
theorem fundamentalNegDisc_nonreal_norm_ge_two_iff (D : ℤ) (hD : IsFundamentalNegDisc D) :
    (∀ z : ℂ, IsQuadInt D z → z.im ≠ 0 → (2 : ℝ) ≤ ‖z‖) ↔
      D ∉ exceptionalDiscs :=
  KRDiffuse.NormBound.fundamentalNegDisc_nonreal_norm_ge_two_iff D hD

/-- If `IsQuadDisc D`, `D ≤ -15`, and `Γ ≤ SL(2, ℂ)` is torsion-free with
`IsQuadInt D (Matrix.trace g.1)` for all `g ∈ Γ`, then every nontrivial `g ∈ Γ` satisfies
`2 ≤ ‖Matrix.trace g.1‖`, `UPMech.sl2Pairing Γ` is depth-`0` peak-free, `Γ` is diffuse, and
`Γ` has unique products. -/
theorem sl2C_diffuse_of_torsionFree_quadInt_trace (D : ℤ) (hD : IsQuadDisc D) (hle : D ≤ -15)
    (Γ : Subgroup UPMech.SL2C) (htf : IsMulTorsionFree Γ)
    (htr : ∀ g ∈ Γ, IsQuadInt D (Matrix.trace g.1)) :
    (∀ g ∈ Γ, g ≠ 1 → (2 : ℝ) ≤ ‖Matrix.trace g.1‖) ∧
      UPMech.IsDepthPeakFree (UPMech.sl2Pairing Γ) 0 ∧
      Collision.Diffuse Γ ∧
      UniqueProds Γ :=
  KRDiffuse.Diffuseness.sl2C_diffuse_of_torsionFree_quadInt_trace D hD hle Γ htf htr

/-- If `IsFundamentalNegDisc D`, `D ∉ exceptionalDiscs`, and `Γ ≤ PSL(2, ℂ)` is torsion-free
such that every `g ∈ SL(2, ℂ)` mapping into `Γ` satisfies `IsQuadInt D (Matrix.trace g.1)`,
then `Γ` is diffuse and has unique products. -/
theorem psl2C_diffuse_of_torsionFree_fundamentalNegDisc (D : ℤ) (hD : IsFundamentalNegDisc D)
    (hnot : D ∉ exceptionalDiscs) (Γ : Subgroup PSL2C) (htf : IsMulTorsionFree Γ)
    (htr : ∀ g : UPMech.SL2C, QuotientGroup.mk g ∈ Γ → IsQuadInt D (Matrix.trace g.1)) :
    Collision.Diffuse Γ ∧ UniqueProds Γ :=
  KRDiffuse.Diffuseness.psl2C_diffuse_of_torsionFree_fundamentalNegDisc D hD hnot Γ htf htr

/-- For every `D ∈ exceptionalDiscs`, there exists a torsion-free subgroup `Γ ≤ SL(2, ℂ)`
whose entries and traces all satisfy `IsQuadInt D` and which contains a nontrivial element with
non-real trace of norm strictly less than `2`, so `UPMech.sl2Pairing Γ` fails depth-`0`
peak-freeness. -/
theorem exceptional_sl2C_trace_realizability (D : ℤ) (hD : D ∈ exceptionalDiscs) :
    ∃ Γ : Subgroup UPMech.SL2C,
      IsMulTorsionFree Γ ∧
      (∀ g ∈ Γ, ∀ i j : Fin 2, IsQuadInt D (g.1 i j)) ∧
      (∀ g ∈ Γ, IsQuadInt D (Matrix.trace g.1)) ∧
      (∃ g ∈ Γ, g ≠ 1 ∧ (Matrix.trace g.1).im ≠ 0 ∧ ‖Matrix.trace g.1‖ < 2) ∧
      ¬ UPMech.IsDepthPeakFree (UPMech.sl2Pairing Γ) 0 :=
  KRDiffuse.Sharpness.exceptional_sl2C_trace_realizability D hD

/-- For each `D ∈ {-3, -7}`, there exists a torsion-free subgroup `Γ ≤ SL(2, ℂ)` whose traces
all satisfy `IsQuadInt D` and which is not diffuse. -/
theorem exceptional_nonDiffuse_neg3_and_neg7 (D : ℤ) (hD : D = -3 ∨ D = -7) :
    ∃ Γ : Subgroup UPMech.SL2C,
      IsMulTorsionFree Γ ∧
      (∀ g ∈ Γ, IsQuadInt D (Matrix.trace g.1)) ∧
      ¬ Collision.Diffuse Γ :=
  KRDiffuse.Sharpness.exceptional_nonDiffuse_neg3_and_neg7 D hD

end KRDiffuse.Proved
