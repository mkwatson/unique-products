/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Census.Statement
public import Order.Hyperbolic3.Census.Soundness
public import Order.Hyperbolic3.Census.Data.M0
public import Order.Hyperbolic3.Census.Data.M2
public import Order.Hyperbolic3.Census.Data.M3
public import Order.Hyperbolic3.Census.Data.M8
public import Order.Hyperbolic3.Census.Data.M12
public import Order.Hyperbolic3.Census.Data.M13
public import Order.Hyperbolic3.Census.Data.M16
public import Order.Hyperbolic3.Census.Data.M17
public import Order.Hyperbolic3.Census.Data.M22
public import Order.Hyperbolic3.Census.Data.M25
public import Order.Hyperbolic3.Census.Data.M28
public import Order.Hyperbolic3.Census.Data.M30
public import Order.Hyperbolic3.Census.Data.M31
public import Order.Hyperbolic3.Census.Data.M32
public import Order.Hyperbolic3.Census.Data.M46
public import Order.Hyperbolic3.Census.Data.M50
public import Order.Hyperbolic3.Census.Data.M52
public import Order.Hyperbolic3.Census.Data.M68
public import Order.Hyperbolic3.Census.Data.M74
public import Order.Hyperbolic3.Census.Data.M85
public import Order.Hyperbolic3.Census.Data.M91
public import Order.Hyperbolic3.Census.Data.M95
public import Order.Hyperbolic3.Census.Data.M96
public import Order.Hyperbolic3.Census.Data.M104
public import Order.Hyperbolic3.Census.Data.M107

/-!
# Certified Proofs of All 42 Headline Theorems in `Statement.lean`

Re-exports all 42 frozen headline theorems from `Statement.lean` in `namespace Classify.Proved`
with `rfl`-identical types, kernel-verified on the three standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* 8 reusable `PresentedGroup` certificate-checker soundness theorems (`Classify.Soundness`),
* 25 per-manifold non-`UniqueProds` theorems across Strata N1a, N1b, and N2 (`Classify.Data.M*`),
* 9 per-stratum and per-cusp-family conjunction theorems.
-/

@[expose] public section

namespace Classify.Proved

open Classify

/-! ### Checker soundness headline theorems (8) -/

/-- Soundness of relator-rewriting scripts in `PresGroup R`. -/
theorem checkTrivial_sound {n : ℕ} (R : List (Word n)) (w : Word n) (sc : RewriteScript)
    (h : checkTrivial R w sc = true) :
    evalWord R w = 1 :=
  Proof.checkTrivial_sound R w sc h

/-- Every verified `SL2ModRep` induces a genuine Mathlib group homomorphism
`PresGroup R →* SL₂(ℤ/mℤ)` agreeing with `evalMat`. -/
theorem checkRep_hom {n : ℕ} (R : List (Word n)) (rep : SL2ModRep n)
    (h : checkRep R rep = true) :
    ∃ φ : PresGroup R →* Matrix.SpecialLinearGroup (Fin 2) (ZMod rep.modulus),
      ∀ w : Word n, (φ (evalWord R w)).1 = matToZMod rep.modulus (evalMat rep w) :=
  Proof.checkRep_hom R rep h

/-- Strictly sorted modular images guarantee pairwise distinctness in `PresGroup R`. -/
theorem isStrictlySortedMat_nodup {n : ℕ} (R : List (Word n)) (rep : SL2ModRep n)
    (ws : List (Word n)) (hrep : checkRep R rep = true)
    (hsort : isStrictlySortedMat rep ws = true) :
    (ws.map (evalWord R)).Nodup :=
  Proof.isStrictlySortedMat_nodup R rep ws hrep hsort

/-- Soundness of Stratum N1a (`NonUPCert.involution`). -/
theorem NonUPCert.sound_involution {n : ℕ} (R : List (Word n))
    (rep : SL2ModRep n) (u s : Word n) (tauImgs : List (Word n))
    (tauRelScripts : List RewriteScript) (tauUScript tauSScript : RewriteScript)
    (ps : List ℕ) (posScript : RewriteScript)
    (h : (NonUPCert.involution rep u s tauImgs tauRelScripts tauUScript tauSScript
      ps posScript).check R = true) :
    ¬ UniqueProds (PresGroup R) :=
  Proof.NonUPCert.sound_involution R rep u s tauImgs tauRelScripts tauUScript tauSScript
    ps posScript h

/-- Soundness of Stratum N1b (`NonUPCert.twoMonoid`). -/
theorem NonUPCert.sound_twoMonoid {n : ℕ} (R : List (Word n))
    (rep : SL2ModRep n) (u s : Word n) (ps qs : List ℕ)
    (posScript negScript : RewriteScript)
    (h : (NonUPCert.twoMonoid rep u s ps qs posScript negScript).check R = true) :
    ¬ UniqueProds (PresGroup R) :=
  Proof.NonUPCert.sound_twoMonoid R rep u s ps qs posScript negScript h

/-- Soundness of Stratum N2 (`NonUPCert.witnessTable`). -/
theorem NonUPCert.sound_witnessTable {n : ℕ} (R : List (Word n))
    (rep : SL2ModRep n) (A B : List (Word n))
    (idDict : List (Word n × RewriteScript)) (partners : List (List PartnerEntry))
    (h : (NonUPCert.witnessTable rep A B idDict partners).check R = true) :
    ¬ UniqueProds (PresGroup R) :=
  Proof.NonUPCert.sound_witnessTable R rep A B idDict partners h

/-- **Master Soundness Theorem**: any certificate accepted by `NonUPCert.check R` proves
`¬ UniqueProds (PresentedGroup (relSet R))`. -/
theorem NonUPCert.sound {n : ℕ} (R : List (Word n)) (c : NonUPCert n)
    (h : c.check R = true) :
    ¬ UniqueProds (PresGroup R) :=
  Proof.NonUPCert.sound R c h

/-- Corollary via `Collision.Diffuse.toUniqueProds`: any accepted certificate also refutes
diffuseness (`Collision.Diffuse`). -/
theorem NonUPCert.not_diffuse {n : ℕ} (R : List (Word n)) (c : NonUPCert n)
    (h : c.check R = true) :
    ¬ Collision.Diffuse (PresGroup R) :=
  Proof.NonUPCert.not_diffuse R c h

/-! ### Per-manifold headline theorems (25) -/

/-- Census entry ID 0 `m003(-3,1)` fails `UniqueProds` (`N2_witnessTable`). -/
theorem censusGroup0_not_uniqueProds : ¬ UniqueProds CensusGroup0 :=
  Data.M0.not_uniqueProds

/-- Census entry ID 2 `m007(3,1)` fails `UniqueProds` (`N2_witnessTable`). -/
theorem censusGroup2_not_uniqueProds : ¬ UniqueProds CensusGroup2 :=
  Data.M2.not_uniqueProds

/-- Census entry ID 3 `m003(-4,3)` fails `UniqueProds` (`N2_witnessTable`). -/
theorem censusGroup3_not_uniqueProds : ¬ UniqueProds CensusGroup3 :=
  Data.M3.not_uniqueProds

/-- Census entry ID 8 `m003(-4,1)` fails `UniqueProds` (`N2_witnessTable`). -/
theorem censusGroup8_not_uniqueProds : ¬ UniqueProds CensusGroup8 :=
  Data.M8.not_uniqueProds

/-- Census entry ID 12 `m003(-5,3)` fails `UniqueProds` (`N2_witnessTable`). -/
theorem censusGroup12_not_uniqueProds : ¬ UniqueProds CensusGroup12 :=
  Data.M12.not_uniqueProds

/-- Census entry ID 13 `m007(1,2)` fails `UniqueProds` (`N2_witnessTable`). -/
theorem censusGroup13_not_uniqueProds : ¬ UniqueProds CensusGroup13 :=
  Data.M13.not_uniqueProds

/-- Census entry ID 16 `m006(3,1)` fails `UniqueProds` (`N2_witnessTable`). -/
theorem censusGroup16_not_uniqueProds : ¬ UniqueProds CensusGroup16 :=
  Data.M16.not_uniqueProds

/-- Census entry ID 17 `m003(-5,4)` fails `UniqueProds` (`N2_witnessTable`). -/
theorem censusGroup17_not_uniqueProds : ¬ UniqueProds CensusGroup17 :=
  Data.M17.not_uniqueProds

/-- Census entry ID 22 `m010(-2,3)` fails `UniqueProds` (`N2_witnessTable`). -/
theorem censusGroup22_not_uniqueProds : ¬ UniqueProds CensusGroup22 :=
  Data.M22.not_uniqueProds

/-- Census entry ID 25 `m006(1,3)` fails `UniqueProds` (`N2_witnessTable`). -/
theorem censusGroup25_not_uniqueProds : ¬ UniqueProds CensusGroup25 :=
  Data.M25.not_uniqueProds

/-- Census entry ID 28 `m016(-3,2)` fails `UniqueProds` (`N2_witnessTable`). -/
theorem censusGroup28_not_uniqueProds : ¬ UniqueProds CensusGroup28 :=
  Data.M28.not_uniqueProds

/-- Census entry ID 30 `m006(-1,3)` fails `UniqueProds` (`N2_witnessTable`). -/
theorem censusGroup30_not_uniqueProds : ¬ UniqueProds CensusGroup30 :=
  Data.M30.not_uniqueProds

/-- Census entry ID 31 `m017(-3,2)` fails `UniqueProds` (`N2_witnessTable`). -/
theorem censusGroup31_not_uniqueProds : ¬ UniqueProds CensusGroup31 :=
  Data.M31.not_uniqueProds

/-- Census entry ID 32 `m006(3,2)` fails `UniqueProds` (`N2_witnessTable`). -/
theorem censusGroup32_not_uniqueProds : ¬ UniqueProds CensusGroup32 :=
  Data.M32.not_uniqueProds

/-- Census entry ID 46 `m016(-2,3)` fails `UniqueProds` (`N1b_twoMonoid`). -/
theorem censusGroup46_not_uniqueProds : ¬ UniqueProds CensusGroup46 :=
  Data.M46.not_uniqueProds

/-- Census entry ID 50 `m010(4,1)` fails `UniqueProds` (`N2_witnessTable`). -/
theorem censusGroup50_not_uniqueProds : ¬ UniqueProds CensusGroup50 :=
  Data.M50.not_uniqueProds

/-- Census entry ID 52 `m010(3,2)` fails `UniqueProds` (`N2_witnessTable`). -/
theorem censusGroup52_not_uniqueProds : ¬ UniqueProds CensusGroup52 :=
  Data.M52.not_uniqueProds

/-- Census entry ID 68 `m011(-2,3)` fails `UniqueProds` (`N2_witnessTable`). -/
theorem censusGroup68_not_uniqueProds : ¬ UniqueProds CensusGroup68 :=
  Data.M68.not_uniqueProds

/-- Census entry ID 74 `m011(-3,2)` fails `UniqueProds` (`N2_witnessTable`). -/
theorem censusGroup74_not_uniqueProds : ¬ UniqueProds CensusGroup74 :=
  Data.M74.not_uniqueProds

/-- Census entry ID 85 `m011(-1,4)` fails `UniqueProds` (`N2_witnessTable`). -/
theorem censusGroup85_not_uniqueProds : ¬ UniqueProds CensusGroup85 :=
  Data.M85.not_uniqueProds

/-- Census entry ID 91 `m017(-5,1)` fails `UniqueProds` (`N2_witnessTable`). -/
theorem censusGroup91_not_uniqueProds : ¬ UniqueProds CensusGroup91 :=
  Data.M91.not_uniqueProds

/-- Census entry ID 95 `m016(-4,3)` fails `UniqueProds` (`N2_witnessTable`). -/
theorem censusGroup95_not_uniqueProds : ¬ UniqueProds CensusGroup95 :=
  Data.M95.not_uniqueProds

/-- Census entry ID 96 `m017(-4,3)` fails `UniqueProds` (`N1a_involution`). -/
theorem censusGroup96_not_uniqueProds : ¬ UniqueProds CensusGroup96 :=
  Data.M96.not_uniqueProds

/-- Census entry ID 104 `m149(1,2)` fails `UniqueProds` (`N2_witnessTable`). -/
theorem censusGroup104_not_uniqueProds : ¬ UniqueProds CensusGroup104 :=
  Data.M104.not_uniqueProds

/-- Census entry ID 107 `m019(3,4)` fails `UniqueProds` (`N2_witnessTable`). -/
theorem censusGroup107_not_uniqueProds : ¬ UniqueProds CensusGroup107 :=
  Data.M107.not_uniqueProds

/-! ### Per-stratum and per-cusp-family headline theorems (9) -/

/-- Stratum N1 (involution / two-monoid) non-UP family: `m017(-4,3)`, `m016(-2,3)`. -/
theorem familyN1_not_uniqueProds :
    ¬ UniqueProds CensusGroup96 ∧
    ¬ UniqueProds CensusGroup46 :=
  ⟨censusGroup96_not_uniqueProds, censusGroup46_not_uniqueProds⟩

/-- Certified non-UP fillings of cusp `m003` (5 manifolds). -/
theorem familyM003_not_uniqueProds :
    ¬ UniqueProds CensusGroup0 ∧
    ¬ UniqueProds CensusGroup3 ∧
    ¬ UniqueProds CensusGroup8 ∧
    ¬ UniqueProds CensusGroup12 ∧
    ¬ UniqueProds CensusGroup17 :=
  ⟨censusGroup0_not_uniqueProds, censusGroup3_not_uniqueProds, censusGroup8_not_uniqueProds,
    censusGroup12_not_uniqueProds, censusGroup17_not_uniqueProds⟩

/-- Certified non-UP fillings of cusp `m006` (4 manifolds). -/
theorem familyM006_not_uniqueProds :
    ¬ UniqueProds CensusGroup16 ∧
    ¬ UniqueProds CensusGroup25 ∧
    ¬ UniqueProds CensusGroup30 ∧
    ¬ UniqueProds CensusGroup32 :=
  ⟨censusGroup16_not_uniqueProds, censusGroup25_not_uniqueProds, censusGroup30_not_uniqueProds,
    censusGroup32_not_uniqueProds⟩

/-- Certified non-UP fillings of cusp `m007` (2 manifolds). -/
theorem familyM007_not_uniqueProds :
    ¬ UniqueProds CensusGroup2 ∧
    ¬ UniqueProds CensusGroup13 :=
  ⟨censusGroup2_not_uniqueProds, censusGroup13_not_uniqueProds⟩

/-- Certified non-UP fillings of cusp `m010` (3 manifolds). -/
theorem familyM010_not_uniqueProds :
    ¬ UniqueProds CensusGroup22 ∧
    ¬ UniqueProds CensusGroup50 ∧
    ¬ UniqueProds CensusGroup52 :=
  ⟨censusGroup22_not_uniqueProds, censusGroup50_not_uniqueProds, censusGroup52_not_uniqueProds⟩

/-- Certified non-UP fillings of cusp `m011` (3 manifolds). -/
theorem familyM011_not_uniqueProds :
    ¬ UniqueProds CensusGroup68 ∧
    ¬ UniqueProds CensusGroup74 ∧
    ¬ UniqueProds CensusGroup85 :=
  ⟨censusGroup68_not_uniqueProds, censusGroup74_not_uniqueProds, censusGroup85_not_uniqueProds⟩

/-- Certified non-UP fillings of cusp `m016` (3 manifolds). -/
theorem familyM016_not_uniqueProds :
    ¬ UniqueProds CensusGroup28 ∧
    ¬ UniqueProds CensusGroup46 ∧
    ¬ UniqueProds CensusGroup95 :=
  ⟨censusGroup28_not_uniqueProds, censusGroup46_not_uniqueProds, censusGroup95_not_uniqueProds⟩

/-- Certified non-UP fillings of cusp `m017` (3 manifolds). -/
theorem familyM017_not_uniqueProds :
    ¬ UniqueProds CensusGroup31 ∧
    ¬ UniqueProds CensusGroup91 ∧
    ¬ UniqueProds CensusGroup96 :=
  ⟨censusGroup31_not_uniqueProds, censusGroup91_not_uniqueProds, censusGroup96_not_uniqueProds⟩

/-- Certified non-UP fillings of sporadic cusps (2 manifolds). -/
theorem familySporadic_not_uniqueProds :
    ¬ UniqueProds CensusGroup107 ∧
    ¬ UniqueProds CensusGroup104 :=
  ⟨censusGroup107_not_uniqueProds, censusGroup104_not_uniqueProds⟩

end Classify.Proved
end
