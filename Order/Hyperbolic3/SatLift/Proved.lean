/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
import Order.Hyperbolic3.SatLift.Statement
import Order.Hyperbolic3.SatLift.InstanceElems
import Order.Hyperbolic3.SatLift.Soundness
import Order.Hyperbolic3.SatLift.Coverage
import Order.Hyperbolic3.SatLift.CertSound
import Order.Hyperbolic3.SatLift.Certs.M159B4Final
import Order.Hyperbolic3.SatLift.Certs.M220B4Final
import Order.Hyperbolic3.SatLift.Certs.S297B4Final
import Order.Hyperbolic3.SatLift.Certs.M96B4Final
import Order.Hyperbolic3.SatLift.Certs.M46U63Final
import Order.Hyperbolic3.SatLift.Certs.M159U160Final
import Order.Hyperbolic3.SatLift.Certs.S297U335Final
import Order.Hyperbolic3.SatLift.Certs.M96U79Final
import Order.Hyperbolic3.SatLift.Certs.M46Diff173Final
import Order.Hyperbolic3.SatLift.Certs.M3Diff101x277Final

/-!
# Lifted SAT Unit Exclusions on Hyperbolic 3-Manifold Groups (`SatLift.Proved`)

This module proves the thirteen theorems in `namespace SatLift.Proved`, lifting ten `BVS`-checked
LRAT refutations (reusing the verbatim kernel LRAT checker from `tejasvi/native-trust`,
`addons/bvs`, Apache-2.0) into group-ring trivial-unit theorems on `HypUnit.M159Pres`,
`HypUnit.M220Pres`, `HypUnit.S297Pres`, `HypUnit.M46Pres`, `Classify.CensusGroup3`, and
`Classify.CensusGroup96`. The three bridge lemmas `encodeUniv2CNF_sound`, `encodeF2CNF_sound`,
and `ternary_charZero_unit_reduces_zmod2` formalize known SAT encodings and mod-2 reduction
(Passman 1977; Strojnowski 1980; Gardam 2021; Dietrich-Lee-Nies-Vinyals 2026; Tabei 2026).
-/

namespace SatLift.Proved

open SatLift SatLift.Coverage SatLift.CertSound SatLift.InstanceElems
open SatLift.Instances (Mat2 freeBallStr wordsM46U63 wordsM159U160 wordsS297U335 wordsM96U79
  wordsM46DiffL wordsM46DiffR wordsM3DiffL wordsM3DiffR)

/-! ### 1. Soundness of the SAT CNF encodings -/

/-- Soundness of the two-sided peeled support-cancellation CNF (`encodeUniv2CNF`) for units over
any nontrivial semiring without zero divisors (encoding follows Passman 1977, Strojnowski 1980,
and Dietrich-Lee-Nies-Vinyals `arXiv:2603.22640`). -/
theorem encodeUniv2CNF_sound
    {R G Q : Type*} [Semiring R] [Nontrivial R] [NoZeroDivisors R]
    [Group G] [Group Q] [DecidableEq Q] [Hashable Q]
    (φ : G →* Q) (W : List G) (hnodup : (W.map φ).Nodup)
    (u : (MonoidAlgebra R G)ˣ)
    (hA : ∀ g ∈ (u : MonoidAlgebra R G).coeff.support, g ∈ W)
    (hB : ∀ g ∈ ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff.support, g ∈ W)
    (hnontriv : ¬ ∃ (g : G) (r : Rˣ), (u : MonoidAlgebra R G) = MonoidAlgebra.single g (r : R)) :
    ∃ a : Nat → Bool, SatLift.BvsCNF.CnfSat a (SatLift.Encode.encodeUniv2CNF (W.map φ)).2 :=
  SatLift.Soundness.encodeUniv2CNF_sound φ W hnodup u hA hB hnontriv

/-- Soundness of the `𝔽₂` parity-chain unit CNF (`encodeF2CNF`) pulled back along a homomorphism
injective on the left and right support lists (encoding follows Gardam `arXiv:2102.11818`,
Dietrich-Lee-Nies-Vinyals `arXiv:2603.22640`, and Tabei `arXiv:2608.00103`). -/
theorem encodeF2CNF_sound
    {G Q : Type*} [Group G] [Group Q] [DecidableEq Q] [Hashable Q]
    (φ : G →* Q) (W₁ W₂ : List G)
    (hnodup₁ : (W₁.map φ).Nodup) (hnodup₂ : (W₂.map φ).Nodup)
    (u : (MonoidAlgebra (ZMod 2) G)ˣ)
    (hA : ∀ g ∈ (u : MonoidAlgebra (ZMod 2) G).coeff.support, g ∈ W₁)
    (hB : ∀ g ∈ ((u⁻¹ : (MonoidAlgebra (ZMod 2) G)ˣ) : MonoidAlgebra (ZMod 2) G).coeff.support,
      g ∈ W₂)
    (hnontriv : ¬ ∃ (g : G) (r : (ZMod 2)ˣ),
      (u : MonoidAlgebra (ZMod 2) G) = MonoidAlgebra.single g (r : ZMod 2)) :
    ∃ a : Nat → Bool,
      SatLift.BvsCNF.CnfSat a (SatLift.Encode.encodeF2CNF (W₁.map φ) (W₂.map φ)).2 :=
  SatLift.Soundness.encodeF2CNF_sound φ W₁ W₂ hnodup₁ hnodup₂ u hA hB hnontriv

/-- Reduction modulo 2 of a `{0, 1, -1}`-coefficient unit in `MonoidAlgebra R G` (`CharZero R`)
to a unit in `MonoidAlgebra (ZMod 2) G` with identical supports (folklore; cf. Higman 1940,
Gardam `arXiv:2312.05240`, Tabei `arXiv:2608.02982`). -/
theorem ternary_charZero_unit_reduces_zmod2
    {R G : Type*} [Ring R] [CharZero R] [Group G]
    (u : (MonoidAlgebra R G)ˣ)
    (hternA : ∀ g : G,
      (u : MonoidAlgebra R G).coeff g = 0 ∨
      (u : MonoidAlgebra R G).coeff g = 1 ∨
      (u : MonoidAlgebra R G).coeff g = -1)
    (hternB : ∀ g : G,
      ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff g = 0 ∨
      ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff g = 1 ∨
      ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff g = -1) :
    ∃ u₂ : (MonoidAlgebra (ZMod 2) G)ˣ,
      (u₂ : MonoidAlgebra (ZMod 2) G).coeff.support =
        (u : MonoidAlgebra R G).coeff.support ∧
      ((u₂⁻¹ : (MonoidAlgebra (ZMod 2) G)ˣ) : MonoidAlgebra (ZMod 2) G).coeff.support =
        ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff.support :=
  SatLift.Soundness.ternary_charZero_unit_reduces_zmod2 u hternA hternB

/-! ### 2. Lifted Cayley ball `B(4)` all-domain unit exclusions -/

/-- Lift an all-domain `Univ2CertBundle` when both the group support list and matrix list are
`List.map` images of the same underlying word list, avoiding unfolding long literal lists. -/
private theorem univ2_cert_hasTrivialUnits_of_map
    {R G α : Type*} [Semiring R] [Nontrivial R] [NoZeroDivisors R] [Group G]
    {P : Nat} [NeZero P]
    (φ : G →* (Matrix (Fin 2) (Fin 2) (ZMod P))ˣ)
    (l : List α) {f : α → G} {g : α → Mat2 P} (F : List BVS.Clause)
    (hmatch : ∀ x : α, (φ (f x)).val = matToMatrix (g x))
    (hnodup : ((l.map f).map φ).Nodup)
    (hbundle : SatLift.CertCore.Univ2CertBundle P (l.map g) F)
    (u : (MonoidAlgebra R G)ˣ)
    (hA : ∀ x ∈ (u : MonoidAlgebra R G).coeff.support, x ∈ l.map f)
    (hB : ∀ x ∈ ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff.support, x ∈ l.map f) :
    ∃ (x : G) (r : Rˣ), (u : MonoidAlgebra R G) = MonoidAlgebra.single x (r : R) :=
  univ2_cert_hasTrivialUnits φ (l.map f) (l.map g) F
    (by rw [List.length_map, List.length_map])
    (fun i hi => by
      rw [List.getElem_map, List.getElem_map]
      exact hmatch _)
    hnodup hbundle u hA hB

/-- Lift an `𝔽₂` `F2CertBundle` when both left/right support lists and matrix lists are
`List.map` images of the same underlying word lists, avoiding unfolding long literal lists. -/
private theorem f2_cert_hasTrivialUnits_of_map
    {G α β : Type*} [Group G] {P : Nat} [NeZero P]
    (φ : G →* (Matrix (Fin 2) (Fin 2) (ZMod P))ˣ)
    (l₁ : List α) {f₁ : α → G} {g₁ : α → Mat2 P}
    (l₂ : List β) {f₂ : β → G} {g₂ : β → Mat2 P}
    (F : List BVS.Clause)
    (hmatchL : ∀ x : α, (φ (f₁ x)).val = matToMatrix (g₁ x))
    (hmatchR : ∀ y : β, (φ (f₂ y)).val = matToMatrix (g₂ y))
    (hnodup₁ : ((l₁.map f₁).map φ).Nodup) (hnodup₂ : ((l₂.map f₂).map φ).Nodup)
    (hbundle : SatLift.CertCore.F2CertBundle P (l₁.map g₁) (l₂.map g₂) F)
    (u : (MonoidAlgebra (ZMod 2) G)ˣ)
    (hA : ∀ x ∈ (u : MonoidAlgebra (ZMod 2) G).coeff.support, x ∈ l₁.map f₁)
    (hB : ∀ x ∈ ((u⁻¹ : (MonoidAlgebra (ZMod 2) G)ˣ) : MonoidAlgebra (ZMod 2) G).coeff.support,
      x ∈ l₂.map f₂) :
    ∃ (x : G) (r : (ZMod 2)ˣ),
      (u : MonoidAlgebra (ZMod 2) G) = MonoidAlgebra.single x (r : ZMod 2) :=
  f2_cert_hasTrivialUnits φ (l₁.map f₁) (l₂.map f₂) (l₁.map g₁) (l₂.map g₂) F
    (by rw [List.length_map, List.length_map])
    (by rw [List.length_map, List.length_map])
    (fun i hi => by
      rw [List.getElem_map, List.getElem_map]
      exact hmatchL _)
    (fun j hj => by
      rw [List.getElem_map, List.getElem_map]
      exact hmatchR _)
    hnodup₁ hnodup₂ hbundle u hA hB

/-- **Theorem 4: `m159(2, 3)` (`HypUnit.M159Pres`) has only trivial units on `B(4)`.** -/
theorem m159_ball4_hasTrivialUnits
    {R : Type*} [Semiring R] [Nontrivial R] [NoZeroDivisors R]
    (u : (MonoidAlgebra R HypUnit.M159Pres)ˣ)
    (hA : ∀ g ∈ (u : MonoidAlgebra R HypUnit.M159Pres).coeff.support,
      g ∈ cayleyBall (HypUnit.relSet2 HypUnit.relsM159) 4)
    (hB : ∀ g ∈ ((u⁻¹ : (MonoidAlgebra R HypUnit.M159Pres)ˣ) :
        MonoidAlgebra R HypUnit.M159Pres).coeff.support,
      g ∈ cayleyBall (HypUnit.relSet2 HypUnit.relsM159) 4) :
    ∃ (g : HypUnit.M159Pres) (r : Rˣ),
      (u : MonoidAlgebra R HypUnit.M159Pres) = MonoidAlgebra.single g (r : R) :=
  univ2_cert_hasTrivialUnits_of_map homM159 (freeBallStr 4) M159B4.cnf
    (mkPres2Hom_evalStr repM159_ok)
    nodup_m159_b4 M159B4.bundle u
    (fun g hg => cover_m159_b4 g (hA g hg))
    (fun g hg => cover_m159_b4 g (hB g hg))

/-- **Theorem 5: `m100(2, 3)` (`HypUnit.M220Pres`) has only trivial units on `B(4)`.** -/
theorem m220_ball4_hasTrivialUnits
    {R : Type*} [Semiring R] [Nontrivial R] [NoZeroDivisors R]
    (u : (MonoidAlgebra R HypUnit.M220Pres)ˣ)
    (hA : ∀ g ∈ (u : MonoidAlgebra R HypUnit.M220Pres).coeff.support,
      g ∈ cayleyBall (HypUnit.relSet2 HypUnit.relsM220) 4)
    (hB : ∀ g ∈ ((u⁻¹ : (MonoidAlgebra R HypUnit.M220Pres)ˣ) :
        MonoidAlgebra R HypUnit.M220Pres).coeff.support,
      g ∈ cayleyBall (HypUnit.relSet2 HypUnit.relsM220) 4) :
    ∃ (g : HypUnit.M220Pres) (r : Rˣ),
      (u : MonoidAlgebra R HypUnit.M220Pres) = MonoidAlgebra.single g (r : R) :=
  univ2_cert_hasTrivialUnits_of_map homM220 (freeBallStr 4) M220B4.cnf
    (mkPres2Hom_evalStr repM220_ok)
    nodup_m220_b4 M220B4.bundle u
    (fun g hg => cover_m220_b4 g (hA g hg))
    (fun g hg => cover_m220_b4 g (hB g hg))

/-- **Theorem 6: `s297(-1, 3)` (`HypUnit.S297Pres`) has only trivial units on `B(4)`.** -/
theorem s297_ball4_hasTrivialUnits
    {R : Type*} [Semiring R] [Nontrivial R] [NoZeroDivisors R]
    (u : (MonoidAlgebra R HypUnit.S297Pres)ˣ)
    (hA : ∀ g ∈ (u : MonoidAlgebra R HypUnit.S297Pres).coeff.support,
      g ∈ cayleyBall (HypUnit.relSet2 HypUnit.relsS297) 4)
    (hB : ∀ g ∈ ((u⁻¹ : (MonoidAlgebra R HypUnit.S297Pres)ˣ) :
        MonoidAlgebra R HypUnit.S297Pres).coeff.support,
      g ∈ cayleyBall (HypUnit.relSet2 HypUnit.relsS297) 4) :
    ∃ (g : HypUnit.S297Pres) (r : Rˣ),
      (u : MonoidAlgebra R HypUnit.S297Pres) = MonoidAlgebra.single g (r : R) :=
  univ2_cert_hasTrivialUnits_of_map homS297 (freeBallStr 4) S297B4.cnf
    (mkPres2Hom_evalStr repS297_ok)
    nodup_s297_b4 S297B4.bundle u
    (fun g hg => cover_s297_b4 g (hA g hg))
    (fun g hg => cover_s297_b4 g (hB g hg))

/-- **Theorem 7: `m017(-4, 3)` (`Classify.CensusGroup96`) has only trivial units on `B(4)`.** -/
theorem m96_ball4_hasTrivialUnits
    {R : Type*} [Semiring R] [Nontrivial R] [NoZeroDivisors R]
    (u : (MonoidAlgebra R Classify.CensusGroup96)ˣ)
    (hA : ∀ g ∈ (u : MonoidAlgebra R Classify.CensusGroup96).coeff.support,
      g ∈ cayleyBall (Classify.relSet Classify.relsM96) 4)
    (hB : ∀ g ∈ ((u⁻¹ : (MonoidAlgebra R Classify.CensusGroup96)ˣ) :
        MonoidAlgebra R Classify.CensusGroup96).coeff.support,
      g ∈ cayleyBall (Classify.relSet Classify.relsM96) 4) :
    ∃ (g : Classify.CensusGroup96) (r : Rˣ),
      (u : MonoidAlgebra R Classify.CensusGroup96) = MonoidAlgebra.single g (r : R) :=
  univ2_cert_hasTrivialUnits_of_map homM96 (freeBallStr 4) M96B4.cnf
    (mkClassifyHom_evalStr repM96_ok)
    nodup_m96_b4 M96B4.bundle u
    (fun g hg => cover_m96_b4 g (hA g hg))
    (fun g hg => cover_m96_b4 g (hB g hg))

/-! ### 3. Lifted symmetric witness-closure `U` all-domain unit exclusions -/

/-- **Theorem 8: `m016(-2, 3)` (`HypUnit.M46Pres`) has only trivial units on its symmetric
witness closure `U = A ∪ B ∪ A⁻¹ ∪ B⁻¹` (`63` elements).** -/
theorem m46_witnessClosure_hasTrivialUnits
    {R : Type*} [Semiring R] [Nontrivial R] [NoZeroDivisors R]
    (u : (MonoidAlgebra R HypUnit.M46Pres)ˣ)
    (hA : ∀ g ∈ (u : MonoidAlgebra R HypUnit.M46Pres).coeff.support,
      g ∈ symClosure (HypUnit.m46WitnessA : Set HypUnit.M46Pres)
        (HypUnit.m46WitnessB : Set HypUnit.M46Pres))
    (hB : ∀ g ∈ ((u⁻¹ : (MonoidAlgebra R HypUnit.M46Pres)ˣ) :
        MonoidAlgebra R HypUnit.M46Pres).coeff.support,
      g ∈ symClosure (HypUnit.m46WitnessA : Set HypUnit.M46Pres)
        (HypUnit.m46WitnessB : Set HypUnit.M46Pres)) :
    ∃ (g : HypUnit.M46Pres) (r : Rˣ),
      (u : MonoidAlgebra R HypUnit.M46Pres) = MonoidAlgebra.single g (r : R) :=
  univ2_cert_hasTrivialUnits_of_map homM46 wordsM46U63 M46U63.cnf
    (mkPres2Hom_evalStr repM46_ok)
    nodup_m46_u63 M46U63.bundle u
    (fun g hg => cover_m46_u63 g (hA g hg))
    (fun g hg => cover_m46_u63 g (hB g hg))

/-- **Theorem 9: `m159(2, 3)` (`HypUnit.M159Pres`) has only trivial units on its symmetric
witness closure `U = A ∪ B ∪ A⁻¹ ∪ B⁻¹` (`160` elements).** -/
theorem m159_witnessClosure_hasTrivialUnits
    {R : Type*} [Semiring R] [Nontrivial R] [NoZeroDivisors R]
    (u : (MonoidAlgebra R HypUnit.M159Pres)ˣ)
    (hA : ∀ g ∈ (u : MonoidAlgebra R HypUnit.M159Pres).coeff.support,
      g ∈ symClosure (HypUnit.m159WitnessA : Set HypUnit.M159Pres)
        (HypUnit.m159WitnessB : Set HypUnit.M159Pres))
    (hB : ∀ g ∈ ((u⁻¹ : (MonoidAlgebra R HypUnit.M159Pres)ˣ) :
        MonoidAlgebra R HypUnit.M159Pres).coeff.support,
      g ∈ symClosure (HypUnit.m159WitnessA : Set HypUnit.M159Pres)
        (HypUnit.m159WitnessB : Set HypUnit.M159Pres)) :
    ∃ (g : HypUnit.M159Pres) (r : Rˣ),
      (u : MonoidAlgebra R HypUnit.M159Pres) = MonoidAlgebra.single g (r : R) :=
  univ2_cert_hasTrivialUnits_of_map homM159 wordsM159U160 M159U160.cnf
    (mkPres2Hom_evalStr repM159_ok)
    nodup_m159_u160 M159U160.bundle u
    (fun g hg => cover_m159_u160 g (hA g hg))
    (fun g hg => cover_m159_u160 g (hB g hg))

/-- **Theorem 10: `s297(-1, 3)` (`HypUnit.S297Pres`) has only trivial units on its symmetric
witness closure `U = A ∪ B ∪ A⁻¹ ∪ B⁻¹` (`335` elements).** -/
theorem s297_witnessClosure_hasTrivialUnits
    {R : Type*} [Semiring R] [Nontrivial R] [NoZeroDivisors R]
    (u : (MonoidAlgebra R HypUnit.S297Pres)ˣ)
    (hA : ∀ g ∈ (u : MonoidAlgebra R HypUnit.S297Pres).coeff.support,
      g ∈ symClosure (s297WitnessA : Set HypUnit.S297Pres)
        (s297WitnessB : Set HypUnit.S297Pres))
    (hB : ∀ g ∈ ((u⁻¹ : (MonoidAlgebra R HypUnit.S297Pres)ˣ) :
        MonoidAlgebra R HypUnit.S297Pres).coeff.support,
      g ∈ symClosure (s297WitnessA : Set HypUnit.S297Pres)
        (s297WitnessB : Set HypUnit.S297Pres)) :
    ∃ (g : HypUnit.S297Pres) (r : Rˣ),
      (u : MonoidAlgebra R HypUnit.S297Pres) = MonoidAlgebra.single g (r : R) :=
  univ2_cert_hasTrivialUnits_of_map homS297 wordsS297U335 S297U335.cnf
    (mkPres2Hom_evalStr repS297_ok)
    nodup_s297_u335 S297U335.bundle u
    (fun g hg => cover_s297_u335 g (hA g hg))
    (fun g hg => cover_s297_u335 g (hB g hg))

/-- **Theorem 11: `m017(-4, 3)` (`Classify.CensusGroup96`) has only trivial units on its symmetric
witness closure `U = A ∪ B ∪ A⁻¹ ∪ B⁻¹` (`79` elements).** -/
theorem m96_witnessClosure_hasTrivialUnits
    {R : Type*} [Semiring R] [Nontrivial R] [NoZeroDivisors R]
    (u : (MonoidAlgebra R Classify.CensusGroup96)ˣ)
    (hA : ∀ g ∈ (u : MonoidAlgebra R Classify.CensusGroup96).coeff.support,
      g ∈ symClosure (m96WitnessA : Set Classify.CensusGroup96)
        (m96WitnessB : Set Classify.CensusGroup96))
    (hB : ∀ g ∈ ((u⁻¹ : (MonoidAlgebra R Classify.CensusGroup96)ˣ) :
        MonoidAlgebra R Classify.CensusGroup96).coeff.support,
      g ∈ symClosure (m96WitnessA : Set Classify.CensusGroup96)
        (m96WitnessB : Set Classify.CensusGroup96)) :
    ∃ (g : Classify.CensusGroup96) (r : Rˣ),
      (u : MonoidAlgebra R Classify.CensusGroup96) = MonoidAlgebra.single g (r : R) :=
  univ2_cert_hasTrivialUnits_of_map homM96 wordsM96U79 M96U79.cnf
    (mkClassifyHom_evalStr repM96_ok)
    nodup_m96_u79 M96U79.bundle u
    (fun g hg => cover_m96_u79 g (hA g hg))
    (fun g hg => cover_m96_u79 g (hB g hg))

/-! ### 4. Lifted difference-set `Diff(A⁻¹A, BB⁻¹)` `𝔽₂` and ternary char-0 unit exclusions -/

/-- Lift an `𝔽₂` trivial-unit theorem on `(S₁, S₂)` to ternary units over any ring of
characteristic `0` via `ternary_charZero_unit_reduces_zmod2`. -/
private theorem ternary_trivial_of_f2_trivial
    {G : Type*} [Group G] {S₁ S₂ : Set G}
    (hf2 : ∀ u₂ : (MonoidAlgebra (ZMod 2) G)ˣ,
      (∀ g ∈ (u₂ : MonoidAlgebra (ZMod 2) G).coeff.support, g ∈ S₁) →
      (∀ g ∈ ((u₂⁻¹ : (MonoidAlgebra (ZMod 2) G)ˣ) : MonoidAlgebra (ZMod 2) G).coeff.support,
        g ∈ S₂) →
      ∃ (g : G) (r : (ZMod 2)ˣ),
        (u₂ : MonoidAlgebra (ZMod 2) G) = MonoidAlgebra.single g (r : ZMod 2))
    {R : Type*} [Ring R] [CharZero R] (u : (MonoidAlgebra R G)ˣ)
    (hternA : ∀ g : G,
      (u : MonoidAlgebra R G).coeff g = 0 ∨
      (u : MonoidAlgebra R G).coeff g = 1 ∨
      (u : MonoidAlgebra R G).coeff g = -1)
    (hternB : ∀ g : G,
      ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff g = 0 ∨
      ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff g = 1 ∨
      ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff g = -1)
    (hA : ∀ g ∈ (u : MonoidAlgebra R G).coeff.support, g ∈ S₁)
    (hB : ∀ g ∈ ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G).coeff.support, g ∈ S₂) :
    ∃ (g : G) (r : Rˣ), (u : MonoidAlgebra R G) = MonoidAlgebra.single g (r : R) := by
  classical
  obtain ⟨u₂, hsuppA, hsuppB⟩ :=
    SatLift.Soundness.ternary_charZero_unit_reduces_zmod2 u hternA hternB
  obtain ⟨g, r₂, hu₂⟩ :=
    hf2 u₂ (fun x hx => hA x (hsuppA ▸ hx)) (fun x hx => hB x (hsuppB ▸ hx))
  have hsupp_eq : (u : MonoidAlgebra R G).coeff.support = {g} := by
    rw [← hsuppA, hu₂]
    ext x
    simp only [Finsupp.mem_support_iff, Finset.mem_singleton, MonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    split_ifs with hgx
    · subst hgx; exact ⟨fun _ => rfl, fun _ => r₂.ne_zero⟩
    · exact ⟨fun h => absurd rfl h, fun h => absurd h.symm hgx⟩
  have hg_mem : g ∈ (u : MonoidAlgebra R G).coeff.support := by
    rw [hsupp_eq]; exact Finset.mem_singleton_self g
  have hne : (u : MonoidAlgebra R G).coeff g ≠ 0 := Finsupp.mem_support_iff.mp hg_mem
  rcases hternA g with h0 | h1 | hm1
  · exact absurd h0 hne
  · refine ⟨g, 1, ?_⟩
    ext x
    by_cases hxg : x = g
    · subst hxg; simp [h1]
    · have hxnot : x ∉ (u : MonoidAlgebra R G).coeff.support := by
        rw [hsupp_eq, Finset.mem_singleton]; exact hxg
      rw [Finsupp.notMem_support_iff.mp hxnot, MonoidAlgebra.coeff_single]
      simp [Ne.symm hxg]
  · refine ⟨g, -1, ?_⟩
    ext x
    by_cases hxg : x = g
    · subst hxg; simp [hm1]
    · have hxnot : x ∉ (u : MonoidAlgebra R G).coeff.support := by
        rw [hsupp_eq, Finset.mem_singleton]; exact hxg
      rw [Finsupp.notMem_support_iff.mp hxnot, MonoidAlgebra.coeff_single]
      simp [Ne.symm hxg]

/-- **Theorem 12: `m016(-2, 3)` (`HypUnit.M46Pres`) has no nontrivial `𝔽₂` or ternary char-0
unit on its two-sided difference-set lift `(A⁻¹A, BB⁻¹)` (`173 × 173`).** -/
theorem m46_diff173_no_f2_or_ternary_unit :
    (∀ u : (MonoidAlgebra (ZMod 2) HypUnit.M46Pres)ˣ,
      (∀ g ∈ (u : MonoidAlgebra (ZMod 2) HypUnit.M46Pres).coeff.support,
        g ∈ leftDiffSet (HypUnit.m46WitnessA : Set HypUnit.M46Pres)) →
      (∀ g ∈ ((u⁻¹ : (MonoidAlgebra (ZMod 2) HypUnit.M46Pres)ˣ) :
          MonoidAlgebra (ZMod 2) HypUnit.M46Pres).coeff.support,
        g ∈ rightDiffSet (HypUnit.m46WitnessB : Set HypUnit.M46Pres)) →
      ∃ (g : HypUnit.M46Pres) (r : (ZMod 2)ˣ),
        (u : MonoidAlgebra (ZMod 2) HypUnit.M46Pres) = MonoidAlgebra.single g (r : ZMod 2)) ∧
    (∀ {R : Type*} [Ring R] [CharZero R] (u : (MonoidAlgebra R HypUnit.M46Pres)ˣ),
      (∀ g : HypUnit.M46Pres,
        (u : MonoidAlgebra R HypUnit.M46Pres).coeff g = 0 ∨
        (u : MonoidAlgebra R HypUnit.M46Pres).coeff g = 1 ∨
        (u : MonoidAlgebra R HypUnit.M46Pres).coeff g = -1) →
      (∀ g : HypUnit.M46Pres,
        ((u⁻¹ : (MonoidAlgebra R HypUnit.M46Pres)ˣ) :
          MonoidAlgebra R HypUnit.M46Pres).coeff g = 0 ∨
        ((u⁻¹ : (MonoidAlgebra R HypUnit.M46Pres)ˣ) :
          MonoidAlgebra R HypUnit.M46Pres).coeff g = 1 ∨
        ((u⁻¹ : (MonoidAlgebra R HypUnit.M46Pres)ˣ) :
          MonoidAlgebra R HypUnit.M46Pres).coeff g = -1) →
      (∀ g ∈ (u : MonoidAlgebra R HypUnit.M46Pres).coeff.support,
        g ∈ leftDiffSet (HypUnit.m46WitnessA : Set HypUnit.M46Pres)) →
      (∀ g ∈ ((u⁻¹ : (MonoidAlgebra R HypUnit.M46Pres)ˣ) :
          MonoidAlgebra R HypUnit.M46Pres).coeff.support,
        g ∈ rightDiffSet (HypUnit.m46WitnessB : Set HypUnit.M46Pres)) →
      ∃ (g : HypUnit.M46Pres) (r : Rˣ),
        (u : MonoidAlgebra R HypUnit.M46Pres) = MonoidAlgebra.single g (r : R)) := by
  have hf2 : ∀ u : (MonoidAlgebra (ZMod 2) HypUnit.M46Pres)ˣ,
      (∀ g ∈ (u : MonoidAlgebra (ZMod 2) HypUnit.M46Pres).coeff.support,
        g ∈ leftDiffSet (HypUnit.m46WitnessA : Set HypUnit.M46Pres)) →
      (∀ g ∈ ((u⁻¹ : (MonoidAlgebra (ZMod 2) HypUnit.M46Pres)ˣ) :
          MonoidAlgebra (ZMod 2) HypUnit.M46Pres).coeff.support,
        g ∈ rightDiffSet (HypUnit.m46WitnessB : Set HypUnit.M46Pres)) →
      ∃ (g : HypUnit.M46Pres) (r : (ZMod 2)ˣ),
        (u : MonoidAlgebra (ZMod 2) HypUnit.M46Pres) = MonoidAlgebra.single g (r : ZMod 2) :=
    fun u hA hB =>
      f2_cert_hasTrivialUnits_of_map homM46 wordsM46DiffL wordsM46DiffR M46Diff173.cnf
        (mkPres2Hom_evalStr repM46_ok) (mkPres2Hom_evalStr repM46_ok)
        nodup_m46_diffL nodup_m46_diffR M46Diff173.bundle u
        (fun g hg => cover_m46_diffL g (hA g hg))
        (fun g hg => cover_m46_diffR g (hB g hg))
  exact ⟨hf2, fun u hternA hternB hA hB =>
    ternary_trivial_of_f2_trivial hf2 u hternA hternB hA hB⟩

/-- **Theorem 13: `m003(-4, 3)` (`Classify.CensusGroup3`) has no nontrivial `𝔽₂` or ternary
char-0 unit on its two-sided difference-set lift `(A⁻¹A, BB⁻¹)` (`101 × 277`).** -/
theorem m3_diff101x277_no_f2_or_ternary_unit :
    (∀ u : (MonoidAlgebra (ZMod 2) Classify.CensusGroup3)ˣ,
      (∀ g ∈ (u : MonoidAlgebra (ZMod 2) Classify.CensusGroup3).coeff.support,
        g ∈ leftDiffSet (m3WitnessA : Set Classify.CensusGroup3)) →
      (∀ g ∈ ((u⁻¹ : (MonoidAlgebra (ZMod 2) Classify.CensusGroup3)ˣ) :
          MonoidAlgebra (ZMod 2) Classify.CensusGroup3).coeff.support,
        g ∈ rightDiffSet (m3WitnessB : Set Classify.CensusGroup3)) →
      ∃ (g : Classify.CensusGroup3) (r : (ZMod 2)ˣ),
        (u : MonoidAlgebra (ZMod 2) Classify.CensusGroup3) = MonoidAlgebra.single g (r : ZMod 2)) ∧
    (∀ {R : Type*} [Ring R] [CharZero R] (u : (MonoidAlgebra R Classify.CensusGroup3)ˣ),
      (∀ g : Classify.CensusGroup3,
        (u : MonoidAlgebra R Classify.CensusGroup3).coeff g = 0 ∨
        (u : MonoidAlgebra R Classify.CensusGroup3).coeff g = 1 ∨
        (u : MonoidAlgebra R Classify.CensusGroup3).coeff g = -1) →
      (∀ g : Classify.CensusGroup3,
        ((u⁻¹ : (MonoidAlgebra R Classify.CensusGroup3)ˣ) :
          MonoidAlgebra R Classify.CensusGroup3).coeff g = 0 ∨
        ((u⁻¹ : (MonoidAlgebra R Classify.CensusGroup3)ˣ) :
          MonoidAlgebra R Classify.CensusGroup3).coeff g = 1 ∨
        ((u⁻¹ : (MonoidAlgebra R Classify.CensusGroup3)ˣ) :
          MonoidAlgebra R Classify.CensusGroup3).coeff g = -1) →
      (∀ g ∈ (u : MonoidAlgebra R Classify.CensusGroup3).coeff.support,
        g ∈ leftDiffSet (m3WitnessA : Set Classify.CensusGroup3)) →
      (∀ g ∈ ((u⁻¹ : (MonoidAlgebra R Classify.CensusGroup3)ˣ) :
          MonoidAlgebra R Classify.CensusGroup3).coeff.support,
        g ∈ rightDiffSet (m3WitnessB : Set Classify.CensusGroup3)) →
      ∃ (g : Classify.CensusGroup3) (r : Rˣ),
        (u : MonoidAlgebra R Classify.CensusGroup3) = MonoidAlgebra.single g (r : R)) := by
  have hf2 : ∀ u : (MonoidAlgebra (ZMod 2) Classify.CensusGroup3)ˣ,
      (∀ g ∈ (u : MonoidAlgebra (ZMod 2) Classify.CensusGroup3).coeff.support,
        g ∈ leftDiffSet (m3WitnessA : Set Classify.CensusGroup3)) →
      (∀ g ∈ ((u⁻¹ : (MonoidAlgebra (ZMod 2) Classify.CensusGroup3)ˣ) :
          MonoidAlgebra (ZMod 2) Classify.CensusGroup3).coeff.support,
        g ∈ rightDiffSet (m3WitnessB : Set Classify.CensusGroup3)) →
      ∃ (g : Classify.CensusGroup3) (r : (ZMod 2)ˣ),
        (u : MonoidAlgebra (ZMod 2) Classify.CensusGroup3) = MonoidAlgebra.single g (r : ZMod 2) :=
    fun u hA hB =>
      f2_cert_hasTrivialUnits_of_map homM3 wordsM3DiffL wordsM3DiffR M3Diff101x277.cnf
        (mkClassifyHom_evalStr repM3_ok) (mkClassifyHom_evalStr repM3_ok)
        nodup_m3_diffL nodup_m3_diffR M3Diff101x277.bundle u
        (fun g hg => cover_m3_diffL g (hA g hg))
        (fun g hg => cover_m3_diffR g (hB g hg))
  exact ⟨hf2, fun u hternA hternB hA hB =>
    ternary_trivial_of_f2_trivial hf2 u hternA hternB hA hB⟩

end SatLift.Proved
