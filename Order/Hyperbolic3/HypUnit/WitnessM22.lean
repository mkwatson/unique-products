/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.HypUnit.Statement
import Order.Hyperbolic3.HypUnit.WitnessChecker
import Order.Hyperbolic3.HypUnit.DoubleFibre

/-!
# Certified Characteristic `≠ 2` Zero-Divisor Exclusion for `m010(-2, 3)` (`M22Pres`, Theorem 14)

This module proves `HypUnit.Proved.m22_witness_no_exact_zd_charNeTwo` via a compact 65-edge exact
integer (`m = 0`, weight sum `1`) double-fibre syzygy backed by 13 relator-rewriting scripts and
a verified `SL₂(ℤ/500000009ℤ)` representation.
-/

@[expose] public section

namespace HypUnit.WitnessM22

open HypUnit HypUnit.Proved HypUnit.WitnessChecker

private def m22Rep : SL2ModRep :=
  ⟨500000009,
   ⟨0, 500000008, 1, 309137408⟩,
   ⟨1, 207410252, 245887036, 182302235⟩⟩

private def m22Dict : List (Word2 × List RewriteStep) := [
  (parseWord2 "", []),
  (parseWord2 "AAAbABABAb", [rf 0 0 7]),
  (parseWord2 "AAbbaBabbaBabb", [ri 0 1 11]),
  (parseWord2 "AAbABAbAAbbaBabb", [ri 6 1 12, rf 0 0 6]),
  (parseWord2 "AAbbaBabAbAAbbaBabbAbb", [ri 9 1 12, rf 8 0 1, ri 0 1 11]),
  (parseWord2 "AAbAbAAbbaBabbAbbaBabb", [ri 4 1 12, ri 6 1 12, rf 0 0 6]),
  (parseWord2 "AAAbABABaBBAbABBAbAB", [rf 8 1 4, rf 0 0 7]),
  (parseWord2 "AAbABAbaBabbAAbb", [ri 6 1 3, rf 0 0 6]),
  (parseWord2 "AAbbAAbbaBabABAb", [ri 2 1 13, rf 0 0 7]),
  (parseWord2 "AAAbAbAAbbaBabbaBBAb", [ri 5 1 12, rf 0 0 7]),
  (parseWord2 "AAAbABaBBAbABBAbABBBAb", [rf 6 1 4, rf 0 0 7]),
  (parseWord2 "AAAbABBaaaBabb", [ri 6 0 7, rf 0 0 7]),
  (parseWord2 "AAbABABaaBabab", [ri 7 0 5, rf 0 0 6])
]

private def m22Mod0Certs : List EdgeCert := [
  ⟨0, 1, 58, 22, 0, 0, false, 1⟩, ⟨0, 3, 58, 46, 1, 8, true, -1⟩,
  ⟨0, 4, 58, 38, 2, 8, false, 1⟩, ⟨0, 8, 58, 9, 2, 13, false, 1⟩,
  ⟨0, 9, 58, 6, 0, 0, false, 1⟩, ⟨0, 13, 58, 43, 3, 15, true, -2⟩,
  ⟨0, 14, 58, 50, 2, 8, false, -2⟩, ⟨0, 15, 58, 10, 1, 8, true, -2⟩,
  ⟨0, 16, 58, 12, 1, 8, true, 1⟩, ⟨0, 17, 58, 25, 2, 13, false, 1⟩,
  ⟨0, 18, 58, 11, 1, 8, true, 1⟩, ⟨0, 20, 58, 0, 0, 0, false, -1⟩,
  ⟨0, 21, 58, 32, 2, 8, false, 1⟩, ⟨0, 23, 58, 16, 2, 8, false, 1⟩,
  ⟨0, 24, 58, 44, 0, 0, false, 1⟩, ⟨0, 25, 58, 33, 0, 0, false, -2⟩,
  ⟨0, 26, 58, 31, 0, 0, false, 1⟩, ⟨0, 28, 58, 18, 2, 8, false, 1⟩,
  ⟨0, 29, 49, 48, 1, 5, true, 3⟩, ⟨0, 34, 58, 15, 4, 18, false, -2⟩,
  ⟨0, 35, 58, 1, 2, 13, false, 1⟩, ⟨0, 36, 58, 13, 5, 21, false, -2⟩,
  ⟨0, 37, 58, 26, 6, 10, true, -2⟩, ⟨0, 38, 58, 7, 7, 15, true, 1⟩,
  ⟨0, 40, 58, 27, 2, 8, false, -2⟩, ⟨0, 41, 49, 34, 8, 3, true, -3⟩,
  ⟨0, 42, 58, 52, 2, 8, false, 1⟩, ⟨0, 44, 58, 2, 2, 8, false, 1⟩,
  ⟨0, 45, 58, 30, 2, 8, false, 1⟩, ⟨0, 48, 58, 51, 9, 14, false, 1⟩,
  ⟨0, 49, 58, 3, 2, 8, false, -1⟩, ⟨0, 51, 58, 39, 1, 8, true, 1⟩,
  ⟨1, 4, 69, 39, 0, 0, false, -1⟩, ⟨1, 8, 69, 2, 1, 7, false, -1⟩,
  ⟨1, 14, 69, 46, 0, 0, false, -1⟩, ⟨1, 17, 69, 32, 1, 7, false, -1⟩,
  ⟨1, 19, 42, 25, 0, 0, false, -3⟩, ⟨1, 20, 69, 7, 10, 7, false, -1⟩,
  ⟨1, 23, 69, 30, 0, 0, false, -1⟩, ⟨1, 24, 69, 0, 0, 0, false, -1⟩,
  ⟨1, 28, 69, 12, 0, 0, false, -1⟩, ⟨1, 34, 69, 52, 8, 13, false, -1⟩,
  ⟨1, 35, 69, 31, 11, 0, true, -1⟩, ⟨1, 36, 69, 10, 9, 16, false, 2⟩,
  ⟨1, 37, 69, 27, 12, 2, true, 2⟩, ⟨1, 40, 69, 43, 0, 0, false, 2⟩,
  ⟨1, 41, 42, 26, 2, 0, true, 3⟩, ⟨1, 42, 69, 11, 0, 0, false, -1⟩,
  ⟨1, 45, 69, 33, 0, 0, false, 2⟩, ⟨1, 48, 69, 50, 1, 5, false, 2⟩,
  ⟨1, 49, 69, 5, 0, 0, false, 1⟩, ⟨2, 0, 10, 24, 0, 0, false, 3⟩,
  ⟨2, 3, 19, 46, 1, 8, true, -1⟩, ⟨2, 29, 42, 14, 2, 9, true, -3⟩,
  ⟨2, 47, 19, 5, 2, 8, false, 1⟩, ⟨3, 0, 55, 24, 0, 0, false, -1⟩,
  ⟨3, 3, 48, 46, 1, 6, true, 2⟩, ⟨3, 6, 55, 21, 0, 0, false, 1⟩,
  ⟨3, 29, 24, 5, 0, 0, false, -2⟩, ⟨5, 0, 12, 24, 0, 0, false, -2⟩,
  ⟨5, 3, 51, 46, 12, 4, false, -1⟩, ⟨5, 22, 51, 47, 1, 5, false, 1⟩,
  ⟨5, 29, 24, 46, 0, 0, false, 2⟩, ⟨10, 19, 42, 45, 2, 9, true, 3⟩,
  ⟨12, 0, 48, 20, 0, 0, false, -2⟩
]

private theorem m22Mod0_ok :
    checkSyzygy relsM22 m22Rep m22WitnessAWords m22WitnessBWords
      m22Dict 0 m22Mod0Certs = true := by
  decide +kernel

/-- **Theorem 14 (Proved): Characteristic `≠ 2` exact-support zero-divisor exclusion on
`m010(-2, 3)` (`M22Pres`).** -/
theorem m22_witness_no_exact_zd_charNeTwo
    {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (u v : MonoidAlgebra K M22Pres)
    (hA : u.coeff.support = m22WitnessA) (hB : v.coeff.support = m22WitnessB)
    (huv : u * v = 0) : False := by
  classical
  have hs := checkSyzygy_sound relsM22 m22Rep m22WitnessAWords m22WitnessBWords m22Dict 0
    m22Mod0Certs m22Mod0_ok
  rcases hs with ⟨hvalid, hdegA, hdegB, hodd, _⟩
  have hA' : u.coeff.support = (m22WitnessAWords.map (evalPres2 relsM22)).toFinset := by
    rw [hA]; unfold m22WitnessA; congr 1
  have hB' : v.coeff.support = (m22WitnessBWords.map (evalPres2 relsM22)).toFinset := by
    rw [hB]; unfold m22WitnessB; congr 1
  have hdegA0 : ∀ a ∈ u.coeff.support,
      doubleFibreDegA (m22Mod0Certs.map
        (edgeCertToEdge relsM22 m22WitnessAWords m22WitnessBWords)) a = 0 := by
    intro a ha
    have hd := hdegA a (hA' ▸ ha)
    simpa using hd
  have hdegB0 : ∀ b ∈ v.coeff.support,
      doubleFibreDegB (m22Mod0Certs.map
        (edgeCertToEdge relsM22 m22WitnessAWords m22WitnessBWords)) b = 0 := by
    intro b hb
    have hd := hdegB b (hB' ▸ hb)
    simpa using hd
  exact (HypUnit.Proved.doubleFibre_oddCycle_no_unit_charNeTwo h2 u v
    (m22Mod0Certs.map (edgeCertToEdge relsM22 m22WitnessAWords m22WitnessBWords))
    hdegA0 hdegB0 hodd).2 huv (by rwa [hA', hB'])

end HypUnit.WitnessM22
