/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.Hyperbolic3.Census.Statement
public import Order.Hyperbolic3.Census.Soundness

/-!
# Compact Readable Certificate Constructors and Chunked Checking Helpers

This module provides concise, human-readable constructors for 2-generator words, rewrite steps,
and witness-table partner entries, together with a row-chunked soundness lemma so large witness
tables stay readable and verify under default `maxHeartbeats` via `decide +kernel`.
-/

@[expose] public section

namespace Classify.Codec

open Classify

/-- Generator `a` (`g0`). -/
def a : Fin 2 × Bool := g0

/-- Inverse generator `a⁻¹` (`G0`). -/
def A : Fin 2 × Bool := G0

/-- Generator `b` (`g1`). -/
def b : Fin 2 × Bool := g1

/-- Inverse generator `b⁻¹` (`G1`). -/
def B : Fin 2 × Bool := G1

/-- Uninverted relator insertion step at `pos` using relator `relIdx` rotated by `rot`. -/
def rf (pos relIdx rot : ℕ) : RewriteStep :=
  ⟨pos, relIdx, rot, false⟩

/-- Inverted relator insertion step at `pos` using relator `relIdx` rotated by `rot`. -/
def ri (pos relIdx rot : ℕ) : RewriteStep :=
  ⟨pos, relIdx, rot, true⟩

/-- Trivial free-group partner entry (`dictIdx = 0`, `rot = 0`, `inv = false`). -/
def z (row col : ℕ) : PartnerEntry :=
  ⟨row, col, 0, 0, false⟩

/-- Uninverted dictionary partner entry (`inv = false`). -/
def p (row col dictIdx rot : ℕ) : PartnerEntry :=
  ⟨row, col, dictIdx, rot, false⟩

/-- Inverted dictionary partner entry (`inv = true`). -/
def q (row col dictIdx rot : ℕ) : PartnerEntry :=
  ⟨row, col, dictIdx, rot, true⟩

/-- Check a single row `i` of a witness table (`A[i]` paired with `rowEntries`). -/
def checkWitnessRow {n : ℕ} (A B : List (Word n)) (idDict : List (Word n × RewriteScript))
    (i : ℕ) (ai : Word n) (rowEntries : List PartnerEntry) : Bool :=
  (rowEntries.length == B.length) &&
  (B.zipIdx.zip rowEntries).all fun ((bj, j), pe) ↦
    checkPartnerCell A B idDict i ai j bj pe

/-- Check a contiguous slice of witness-table rows starting at row index `offset`. -/
def checkWitnessRows {n : ℕ} (A B : List (Word n)) (idDict : List (Word n × RewriteScript))
    (offset : ℕ) (aSlice : List (Word n)) (pSlice : List (List PartnerEntry)) : Bool :=
  ((aSlice.zipIdx offset).zip pSlice).all fun ((ai, i), rowEntries) ↦
    checkWitnessRow A B idDict i ai rowEntries

/-- Check the witness-table core invariants (modular representation, nonempty sorted supports, and
dictionary scripts) independently of the partner rows. -/
def checkWitnessCore {n : ℕ} (R : List (Word n)) (rep : SL2ModRep n)
    (A B : List (Word n)) (idDict : List (Word n × RewriteScript)) : Bool :=
  checkRep R rep &&
  !A.isEmpty &&
  !B.isEmpty &&
  isStrictlySortedMat rep A &&
  isStrictlySortedMat rep B &&
  idDict.all (fun entry ↦ checkTrivial R entry.1 entry.2)

/-- Assemble a full `NonUPCert.witnessTable` check from checked core invariants, matching row count,
and checked partner rows. -/
lemma check_witnessTable_of_parts {n : ℕ} (R : List (Word n)) (rep : SL2ModRep n)
    (A B : List (Word n)) (idDict : List (Word n × RewriteScript))
    (partners : List (List PartnerEntry))
    (hcore : checkWitnessCore R rep A B idDict = true)
    (hlen : partners.length = A.length)
    (hrows : checkWitnessRows A B idDict 0 A partners = true) :
    (NonUPCert.witnessTable rep A B idDict partners).check R = true := by
  change (checkWitnessCore R rep A B idDict && (partners.length == A.length)) &&
    checkWitnessRows A B idDict 0 A partners = true
  rw [hcore, hlen, beq_self_eq_true, hrows]
  rfl

/-- Combine two adjacent checked row slices into one checked slice. -/
lemma checkWitnessRows_append {n : ℕ} (A B : List (Word n))
    (idDict : List (Word n × RewriteScript)) (offset : ℕ)
    (a₁ a₂ : List (Word n)) (p₁ p₂ : List (List PartnerEntry))
    (hlen : a₁.length = p₁.length)
    (h₁ : checkWitnessRows A B idDict offset a₁ p₁ = true)
    (h₂ : checkWitnessRows A B idDict (offset + a₁.length) a₂ p₂ = true) :
    checkWitnessRows A B idDict offset (a₁ ++ a₂) (p₁ ++ p₂) = true := by
  unfold checkWitnessRows at h₁ h₂ ⊢
  rw [List.zipIdx_append, List.zip_append (by simp [hlen]), List.all_append, h₁, h₂]
  rfl

end Classify.Codec
end
