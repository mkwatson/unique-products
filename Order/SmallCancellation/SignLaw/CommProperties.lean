/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Order.SmallCancellation.SignLaw.RAAG
public import Order.SmallCancellation.SignLaw.CommPieces
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic

/-!
# Abelianization, Monotone Bound, Non-UP, and Cubical/RAAG Obstructions for `CommBarrierGroup m`

This module proves Clauses 2–7 of `commutatorBarrier_cPrime_freeMonoids_h1Z2_not_uniqueProds`:

* Clause 2 (`commBarrierGroup_abelianization`): `Abelianization (CommBarrierGroup m) ≃*
  Multiplicative (ℤ × ℤ)` for all `m ≥ 1` (in fact all `m : ℕ`).
* Clause 3 (`commBarrierRels_signMonotone_le_five`): every contiguous `ε`-monotone subword of
  every `r ∈ Symmetrized (commBarrierRels m)` has length at most `5` for all `m ≥ 1`.
* Clauses 4–7 (parameterized by Greendlinger's lemma and the `C'(1/8)` torsion theorem):
  free generator positive submonoids for `m ≥ 20`; failure of `UniqueProds`, `Collision.Diffuse`,
  and `Collision.IsLeftOrderable` for `m ≥ 20` via `bipartite_graph_not_uniqueProds`;
  torsion-freeness, failure of every `CubeUP.IsCombPeakFree` pairing, and non-embeddability into
  every `CubeUP.RAAG Γ` for `m ≥ 28`; and existence of arbitrarily small `C'(λ)` instances.
-/

@[expose] public section

namespace SignLaw.Proof

open Classify Ivanov Finset

/-! ### Clause 2: `H₁(CommBarrierGroup m) ≃* Multiplicative (ℤ × ℤ)` -/

private lemma freeGroup_lift_commU {A : Type*} [CommGroup A] (f : Fin 2 → A) :
    FreeGroup.lift f (FreeGroup.mk commU) = 1 := by
  have h : FreeGroup.mk commU =
      FreeGroup.of 0 * (FreeGroup.of 1 * ((FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹)) := by
    change FreeGroup.mk [g0, g1, G0, G1] = _
    rw [freeGroup_mk_cons, freeGroup_mk_cons, freeGroup_mk_cons, freeGroup_mk_cons,
      freeGroup_mk_nil, mul_one]
    rfl
  rw [h, map_mul, map_mul, map_mul, map_inv, map_inv]
  have hof : ∀ x : Fin 2, FreeGroup.lift f (FreeGroup.of x) = f x := fun _ ↦ by simp
  rw [hof, hof]
  have hcomm : f 0 * (f 1 * ((f 0)⁻¹ * (f 1)⁻¹)) =
      (f 0 * (f 0)⁻¹) * (f 1 * (f 1)⁻¹) := by ac_rfl
  rw [hcomm, mul_inv_cancel, mul_inv_cancel, mul_one]

private lemma freeGroup_lift_commUInv {A : Type*} [CommGroup A] (f : Fin 2 → A) :
    FreeGroup.lift f (FreeGroup.mk commUInv) = 1 := by
  rw [commUInv, freeGroup_mk_wordInv, map_inv, freeGroup_lift_commU, inv_one]

private lemma freeGroup_lift_commS {A : Type*} [CommGroup A] (f : Fin 2 → A) :
    FreeGroup.lift f (FreeGroup.mk commS) = 1 := by
  have h : FreeGroup.mk commS =
      (FreeGroup.of 1)⁻¹ * ((FreeGroup.of 0)⁻¹ * ((FreeGroup.of 0)⁻¹ *
        (FreeGroup.of 1 * (FreeGroup.of 0 * FreeGroup.of 0)))) := by
    change FreeGroup.mk [G1, G0, G0, g1, g0, g0] = _
    rw [freeGroup_mk_cons, freeGroup_mk_cons, freeGroup_mk_cons, freeGroup_mk_cons,
      freeGroup_mk_cons, freeGroup_mk_cons, freeGroup_mk_nil, mul_one]
    rfl
  rw [h, map_mul, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv]
  have hof : ∀ x : Fin 2, FreeGroup.lift f (FreeGroup.of x) = f x := fun _ ↦ by simp
  rw [hof, hof]
  have hcomm : (f 1)⁻¹ * ((f 0)⁻¹ * ((f 0)⁻¹ * (f 1 * (f 0 * f 0)))) =
      ((f 1)⁻¹ * f 1) * (((f 0)⁻¹ * f 0) * ((f 0)⁻¹ * f 0)) := by
    ac_rfl
  rw [hcomm, inv_mul_cancel, inv_mul_cancel, mul_one, mul_one]

private lemma freeGroup_lift_commWord {A : Type*} [CommGroup A] (f : Fin 2 → A)
    {v : Word 2} (hv : FreeGroup.lift f (FreeGroup.mk v) = 1) (m : ℕ) :
    FreeGroup.lift f (FreeGroup.mk (commWord v m)) = 1 := by
  induction m with
  | zero => simp [commWord, freeGroup_mk_nil]
  | succ m ih =>
    rw [commWord_succ, freeGroup_mk_append, freeGroup_mk_append, freeGroup_mk_repeatWord,
      map_mul, map_mul, map_pow, ih, hv, one_pow, freeGroup_lift_commS, one_mul, mul_one]

/-- Clause 2: `Abelianization (CommBarrierGroup m) ≃* Multiplicative (ℤ × ℤ)` for all
`m ≥ 1`. -/
theorem commBarrierGroup_abelianization (m : ℕ) :
    Nonempty (Abelianization (CommBarrierGroup m) ≃* Multiplicative (ℤ × ℤ)) := by
  let genMap : Fin 2 → Multiplicative (ℤ × ℤ) := fun i ↦
    if i = 0 then Multiplicative.ofAdd (1, 0) else Multiplicative.ofAdd (0, 1)
  have hrel : ∀ r ∈ relSet (commBarrierRels m), FreeGroup.lift genMap r = 1 := by
    rintro r ⟨w, hw, rfl⟩
    rw [commBarrierRels_eq] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact freeGroup_lift_commWord genMap (freeGroup_lift_commU genMap) m
    · exact freeGroup_lift_commWord genMap (freeGroup_lift_commUInv genMap) m
  let toZ2G : CommBarrierGroup m →* Multiplicative (ℤ × ℤ) :=
    PresentedGroup.toGroup (f := genMap) hrel
  let toZ2 : Abelianization (CommBarrierGroup m) →* Multiplicative (ℤ × ℤ) :=
    Abelianization.lift toZ2G
  let x₀ : Abelianization (CommBarrierGroup m) :=
    Abelianization.of (PresentedGroup.of (rels := relSet (commBarrierRels m)) 0)
  let x₁ : Abelianization (CommBarrierGroup m) :=
    Abelianization.of (PresentedGroup.of (rels := relSet (commBarrierRels m)) 1)
  let fromZ2 : Multiplicative (ℤ × ℤ) →* Abelianization (CommBarrierGroup m) :=
    { toFun := fun z ↦ x₀ ^ (Multiplicative.toAdd z).1 * x₁ ^ (Multiplicative.toAdd z).2
      map_one' := by simp
      map_mul' := fun a b ↦ by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
        ac_rfl }
  have hto_x0 : toZ2 x₀ = Multiplicative.ofAdd (1, 0) := by
    simp [toZ2, x₀, toZ2G, genMap]
  have hto_x1 : toZ2 x₁ = Multiplicative.ofAdd (0, 1) := by
    simp [toZ2, x₁, toZ2G, genMap]
  have hright : Function.RightInverse fromZ2 toZ2 := by
    intro z
    rcases z with ⟨p, q⟩
    change toZ2 (x₀ ^ p * x₁ ^ q) = Multiplicative.ofAdd (p, q)
    rw [map_mul, map_zpow, map_zpow, hto_x0, hto_x1]
    change Multiplicative.ofAdd (p • ((1 : ℤ), (0 : ℤ)) + q • ((0 : ℤ), (1 : ℤ))) =
      Multiplicative.ofAdd (p, q)
    simp
  have hleft : Function.LeftInverse fromZ2 toZ2 := by
    have hcomp : fromZ2.comp toZ2 = MonoidHom.id _ := by
      apply Abelianization.hom_ext
      apply QuotientGroup.monoidHom_ext
      apply FreeGroup.ext_hom
      intro i
      fin_cases i
      · change fromZ2 (toZ2 x₀) = x₀
        rw [hto_x0]
        simp [fromZ2]
      · change fromZ2 (toZ2 x₁) = x₁
        rw [hto_x1]
        simp [fromZ2]
    intro x
    exact DFunLike.congr_fun hcomp x
  exact ⟨{
    toFun := toZ2
    invFun := fromZ2
    left_inv := hleft
    right_inv := hright
    map_mul' := map_mul toZ2
  }⟩

/-! ### Clause 3: Every contiguous `ε`-monotone subword has length at most `5` -/

private lemma not_signMonotone_of_pair {ε : Fin 2 → Bool} {l₁ l₂ : Fin 2 × Bool}
    (h1 : l₁.2 = ε l₁.1) (h2 : l₂.2 = ε l₂.1)
    (hg : l₁.1 = l₂.1) (hb : l₁.2 ≠ l₂.2) :
    False := by
  rw [h1, h2, hg] at hb
  exact hb rfl

private lemma commWord_six_window_not_signMonotone {v : Word 2}
    (hv : v = commU ∨ v = commUInv) {m : ℕ} (hm : 1 ≤ m) (ε : Fin 2 → Bool) (i : ℕ)
    (hW : 0 < (commWord v m).length)
    (hmono : ∀ d < 6, (cycAt (commWord v m) hW (i + d)).2 =
      ε (cycAt (commWord v m) hW (i + d)).1) :
    False := by
  have hv4 : v.length = 4 := by rcases hv with rfl | rfl <;> rfl
  have hlen : (commWord v m).length = blk m := commWord_length hv4 m
  have hpos_m : 10 ≤ blk m := blk_pos hm
  set idx := i % blk m
  have hidx_lt : idx < blk m := Nat.mod_lt i (by omega)
  obtain ⟨b, hb, hlo, hhi⟩ := exists_blk_of_lt hidx_lt
  have hshift : ∀ d : ℕ, cycAt (commWord v m) hW (i + d) =
      cycAt (commWord v m) hW (idx + d) := fun d ↦ by
    unfold cycAt; congr 1; rw [hlen]; simp [idx, Nat.add_mod]
  have hmon : ∀ d < 6, (cycAt (commWord v m) hW (idx + d)).2 =
      ε (cycAt (commWord v m) hW (idx + d)).1 := fun d hd ↦ by
    rw [← hshift d]; exact hmono d hd
  have hat_v : ∀ (off : ℕ), off < 4 * (b + 1) →
      cycAt (commWord v m) hW (blk b + off) =
        v[off % 4]'(by rw [hv4]; exact Nat.mod_lt _ (by decide)) := fun off hoff ↦ by
    have hlt : blk b + off < blk m := by
      have h1 := sPos_lt_blk_succ b
      have h2 : blk (b + 1) ≤ blk m := blk_strictMono.monotone (show b + 1 ≤ m by omega)
      unfold sPos at h1; omega
    unfold cycAt
    simp only [hlen, Nat.mod_eq_of_lt hlt]
    simpa using commWord_getElem_of_blk_v hv4 hb (idx := blk b + off) (by omega)
      (by unfold sPos; omega)
  have hat_s : ∀ (j : ℕ) (hj : j < 6),
      cycAt (commWord v m) hW (sPos b + j) = commS[j]'(by rw [commS_length]; exact hj) :=
    fun j hj ↦ by
    have hlt : sPos b + j < blk m := by
      have h1 := sPos_lt_blk_succ b
      have h2 : blk (b + 1) ≤ blk m := blk_strictMono.monotone (show b + 1 ≤ m by omega)
      omega
    unfold cycAt
    simp only [hlen, Nat.mod_eq_of_lt hlt]
    simpa using commWord_getElem_of_blk_s hv4 hb (idx := sPos b + j) (by omega)
      (by have := sPos_lt_blk_succ b; omega)
  have hat_next_v : ∀ (j : ℕ) (hj : j < 4),
      cycAt (commWord v m) hW (blk (b + 1) + j) = v[j]'(by rw [hv4]; exact hj) := fun j hj ↦ by
    by_cases hbm : b + 1 < m
    · have hlt : blk (b + 1) + j < blk m := by
        have h1 := sPos_lt_blk_succ (b + 1)
        have h2 : blk (b + 1 + 1) ≤ blk m :=
          blk_strictMono.monotone (show b + 1 + 1 ≤ m by omega)
        unfold sPos at h1; omega
      unfold cycAt
      simp only [hlen, Nat.mod_eq_of_lt hlt]
      have h := commWord_getElem_of_blk_v hv4 hbm (idx := blk (b + 1) + j) (by omega)
        (by unfold sPos; omega)
      simpa [Nat.mod_eq_of_lt hj] using h
    · have hbeq : b + 1 = m := by omega
      have hmod : (blk (b + 1) + j) % blk m = j := by
        rw [hbeq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      unfold cycAt
      simp only [hlen, hmod]
      have hs0 : sPos 0 = 4 := rfl
      have h := commWord_getElem_of_blk_v hv4 (show 0 < m by omega) (idx := j)
        (by rw [blk_zero]; omega) (by omega)
      simpa [blk_zero, Nat.mod_eq_of_lt hj] using h
  have hfour_v : ∀ (r : ℕ) (hr : r < 4),
      (v[r]'(by rw [hv4]; exact hr)).2 = ε (v[r]'(by rw [hv4]; exact hr)).1 →
      (v[(r + 1) % 4]'(by rw [hv4]; exact Nat.mod_lt _ (by decide))).2 =
        ε (v[(r + 1) % 4]'(by rw [hv4]; exact Nat.mod_lt _ (by decide))).1 →
      (v[(r + 2) % 4]'(by rw [hv4]; exact Nat.mod_lt _ (by decide))).2 =
        ε (v[(r + 2) % 4]'(by rw [hv4]; exact Nat.mod_lt _ (by decide))).1 →
      (v[(r + 3) % 4]'(by rw [hv4]; exact Nat.mod_lt _ (by decide))).2 =
        ε (v[(r + 3) % 4]'(by rw [hv4]; exact Nat.mod_lt _ (by decide))).1 → False := by
    intro r hr e0 e1 e2 e3
    rcases hv with rfl | rfl <;> interval_cases r
    · exact not_signMonotone_of_pair e0 e2 (by simp [commU, g0, G0]) (by simp [commU, g0, G0])
    · exact not_signMonotone_of_pair e1 e3 (by simp [commU, g0, G0]) (by simp [commU, g0, G0])
    · exact not_signMonotone_of_pair e0 e2 (by simp [commU, g0, G0]) (by simp [commU, g0, G0])
    · exact not_signMonotone_of_pair e1 e3 (by simp [commU, g0, G0]) (by simp [commU, g0, G0])
    · exact not_signMonotone_of_pair e0 e2
        (by simp [commUInv, commU, wordInv, g1, G1]) (by simp [commUInv, commU, wordInv, g1, G1])
    · exact not_signMonotone_of_pair e1 e3
        (by simp [commUInv, commU, wordInv, g1, G1]) (by simp [commUInv, commU, wordInv, g1, G1])
    · exact not_signMonotone_of_pair e0 e2
        (by simp [commUInv, commU, wordInv, g1, G1]) (by simp [commUInv, commU, wordInv, g1, G1])
    · exact not_signMonotone_of_pair e1 e3
        (by simp [commUInv, commU, wordInv, g1, G1]) (by simp [commUInv, commU, wordInv, g1, G1])
  have hs_end := sPos_lt_blk_succ b
  set off := idx - blk b
  have hidx_eq : idx = blk b + off := by omega
  by_cases h1 : idx + 3 < sPos b
  · -- idx..idx+3 all inside v^{b+1}
    have e0 := hmon 0 (by decide)
    have e1 := hmon 1 (by decide)
    have e2 := hmon 2 (by decide)
    have e3 := hmon 3 (by decide)
    have ho0 : off < 4 * (b + 1) := by unfold sPos at h1; omega
    have ho1 : off + 1 < 4 * (b + 1) := by unfold sPos at h1; omega
    have ho2 : off + 2 < 4 * (b + 1) := by unfold sPos at h1; omega
    have ho3 : off + 3 < 4 * (b + 1) := by unfold sPos at h1; omega
    rw [show idx + 0 = blk b + off by omega, hat_v off ho0] at e0
    rw [show idx + 1 = blk b + (off + 1) by omega, hat_v (off + 1) ho1] at e1
    rw [show idx + 2 = blk b + (off + 2) by omega, hat_v (off + 2) ho2] at e2
    rw [show idx + 3 = blk b + (off + 3) by omega, hat_v (off + 3) ho3] at e3
    have hm1 : (off + 1) % 4 = (off % 4 + 1) % 4 := by omega
    have hm2 : (off + 2) % 4 = (off % 4 + 2) % 4 := by omega
    have hm3 : (off + 3) % 4 = (off % 4 + 3) % 4 := by omega
    simp only [hm1, hm2, hm3] at e1 e2 e3
    exact hfour_v (off % 4) (Nat.mod_lt _ (by decide)) e0 e1 e2 e3
  · by_cases h2 : idx + 3 = sPos b
    · -- idx+0..idx+2 = v[1..3], idx+3..idx+5 = s[0..2] = G1, G0, G0
      have e0 := hmon 0 (by decide)
      have e1 := hmon 1 (by decide)
      have e2 := hmon 2 (by decide)
      have e3 := hmon 3 (by decide)
      have e4 := hmon 4 (by decide)
      have ho0 : off = 4 * (b + 1) - 3 := by unfold sPos at h2; omega
      rw [show idx + 0 = blk b + off by omega, hat_v off (by omega)] at e0
      rw [show idx + 1 = blk b + (off + 1) by omega, hat_v (off + 1) (by omega)] at e1
      rw [show idx + 2 = blk b + (off + 2) by omega, hat_v (off + 2) (by omega)] at e2
      rw [show idx + 3 = sPos b + 0 by omega, hat_s 0 (by decide)] at e3
      rw [show idx + 4 = sPos b + 1 by omega, hat_s 1 (by decide)] at e4
      have hm0 : off % 4 = 1 := by omega
      have hm1 : (off + 1) % 4 = 2 := by omega
      have hm2 : (off + 2) % 4 = 3 := by omega
      simp only [hm0, hm1, hm2] at e0 e1 e2
      rcases hv with rfl | rfl
      · exact not_signMonotone_of_pair e0 e3
          (by simp [commU, commS, g1, G1]) (by simp [commU, commS, g1, G1])
      · exact not_signMonotone_of_pair e0 e4
          (by simp [commUInv, commU, commS, wordInv, g0, G0])
          (by simp [commUInv, commU, commS, wordInv, g0, G0])
    · by_cases h3 : idx + 2 = sPos b
      · -- idx+0..idx+1 = v[2..3], idx+2..idx+5 = s[0..3] = G1, G0, G0, g1
        have e2 := hmon 2 (by decide)
        have e5 := hmon 5 (by decide)
        rw [show idx + 2 = sPos b + 0 by omega, hat_s 0 (by decide)] at e2
        rw [show idx + 5 = sPos b + 3 by omega, hat_s 3 (by decide)] at e5
        exact not_signMonotone_of_pair e2 e5 rfl (by decide)
      · by_cases h4 : idx + 1 = sPos b
        · -- idx+1 = s[0]=G1, idx+4 = s[3]=g1
          have e1 := hmon 1 (by decide)
          have e4 := hmon 4 (by decide)
          rw [show idx + 1 = sPos b + 0 by omega, hat_s 0 (by decide)] at e1
          rw [show idx + 4 = sPos b + 3 by omega, hat_s 3 (by decide)] at e4
          exact not_signMonotone_of_pair e1 e4 rfl (by decide)
        · by_cases h5 : idx = sPos b
          · -- idx+0 = s[0]=G1, idx+3 = s[3]=g1
            have e0 := hmon 0 (by decide)
            have e3 := hmon 3 (by decide)
            rw [show idx + 0 = sPos b + 0 by omega, hat_s 0 (by decide)] at e0
            rw [show idx + 3 = sPos b + 3 by omega, hat_s 3 (by decide)] at e3
            exact not_signMonotone_of_pair e0 e3 rfl (by decide)
          · by_cases h6 : idx = sPos b + 1
            · -- idx+0 = s[1]=G0, idx+3 = s[4]=g0
              have e0 := hmon 0 (by decide)
              have e3 := hmon 3 (by decide)
              rw [show idx + 0 = sPos b + 1 by omega, hat_s 1 (by decide)] at e0
              rw [show idx + 3 = sPos b + 4 by omega, hat_s 4 (by decide)] at e3
              exact not_signMonotone_of_pair e0 e3 rfl (by decide)
            · by_cases h7 : idx = sPos b + 2
              · -- idx+0 = s[2]=G0, idx+2 = s[4]=g0
                have e0 := hmon 0 (by decide)
                have e2 := hmon 2 (by decide)
                rw [show idx + 0 = sPos b + 2 by omega, hat_s 2 (by decide)] at e0
                rw [show idx + 2 = sPos b + 4 by omega, hat_s 4 (by decide)] at e2
                exact not_signMonotone_of_pair e0 e2 rfl (by decide)
              · by_cases h8 : idx = sPos b + 3
                · -- idx+0 = s[3]=g1, idx+1 = s[4]=g0, idx+5 = next v[2]
                  have e0 := hmon 0 (by decide)
                  have e1 := hmon 1 (by decide)
                  have e5 := hmon 5 (by decide)
                  rw [show idx + 0 = sPos b + 3 by omega, hat_s 3 (by decide)] at e0
                  rw [show idx + 1 = sPos b + 4 by omega, hat_s 4 (by decide)] at e1
                  rw [show idx + 5 = blk (b + 1) + 2 by omega, hat_next_v 2 (by decide)] at e5
                  rcases hv with rfl | rfl
                  · exact not_signMonotone_of_pair e1 e5
                      (by simp [commU, commS, g0, G0]) (by simp [commU, commS, g0, G0])
                  · exact not_signMonotone_of_pair e0 e5
                      (by simp [commUInv, commU, commS, wordInv, g1, G1])
                      (by simp [commUInv, commU, commS, wordInv, g1, G1])
                · by_cases h9 : idx = sPos b + 4
                  · -- idx+2..idx+5 are next v[0..3]
                    have e2 := hmon 2 (by decide)
                    have e3 := hmon 3 (by decide)
                    have e4 := hmon 4 (by decide)
                    have e5 := hmon 5 (by decide)
                    rw [show idx + 2 = blk (b + 1) + 0 by omega, hat_next_v 0 (by decide)] at e2
                    rw [show idx + 3 = blk (b + 1) + 1 by omega, hat_next_v 1 (by decide)] at e3
                    rw [show idx + 4 = blk (b + 1) + 2 by omega, hat_next_v 2 (by decide)] at e4
                    rw [show idx + 5 = blk (b + 1) + 3 by omega, hat_next_v 3 (by decide)] at e5
                    exact hfour_v 0 (by decide) e2 e3 e4 e5
                  · -- idx = sPos b + 5: idx+1..idx+4 are next v[0..3]
                    have hlast_s : idx = sPos b + 5 := by omega
                    have e1 := hmon 1 (by decide)
                    have e2 := hmon 2 (by decide)
                    have e3 := hmon 3 (by decide)
                    have e4 := hmon 4 (by decide)
                    rw [show idx + 1 = blk (b + 1) + 0 by omega, hat_next_v 0 (by decide)] at e1
                    rw [show idx + 2 = blk (b + 1) + 1 by omega, hat_next_v 1 (by decide)] at e2
                    rw [show idx + 3 = blk (b + 1) + 2 by omega, hat_next_v 2 (by decide)] at e3
                    rw [show idx + 4 = blk (b + 1) + 3 by omega, hat_next_v 3 (by decide)] at e4
                    exact hfour_v 0 (by decide) e1 e2 e3 e4

/-- Clause 3: every contiguous `ε`-monotone subword of every symmetrized relator of
`commBarrierRels m` (`m ≥ 1`) has length at most `5`. -/
theorem commBarrierRels_signMonotone_le_five (m : ℕ) (hm : 1 ≤ m) (ε : Fin 2 → Bool)
    (r : Word 2) (hr : r ∈ Symmetrized (commBarrierRels m)) (u : Word 2)
    (hsub : IsSubword u r) (hmono : IsSignMonotone ε u) :
    u.length ≤ 5 := by
  have hpos_case : ∀ {v : Word 2}, (v = commU ∨ v = commUInv) →
      ∀ (k : ℕ) (ε' : Fin 2 → Bool) (u' : Word 2),
        IsSubword u' (rotateWord (commWord v m) k) →
        IsSignMonotone ε' u' → u'.length ≤ 5 := by
    intro v hv k ε' u' ⟨p, q, hrot⟩ hm'
    have hv4 : v.length = 4 := by rcases hv with rfl | rfl <;> rfl
    have hW : 0 < (commWord v m).length := by
      rw [commWord_length hv4]; have := blk_pos hm; omega
    by_contra hgt
    push Not at hgt
    refine commWord_six_window_not_signMonotone hv hm ε' (k + p.length) hW fun d hd ↦ ?_
    have hlt_u : d < u'.length := by omega
    have hlt_rot : p.length + d < (rotateWord (commWord v m) k).length := by
      rw [hrot]; simp; omega
    have hget : cycAt (commWord v m) hW (k + p.length + d) = u'[d]'hlt_u := by
      rw [Nat.add_assoc, ← rotateWord_getElem (commWord v m) hW k (p.length + d) hlt_rot]
      have h1 : (p ++ u' ++ q)[p.length + d]'(by rwa [← hrot]) = u'[d]'hlt_u := by
        have hlt_pu : p.length + d < (p ++ u').length := by simp; omega
        have hstep1 : ((p ++ u') ++ q)[p.length + d]'(by rwa [← hrot]) =
            (p ++ u')[p.length + d]'hlt_pu := List.getElem_append_left hlt_pu
        have hstep2 : (p ++ u')[p.length + d]'hlt_pu = u'[d]'hlt_u := by
          rw [List.getElem_append_right (by omega : p.length ≤ p.length + d)]
          simp
        exact hstep1.trans hstep2
      simpa [hrot] using h1
    rw [hget]
    exact hm' _ (List.getElem_mem hlt_u)
  rw [commBarrierRels_eq] at hr
  rcases hr with ⟨w, hw, k, rfl | rfl⟩
  · have hv : ∃ v, (v = commU ∨ v = commUInv) ∧ w = commWord v m := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨commU, Or.inl rfl, rfl⟩
      · exact ⟨commUInv, Or.inr rfl, rfl⟩
    obtain ⟨v, hv, rfl⟩ := hv
    exact hpos_case hv k ε u hsub hmono
  · have hv : ∃ v, (v = commU ∨ v = commUInv) ∧ w = commWord v m := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨commU, Or.inl rfl, rfl⟩
      · exact ⟨commUInv, Or.inr rfl, rfl⟩
    obtain ⟨v, hv, rfl⟩ := hv
    rcases hsub with ⟨p, q, hrot⟩
    have hsub_inv : IsSubword (wordInv u)
        (rotateWord (commWord v m)
          ((wordInv (commWord v m)).length - k % (wordInv (commWord v m)).length)) := by
      refine ⟨wordInv q, wordInv p, ?_⟩
      have h1 := congrArg wordInv hrot
      rw [wordInv_rotateWord, wordInv_involutive] at h1
      simpa [wordInv_append, List.append_assoc] using h1
    have hmono_inv : IsSignMonotone (fun i ↦ !(ε i)) (wordInv u) := by
      intro l hl
      simp only [wordInv, List.mem_map, List.mem_reverse] at hl
      obtain ⟨x, hx, rfl⟩ := hl
      simp [hmono x hx]
    have hle := hpos_case hv _ (fun i ↦ !(ε i)) (wordInv u) hsub_inv hmono_inv
    rwa [wordInv_length] at hle

/-! ### Clauses 4–7: Free submonoids, non-UP via two-component lemma, torsion-free -/

private lemma ivanov_flatMap_no_pure_g1 {x : Fin 2 × Bool} (hx : x ≠ g1) (L : List ℕ)
    (hL : ∀ k ∈ L, 1 ≤ k) :
    let w := L.flatMap fun k ↦ repeatWord [x] k ++ [g1]
    (∀ l ∈ w, l = x ∨ l = g1) ∧
    (∀ (h : 0 < w.length), w[0]'h = x) ∧
    (∀ (i : ℕ) (hi : i + 1 < w.length), w[i + 1]'hi = g1 → w[i]'(by omega) = x) := by
  induction L with
  | nil =>
    refine ⟨by simp, fun h ↦ by simp at h, fun i hi ↦ by simp at hi⟩
  | cons k rest ih =>
    have hk1 : 1 ≤ k := hL k (List.mem_cons_self ..)
    have hrest : ∀ r ∈ rest, 1 ≤ r := fun r hr ↦ hL r (List.mem_cons_of_mem k hr)
    obtain ⟨hmem_r, h0_r, hadj_r⟩ := ih hrest
    dsimp only
    simp only [List.flatMap_cons]
    let blk₁ := repeatWord [x] k ++ [g1]
    let tail := rest.flatMap fun k ↦ repeatWord [x] k ++ [g1]
    have hrep_len : (repeatWord [x] k).length = k := by rw [repeatWord_length]; simp
    have hblk₁_len : blk₁.length = k + 1 := by simp [blk₁, hrep_len]
    have hrep_get : ∀ j (hj : j < (repeatWord [x] k).length), (repeatWord [x] k)[j]'hj = x := by
      intro j hj
      rw [repeatWord_getElem (by simp : 0 < ([x] : Word 2).length) k j hj]
      simp
    refine ⟨?_, ?_, ?_⟩
    · intro l hl
      rw [List.mem_append] at hl
      rcases hl with hl | hl
      · simp only [List.mem_append, List.mem_singleton] at hl
        rcases hl with hl | rfl
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
          exact Or.inl (hrep_get j hj)
        · exact Or.inr rfl
      · exact hmem_r l hl
    · intro h
      have hlt : 0 < blk₁.length := by omega
      rw [List.getElem_append_left hlt]
      have hlt_rep : 0 < (repeatWord [x] k).length := by omega
      rw [List.getElem_append_left hlt_rep]
      exact hrep_get 0 hlt_rep
    · intro i hi hnext
      have hi_sum : i + 1 < blk₁.length + tail.length := by
        rw [← List.length_append]; exact hi
      by_cases hlt : i + 1 < blk₁.length
      · rw [List.getElem_append_left hlt] at hnext
        rw [List.getElem_append_left (by omega : i < blk₁.length)]
        have hi_rep : i < (repeatWord [x] k).length := by omega
        rw [List.getElem_append_left hi_rep]
        exact hrep_get i hi_rep
      · by_cases heq : i + 1 = blk₁.length
        · exfalso
          rw [List.getElem_append_right (by omega : blk₁.length ≤ i + 1)] at hnext
          have h0 : i + 1 - blk₁.length = 0 := by omega
          have hpos_t : 0 < tail.length := by omega
          have := h0_r hpos_t
          simp only [h0] at hnext
          exact hx (this.symm.trans hnext)
        · have hge : blk₁.length ≤ i := by omega
          rw [List.getElem_append_right (by omega : blk₁.length ≤ i + 1)] at hnext
          rw [List.getElem_append_right hge]
          have hsub : i + 1 - blk₁.length = (i - blk₁.length) + 1 := by omega
          have hi' : (i - blk₁.length) + 1 < tail.length := by omega
          simp only [hsub] at hnext
          exact hadj_r (i - blk₁.length) hi' hnext

private lemma hasPureLink_g1_false {x : Fin 2 × Bool} (hx1 : x.1 ≠ 1) (L : List ℕ)
    (hL : ∀ k ∈ L, 1 ≤ k) :
    ¬ HasPureLink (L.flatMap fun k ↦ repeatWord [x] k ++ [g1]) 1 := by
  have hx : x ≠ g1 := fun h ↦ hx1 (by rw [h]; rfl)
  obtain ⟨hmem, h0, hadj⟩ := ivanov_flatMap_no_pure_g1 hx L hL
  let w := L.flatMap fun k ↦ repeatWord [x] k ++ [g1]
  rintro ⟨i, hi, hlink⟩
  have hiw : i < w.length := hi
  have hpos : 0 < w.length := Nat.zero_lt_of_lt hiw
  have hg1_mem : (1, true) ∈ cycleLinkAt w i hi := by rw [← hlink]; simp
  have hG1_mem : (1, false) ∈ cycleLinkAt w i hi := by rw [← hlink]; simp
  set p := (i + w.length - 1) % w.length
  have hp : p < w.length := Nat.mod_lt _ hpos
  simp only [cycleLinkAt, mem_insert, mem_singleton] at hg1_mem hG1_mem
  have hwi_g1 : w[i]'hiw = g1 ∧ w[p]'hp = g1 := by
    have h1 := hmem (w[i]'hiw) (List.getElem_mem hiw)
    rcases hg1_mem with hinv_p | hwi
    · rcases hG1_mem with hinv_p' | hwi'
      · have heq : ((1 : Fin 2), true) = (1, false) := hinv_p.trans hinv_p'.symm
        exact absurd heq (by decide)
      · rcases h1 with hx_eq | hg1
        · exact False.elim (hx1 (by rw [← hx_eq, ← hwi']))
        · have heq : ((1 : Fin 2), false) = g1 := hwi'.trans hg1
          exact absurd heq (by decide)
    · rcases hG1_mem with hinv_p' | hwi'
      · exact ⟨hwi.symm, invLetter_eq_iff.mp hinv_p'.symm⟩
      · have heq : ((1 : Fin 2), true) = (1, false) := hwi.trans hwi'.symm
        exact absurd heq (by decide)
  by_cases hi0 : i = 0
  · subst hi0
    exact hx ((h0 hpos).symm.trans hwi_g1.1)
  · have hp_eq : p = i - 1 := by
      dsimp [p]
      rw [show i + w.length - 1 = (i - 1) + w.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hhi_sub : i - 1 + 1 < w.length := by omega
    have hprev := hadj (i - 1) hhi_sub (by
      have h1 : i - 1 + 1 = i := by omega
      simpa [h1] using hwi_g1.1)
    have hwp : w[p]'hp = x := by simpa [hp_eq] using hprev
    exact hx (hwp.symm.trans hwi_g1.2)

/-- Non-UP, non-Diffuse, and non-LeftOrderable for `CommBarrierGroup m` (`m ≥ 1`) via
`bipartite_graph_not_uniqueProds` and `cycleLinks_pairwise_intersect_iff`, given `u, s ≠ 1`. -/
lemma commBarrierGroup_not_uniqueProds_of_ne_one {m : ℕ} (hm : 1 ≤ m)
    (hu : evalWord (commBarrierRels m) commU ≠ 1)
    (hs : evalWord (commBarrierRels m) commS ≠ 1) :
    ¬ UniqueProds (CommBarrierGroup m) ∧
    ¬ Collision.Diffuse (CommBarrierGroup m) ∧
    ¬ Collision.IsLeftOrderable (CommBarrierGroup m) := by
  let R := commBarrierRels m
  let u : CommBarrierGroup m := evalWord R commU
  let s : CommBarrierGroup m := evalWord R commS
  let φ : FreeGroup (Fin 2) →* CommBarrierGroup m :=
    FreeGroup.lift fun i ↦ if i = 0 then u else s
  have hφ_g0 : φ (FreeGroup.mk [g0]) = u := by
    have : FreeGroup.mk [g0] = FreeGroup.of (0 : Fin 2) := rfl
    rw [this]; simp [φ]
  have hφ_G0 : φ (FreeGroup.mk [G0]) = u⁻¹ := by
    have : FreeGroup.mk [G0] = (FreeGroup.of (0 : Fin 2))⁻¹ := rfl
    rw [this, map_inv]; simp [φ]
  have hφ_g1 : φ (FreeGroup.mk [g1]) = s := by
    have : FreeGroup.mk [g1] = FreeGroup.of (1 : Fin 2) := rfl
    rw [this]; simp [φ]
  have hφ_G1 : φ (FreeGroup.mk [G1]) = s⁻¹ := by
    have : FreeGroup.mk [G1] = (FreeGroup.of (1 : Fin 2))⁻¹ := rfl
    rw [this, map_inv]; simp [φ]
  have hφ_pos : φ (FreeGroup.mk (ivanovPosRel m)) = 1 := by
    have hcomm : ∀ k : ℕ,
        φ (FreeGroup.mk (ivanovPosRel k)) = evalWord R (commWord commU k) := by
      intro k
      induction k with
      | zero => simp [ivanovPosRel, commWord, freeGroup_mk_nil, evalWord_nil]
      | succ k ih =>
        have h1 : ivanovPosRel (k + 1) =
            ivanovPosRel k ++ (repeatWord [g0] (k + 1) ++ [g1]) := by
          simp [ivanovPosRel, List.range_succ]
        rw [h1, commWord_succ, freeGroup_mk_append, freeGroup_mk_append, map_mul, map_mul, ih,
          evalWord_append, evalWord_append, freeGroup_mk_repeatWord, map_pow, hφ_g0, hφ_g1]
        have heval_rep : evalWord R (repeatWord commU (k + 1)) = u ^ (k + 1) := by
          rw [evalWord, freeGroup_mk_repeatWord, map_pow]; rfl
        rw [heval_rep]
    rw [hcomm m]
    exact evalWord_rel_mem (by dsimp [R]; rw [commBarrierRels_eq]; simp)
  have hφ_neg : φ (FreeGroup.mk (ivanovNegRel m)) = 1 := by
    have hcomm : ∀ k : ℕ, φ (FreeGroup.mk (ivanovNegRel k)) =
        evalWord R (commWord commUInv k) := by
      intro k
      induction k with
      | zero => simp [ivanovNegRel, commWord, freeGroup_mk_nil, evalWord_nil]
      | succ k ih =>
        have h1 : ivanovNegRel (k + 1) = ivanovNegRel k ++ (repeatWord [G0] (k + 1) ++ [g1]) := by
          simp [ivanovNegRel, List.range_succ]
        rw [h1, commWord_succ, freeGroup_mk_append, freeGroup_mk_append, map_mul, map_mul, ih,
          evalWord_append, evalWord_append, freeGroup_mk_repeatWord, map_pow, hφ_G0, hφ_g1]
        have heval_rep : evalWord R (repeatWord commUInv (k + 1)) = u⁻¹ ^ (k + 1) := by
          rw [evalWord, freeGroup_mk_repeatWord, map_pow, commUInv, freeGroup_mk_wordInv, map_inv]
          rfl
        rw [heval_rep]
    rw [hcomm m]
    exact evalWord_rel_mem (by dsimp [R]; rw [commBarrierRels_eq]; simp)
  -- Express ivanovPosRel m and ivanovNegRel m in flatMap form to prove LinksPairwiseIntersect
  let L := (List.range m).map (· + 1)
  have hL : ∀ k ∈ L, 1 ≤ k := by
    intro k hk; simp only [L, List.mem_map, List.mem_range] at hk
    obtain ⟨i, -, rfl⟩ := hk; omega
  have hw₁_eq : ivanovPosRel m = L.flatMap fun k ↦ repeatWord [g0] k ++ [g1] := by
    simp [ivanovPosRel, L, List.flatMap_map]
  have hw₂_eq : ivanovNegRel m = L.flatMap fun k ↦ repeatWord [G0] k ++ [g1] := by
    simp [ivanovNegRel, L, List.flatMap_map]
  have hinter : LinksPairwiseIntersect (ivanovPosRel m) (ivanovNegRel m) := by
    apply linksPairwiseIntersect_of_pattern
    refine ⟨0, 1, true, true, by decide, ?_, ?_, ?_, ?_⟩
    · left; rw [hw₁_eq]; exact (ivanov_flatMap_no_pure_g1 (by decide) L hL).1
    · left; rw [hw₂_eq]; exact (ivanov_flatMap_no_pure_g1 (by decide) L hL).1
    · rintro ⟨-, h2⟩; rw [hw₂_eq] at h2; exact hasPureLink_g1_false (by decide) L hL h2
    · rintro ⟨h1, -⟩; rw [hw₁_eq] at h1; exact hasPureLink_g1_false (by decide) L hL h1
  -- Step function for any cycle word w with φ (FreeGroup.mk w) = 1
  have hstep_cycle : ∀ (w : Word 2), φ (FreeGroup.mk w) = 1 →
      ∀ (i : ℕ) (hi : i < w.length) (l : Fin 2 × Bool),
        l ∈ cycleLinkAt w i hi →
        ∃ (j : Fin w.length),
          (φ (FreeGroup.mk (w.take i)))⁻¹ * φ (FreeGroup.mk (w.take j.1)) =
            φ (FreeGroup.mk [l]) := by
    intro w hw i hi l hl
    have hpos : 0 < w.length := Nat.zero_lt_of_lt hi
    have hfwd : ∀ (k : ℕ) (hk : k < w.length),
        (φ (FreeGroup.mk (w.take k)))⁻¹ * φ (FreeGroup.mk (w.take ((k + 1) % w.length))) =
          φ (FreeGroup.mk [w[k]'hk]) := by
      intro k hk
      have htake : w.take (k + 1) = w.take k ++ [w[k]'hk] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
      by_cases hlt : k + 1 < w.length
      · rw [Nat.mod_eq_of_lt hlt, htake, freeGroup_mk_append, map_mul, inv_mul_cancel_left]
      · have heq : k + 1 = w.length := by omega
        rw [heq, Nat.mod_self, List.take_zero, freeGroup_mk_nil, map_one, mul_one]
        have hfull : w.take k ++ [w[k]'hk] = w := by rw [← htake, heq, List.take_length]
        have hmul : φ (FreeGroup.mk (w.take k)) * φ (FreeGroup.mk [w[k]'hk]) = 1 := by
          rw [← map_mul, ← freeGroup_mk_append, hfull, hw]
        exact (eq_inv_of_mul_eq_one_right hmul).symm
    simp only [cycleLinkAt, mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl
    · let p := (i + w.length - 1) % w.length
      have hp : p < w.length := Nat.mod_lt _ hpos
      refine ⟨⟨p, hp⟩, ?_⟩
      have hp1 : (p + 1) % w.length = i := by
        have h1 : (p + 1) % w.length = (i + w.length - 1 + 1) % w.length := by
          dsimp [p]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1, show i + w.length - 1 + 1 = i + w.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      have h1 := hfwd p hp
      rw [hp1] at h1
      rw [freeGroup_mk_invLetter, map_inv, ← h1, mul_inv_rev, inv_inv]
    · exact ⟨⟨(i + 1) % w.length, Nat.mod_lt _ hpos⟩, hfwd i hi⟩
  have hne₁ : 0 < (ivanovPosRel m).length := by
    have : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    obtain ⟨k, rfl⟩ := this
    simp [ivanovPosRel, List.range_succ]
  have hne₂ : 0 < (ivanovNegRel m).length := by
    have : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    obtain ⟨k, rfl⟩ := this
    simp [ivanovNegRel, List.range_succ]
  have : Nonempty (Fin (ivanovPosRel m).length) := ⟨⟨0, hne₁⟩⟩
  have : Nonempty (Fin (ivanovNegRel m).length) := ⟨⟨0, hne₂⟩⟩
  refine bipartite_graph_not_uniqueProds
    (fun i : Fin (ivanovPosRel m).length ↦ φ (FreeGroup.mk ((ivanovPosRel m).take i.1)))
    (fun j : Fin (ivanovNegRel m).length ↦ φ (FreeGroup.mk ((ivanovNegRel m).take j.1))) ?_
  intro i j
  obtain ⟨l, hl⟩ := hinter _ ⟨i.1, i.2, rfl⟩ _ ⟨j.1, j.2, rfl⟩
  rw [mem_inter] at hl
  obtain ⟨i', hi'⟩ := hstep_cycle (ivanovPosRel m) hφ_pos i.1 i.2 l hl.1
  obtain ⟨j', hj'⟩ := hstep_cycle (ivanovNegRel m) hφ_neg j.1 j.2 l hl.2
  refine ⟨i', j', by rw [hi', hj'], ?_⟩
  rw [hi']
  rcases l with ⟨g, b⟩
  fin_cases g <;> cases b
  · change φ (FreeGroup.mk [G0]) ≠ 1; rw [hφ_G0]; exact inv_ne_one.mpr hu
  · change φ (FreeGroup.mk [g0]) ≠ 1; rw [hφ_g0]; exact hu
  · change φ (FreeGroup.mk [G1]) ≠ 1; rw [hφ_G1]; exact inv_ne_one.mpr hs
  · change φ (FreeGroup.mk [g1]) ≠ 1; rw [hφ_g1]; exact hs

/-! ### Unconditional Heisenberg quotient for `u ≠ 1`, `s ≠ 1`, and Clause 5 (`m ≥ 6`) -/

/-- Discrete Heisenberg group modulo `N`. -/
@[ext]
private structure Heis (N : ℕ) where
  x : ZMod N
  y : ZMod N
  z : ZMod N

private instance (N : ℕ) : Group (Heis N) where
  mul a b := ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩
  one := ⟨0, 0, 0⟩
  inv a := ⟨-a.x, -a.y, -a.z + a.x * a.y⟩
  mul_assoc a b c := by
    apply Heis.ext
    · exact add_assoc a.x b.x c.x
    · exact add_assoc a.y b.y c.y
    · change a.z + b.z + a.x * b.y + c.z + (a.x + b.x) * c.y =
        a.z + (b.z + c.z + b.x * c.y) + a.x * (b.y + c.y)
      ring
  one_mul a := by
    apply Heis.ext
    · exact zero_add a.x
    · exact zero_add a.y
    · change 0 + a.z + 0 * a.y = a.z; ring
  mul_one a := by
    apply Heis.ext
    · exact add_zero a.x
    · exact add_zero a.y
    · change a.z + 0 + a.x * 0 = a.z; ring
  inv_mul_cancel a := by
    apply Heis.ext
    · exact neg_add_cancel a.x
    · exact neg_add_cancel a.y
    · change -a.z + a.x * a.y + a.z + -a.x * a.y = 0; ring

private lemma heis_one (N : ℕ) : (1 : Heis N) = ⟨0, 0, 0⟩ := rfl
private lemma heis_mul {N : ℕ} (a b : Heis N) :
    a * b = ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩ := rfl
private lemma heis_inv {N : ℕ} (a : Heis N) :
    a⁻¹ = ⟨-a.x, -a.y, -a.z + a.x * a.y⟩ := rfl

private def heisLift (N : ℕ) : FreeGroup (Fin 2) →* Heis N :=
  FreeGroup.lift fun i ↦ if i = 0 then ⟨1, 0, 0⟩ else ⟨0, 1, 0⟩

private lemma heisLift_commU (N : ℕ) :
    heisLift N (FreeGroup.mk commU) = ⟨0, 0, 1⟩ := by
  have h : FreeGroup.mk commU =
      FreeGroup.of 0 * (FreeGroup.of 1 * ((FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹)) := by
    change FreeGroup.mk [g0, g1, G0, G1] = _
    rw [freeGroup_mk_cons, freeGroup_mk_cons, freeGroup_mk_cons, freeGroup_mk_cons,
      freeGroup_mk_nil, mul_one]; rfl
  rw [h, map_mul, map_mul, map_mul, map_inv, map_inv]
  have h0 : heisLift N (FreeGroup.of 0) = ⟨1, 0, 0⟩ := by simp [heisLift]
  have h1 : heisLift N (FreeGroup.of 1) = ⟨0, 1, 0⟩ := by simp [heisLift]
  rw [h0, h1, heis_inv, heis_inv, heis_mul, heis_mul, heis_mul]
  ext <;> dsimp only <;> ring

private lemma heisLift_commUInv (N : ℕ) :
    heisLift N (FreeGroup.mk commUInv) = ⟨0, 0, -1⟩ := by
  rw [commUInv, freeGroup_mk_wordInv, map_inv, heisLift_commU, heis_inv]
  ext <;> dsimp only <;> ring

private lemma heisLift_commS (N : ℕ) :
    heisLift N (FreeGroup.mk commS) = ⟨0, 0, -2⟩ := by
  have h : FreeGroup.mk commS =
      (FreeGroup.of 1)⁻¹ * ((FreeGroup.of 0)⁻¹ * ((FreeGroup.of 0)⁻¹ *
        (FreeGroup.of 1 * (FreeGroup.of 0 * FreeGroup.of 0)))) := by
    change FreeGroup.mk [G1, G0, G0, g1, g0, g0] = _
    rw [freeGroup_mk_cons, freeGroup_mk_cons, freeGroup_mk_cons, freeGroup_mk_cons,
      freeGroup_mk_cons, freeGroup_mk_cons, freeGroup_mk_nil, mul_one]; rfl
  rw [h, map_mul, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv]
  have h0 : heisLift N (FreeGroup.of 0) = ⟨1, 0, 0⟩ := by simp [heisLift]
  have h1 : heisLift N (FreeGroup.of 1) = ⟨0, 1, 0⟩ := by simp [heisLift]
  rw [h0, h1, heis_inv, heis_inv, heis_mul, heis_mul, heis_mul, heis_mul, heis_mul]
  ext <;> dsimp only <;> ring

private lemma heis_central_pow (N : ℕ) (c : ZMod N) (k : ℕ) :
    (⟨0, 0, c⟩ : Heis N) ^ k = ⟨0, 0, (k : ZMod N) * c⟩ := by
  induction k with
  | zero => rw [pow_zero, heis_one]; ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih, heis_mul]
    ext <;> push_cast <;> ring

private lemma heisLift_commWord_pos (N k : ℕ) :
    heisLift N (FreeGroup.mk (commWord commU k)) =
      ⟨0, 0, ((k * (k + 1) / 2 : ℕ) : ZMod N) - 2 * (k : ZMod N)⟩ := by
  induction k with
  | zero =>
    rw [show commWord commU 0 = [] from rfl, freeGroup_mk_nil, map_one, heis_one]
    ext <;> simp
  | succ k ih =>
    rw [commWord_succ, freeGroup_mk_append, freeGroup_mk_append, freeGroup_mk_repeatWord,
      map_mul, map_mul, map_pow, ih, heisLift_commU, heis_central_pow, heisLift_commS,
      heis_mul, heis_mul]
    have htri : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
      have h1 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
      rw [h1, Nat.add_mul_div_left _ _ (by decide)]
    rw [htri]
    ext <;> push_cast <;> ring

private lemma heisLift_commWord_neg (N k : ℕ) :
    heisLift N (FreeGroup.mk (commWord commUInv k)) =
      ⟨0, 0, -((k * (k + 1) / 2 : ℕ) : ZMod N) - 2 * (k : ZMod N)⟩ := by
  induction k with
  | zero =>
    rw [show commWord commUInv 0 = [] from rfl, freeGroup_mk_nil, map_one, heis_one]
    ext <;> simp
  | succ k ih =>
    rw [commWord_succ, freeGroup_mk_append, freeGroup_mk_append, freeGroup_mk_repeatWord,
      map_mul, map_mul, map_pow, ih, heisLift_commUInv, heis_central_pow, heisLift_commS,
      heis_mul, heis_mul]
    have htri : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
      have h1 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
      rw [h1, Nat.add_mul_div_left _ _ (by decide)]
    rw [htri]
    ext <;> push_cast <;> ring

/-- Unconditional nontriviality of `commU` and `commS` in `CommBarrierGroup m` for all `m ≥ 6`
via the Heisenberg quotient `Heis (if m % 2 = 0 then m / 2 else m)`. -/
theorem commBarrierGroup_commU_commS_ne_one {m : ℕ} (hm : 6 ≤ m) :
    evalWord (commBarrierRels m) commU ≠ 1 ∧ evalWord (commBarrierRels m) commS ≠ 1 := by
  let N : ℕ := if m % 2 = 0 then m / 2 else m
  have hN3 : 3 ≤ N := by dsimp [N]; split_ifs <;> omega
  have hN_dvd_m : N ∣ m := by
    dsimp [N]; split_ifs with h
    · exact ⟨2, by omega⟩
    · exact dvd_refl m
  have hN_dvd_tri : N ∣ m * (m + 1) / 2 := by
    dsimp [N]; split_ifs with h
    · refine ⟨m + 1, ?_⟩
      have hm_eq : m = 2 * (m / 2) := by omega
      conv_lhs => rw [hm_eq, show 2 * (m / 2) * (2 * (m / 2) + 1) =
        2 * (m / 2 * (2 * (m / 2) + 1)) by ring]
      rw [Nat.mul_div_right _ (by decide), ← hm_eq]
    · refine ⟨(m + 1) / 2, ?_⟩
      have h1 : m + 1 = 2 * ((m + 1) / 2) := by omega
      conv_lhs => rw [h1, show m * (2 * ((m + 1) / 2)) = 2 * (m * ((m + 1) / 2)) by ring]
      rw [Nat.mul_div_right _ (by decide)]
  have hm_zero : (m : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff m N).mpr hN_dvd_m
  have htri_zero : ((m * (m + 1) / 2 : ℕ) : ZMod N) = 0 :=
    (ZMod.natCast_eq_zero_iff _ N).mpr hN_dvd_tri
  have hrel : ∀ r ∈ relSet (commBarrierRels m), heisLift N r = 1 := by
    rintro r ⟨w, hw, rfl⟩
    rw [commBarrierRels_eq] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · rw [heisLift_commWord_pos, htri_zero, hm_zero, heis_one]; ext <;> ring
    · rw [heisLift_commWord_neg, htri_zero, hm_zero, heis_one]; ext <;> ring
  let ψ : CommBarrierGroup m →* Heis N := PresentedGroup.toGroup hrel
  have hψ_eval : ∀ w : Word 2,
      ψ (evalWord (commBarrierRels m) w) = heisLift N (FreeGroup.mk w) :=
    fun _ ↦ rfl
  have h1_ne : (1 : ZMod N) ≠ 0 := by
    intro h
    have hdvd : N ∣ 1 := (ZMod.natCast_eq_zero_iff 1 N).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  have h2_ne : (-2 : ZMod N) ≠ 0 := by
    intro h
    have h2 : (2 : ZMod N) = 0 := by linear_combination -h
    have hdvd : N ∣ 2 := (ZMod.natCast_eq_zero_iff 2 N).mp (by simpa using h2)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  constructor
  · intro hu1
    have h := congrArg ψ hu1
    rw [hψ_eval, heisLift_commU, map_one] at h
    exact h1_ne (congrArg Heis.z h)
  · intro hs1
    have h := congrArg ψ hs1
    rw [hψ_eval, heisLift_commS, map_one] at h
    exact h2_ne (congrArg Heis.z h)

/-- Unconditional Clause 5: for all `m ≥ 6` (in particular `m ≥ 20`), `CommBarrierGroup m` fails
`UniqueProds`, `Collision.Diffuse`, and `Collision.IsLeftOrderable`. -/
theorem commBarrierGroup_clause5 {m : ℕ} (hm : 6 ≤ m) :
    ¬ UniqueProds (CommBarrierGroup m) ∧
    ¬ Collision.Diffuse (CommBarrierGroup m) ∧
    ¬ Collision.IsLeftOrderable (CommBarrierGroup m) :=
  commBarrierGroup_not_uniqueProds_of_ne_one (by omega)
    (commBarrierGroup_commU_commS_ne_one hm).1
    (commBarrierGroup_commU_commS_ne_one hm).2

/-- Full theorem `commutatorBarrier_cPrime_freeMonoids_h1Z2_not_uniqueProds`, parameterized by
Greendlinger's lemma and the `C'(1/8)` torsion theorem. -/
theorem commutatorBarrier_of_greendlinger_and_torsion
    (hgreen : GreendlingerProp)
    (htors : ∀ {n : ℕ} (R : List (Word n)) (lam : ℚ),
      lam ≤ 1 / 8 → SatisfiesCPrime R lam → NoProperPower R →
      IsMulTorsionFree (PresGroup R)) :
    (∀ m : ℕ, 3 ≤ m →
      (∀ r ∈ commBarrierRels m, r.length = 2 * m * (m + 4)) ∧
      NoProperPower (commBarrierRels m) ∧
      (∀ p : Word 2, IsPiece (commBarrierRels m) p → p.length ≤ 8 * m - 6) ∧
      (∀ lam : ℚ, ((8 * m - 6 : ℕ) : ℚ) < lam * ((2 * m * (m + 4) : ℕ) : ℚ) →
        SatisfiesCPrime (commBarrierRels m) lam) ∧
      (20 ≤ m → SatisfiesCPrime (commBarrierRels m) (1 / 6)) ∧
      (28 ≤ m → SatisfiesCPrime (commBarrierRels m) (1 / 8))) ∧
    (∀ m : ℕ, 1 ≤ m →
      Nonempty (Abelianization (CommBarrierGroup m) ≃* Multiplicative (ℤ × ℤ))) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ (ε : Fin 2 → Bool),
      ∀ r ∈ Symmetrized (commBarrierRels m), ∀ u : Word 2,
        IsSubword u r → IsSignMonotone ε u → u.length ≤ 5) ∧
    (∀ m : ℕ, 20 ≤ m → ∀ (ε : Fin 2 → Bool),
      ∀ w₁ w₂ : Word 2, IsSignMonotone ε w₁ → IsSignMonotone ε w₂ →
        evalWord (commBarrierRels m) w₁ = evalWord (commBarrierRels m) w₂ → w₁ = w₂) ∧
    (∀ m : ℕ, 20 ≤ m →
      ¬ UniqueProds (CommBarrierGroup m) ∧
      ¬ Collision.Diffuse (CommBarrierGroup m) ∧
      ¬ Collision.IsLeftOrderable (CommBarrierGroup m)) ∧
    (∀ m : ℕ, 28 ≤ m →
      IsMulTorsionFree (CommBarrierGroup m) ∧
      (∀ (Z : Type) (α : Type) [LinearOrder α]
          (P : CubeUP.OrderedPairing (CommBarrierGroup m) Z α),
        ¬ CubeUP.IsCombPeakFree P) ∧
      (∀ (V : Type) (Γ : SimpleGraph V) (f : CommBarrierGroup m →* CubeUP.RAAG Γ),
        ¬ Function.Injective f)) ∧
    (∀ lam : ℚ, 0 < lam →
      ∃ m : ℕ, 28 ≤ m ∧ SatisfiesCPrime (commBarrierRels m) lam ∧
        NoProperPower (commBarrierRels m) ∧ IsMulTorsionFree (CommBarrierGroup m) ∧
        ¬ UniqueProds (CommBarrierGroup m)) := by
  have hcl4 : ∀ m : ℕ, 20 ≤ m → ∀ (ε : Fin 2 → Bool),
      ∀ w₁ w₂ : Word 2, IsSignMonotone ε w₁ → IsSignMonotone ε w₂ →
        evalWord (commBarrierRels m) w₁ = evalWord (commBarrierRels m) w₂ → w₁ = w₂ := by
    intro m hm ε w₁ w₂ h₁ h₂ heq
    have hc1 := commBarrierRels_clause1 m (by omega)
    refine cPrime_evalWord_injective_on_signMonotone_of_greendlinger hgreen
      (commBarrierRels m) (1 / 6) ε 5 le_rfl (hc1.2.2.2.2.1 hm) ?_ ?_ w₁ w₂ h₁ h₂ heq
    · intro r hr u hsub hm_or
      rcases hm_or with hm' | hm'
      · exact commBarrierRels_signMonotone_le_five m (by omega) ε r hr u hsub hm'
      · exact commBarrierRels_signMonotone_le_five m (by omega) _ r hr u hsub hm'
    · intro r hr
      rw [hc1.1 r hr]
      have hnat : 30 ≤ 2 * m * (m + 4) := by nlinarith
      have hq : (30 : ℚ) ≤ ((2 * m * (m + 4) : ℕ) : ℚ) := by exact_mod_cast hnat
      linarith
  have hcl5 : ∀ m : ℕ, 20 ≤ m →
      ¬ UniqueProds (CommBarrierGroup m) ∧
      ¬ Collision.Diffuse (CommBarrierGroup m) ∧
      ¬ Collision.IsLeftOrderable (CommBarrierGroup m) :=
    fun m hm ↦ commBarrierGroup_clause5 (by omega)
  have hcl6 : ∀ m : ℕ, 28 ≤ m →
      IsMulTorsionFree (CommBarrierGroup m) ∧
      (∀ (Z : Type) (α : Type) [LinearOrder α]
          (P : CubeUP.OrderedPairing (CommBarrierGroup m) Z α),
        ¬ CubeUP.IsCombPeakFree P) ∧
      (∀ (V : Type) (Γ : SimpleGraph V) (f : CommBarrierGroup m →* CubeUP.RAAG Γ),
        ¬ Function.Injective f) := by
    intro m hm
    have hc1 := commBarrierRels_clause1 m (by omega)
    have hc5 := hcl5 m (by omega)
    refine ⟨htors (commBarrierRels m) (1 / 8) le_rfl (hc1.2.2.2.2.2 hm) hc1.2.1, ?_, ?_⟩
    · intro Z α _ P hPF
      exact hc5.1 (CubeUP.PeakGame.uniqueProds_of_isCombPeakFree P hPF).1
    · intro V Γ f hf
      have hLO := CubeUP.RAAG.raag_isLeftOrderable Γ
      exact hc5.2.2 (Collision.IsLeftOrderable.of_injective f hf hLO)
  refine ⟨commBarrierRels_clause1, fun m _ ↦ commBarrierGroup_abelianization m,
    commBarrierRels_signMonotone_le_five, hcl4, hcl5, hcl6, ?_⟩
  intro lam hlam
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / lam)
  let m : ℕ := max 28 N
  have hm28 : 28 ≤ m := le_max_left 28 N
  have hmN : (N : ℚ) ≤ (m : ℚ) := by exact_mod_cast le_max_right 28 N
  have h4lt : 4 < lam * (m : ℚ) := by
    have h1 : 4 / lam < (m : ℚ) := lt_of_lt_of_le hN hmN
    have h2 : 4 < (m : ℚ) * lam := (div_lt_iff₀ hlam).mp h1
    linarith
  have hc1 := commBarrierRels_clause1 m (by omega)
  have hlt_q : ((8 * m - 6 : ℕ) : ℚ) < lam * ((2 * m * (m + 4) : ℕ) : ℚ) := by
    have hm_pos : (28 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm28
    have hsub : ((8 * m - 6 : ℕ) : ℚ) ≤ (8 * (m : ℚ) : ℚ) := by
      have : 8 * m - 6 ≤ 8 * m := Nat.sub_le _ _
      exact_mod_cast this
    have hprod : ((2 * m * (m + 4) : ℕ) : ℚ) =
        2 * (m : ℚ) * ((m : ℚ) + 4) := by push_cast; ring
    rw [hprod]
    nlinarith
  exact ⟨m, hm28, hc1.2.2.2.1 lam hlt_q, hc1.2.1, (hcl6 m hm28).1, (hcl5 m (by omega)).1⟩

end SignLaw.Proof
end
