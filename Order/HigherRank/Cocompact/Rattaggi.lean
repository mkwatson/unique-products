module

public import Order.HigherRank.Cocompact.Statement
public import Order.HigherRank.Cocompact.KleinCycle
public import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Rattaggi's simple `2`-dimensional `CAT(0)` lattice `Σ₀`

Proves the two theorems about Rattaggi's group `Σ₀`:
* `rattaggiSigma0_exists_ravel_13`
* `rattaggiSigma0_not_diffuse`

by constructing:
1. The `24`-square bijection `sw : VLet → HLet → HLet × VLet` (where `HLet = Fin 6 × Bool` and
   `VLet = Fin 4 × Bool`) and the normal-form rewriting lemma verifying the four Klein-bottle
   cycle relations in `RattaggiSigma` for
   `(x₀, x₁, x₂, x₃) = (a₁a₂⁻¹, b₄b₁⁻¹b₃b₄⁻¹, a₃⁻¹a₅, b₄b₃⁻¹b₂b₄⁻¹)` with exponents `(2, 1, 2, 1)`.
2. The faithful permutation action `rattaggiAct : RattaggiSigma →* Equiv.Perm (F₆ × F₄)` on the
   vertices of the product of trees `T₁₂ × T₈`, certifying `x₀⁴ ≠ 1`, `x₁² ≠ 1`, `x₂⁴ ≠ 1`, and
   `x₃² ≠ 1` in `RattaggiSigma0`.
-/

@[expose] public section

namespace Collision.Cocompact.Proof

open Finset

/-! ### Signed horizontal/vertical alphabets and the 24-square bijection -/

private abbrev HLet := Fin 6 × Bool
private abbrev VLet := Fin 4 × Bool

private def invH (h : HLet) : HLet := (h.1, !h.2)
private def invV (v : VLet) : VLet := (v.1, !v.2)

private lemma invH_invH (h : HLet) : invH (invH h) = h := by
  rcases h with ⟨i, b⟩; cases b <;> rfl

private lemma invV_invV (v : VLet) : invV (invV v) = v := by
  rcases v with ⟨i, b⟩; cases b <;> rfl

/-- The `24` defining squares `(h₁, v₁, h₂, v₂)` of `RattaggiSigma`, with horizontal indices in
`Fin 6` (`0..5`) and vertical indices in `Fin 4` (`0..3`, shifted by `+6` in `Fin 10`). -/
private def rSquares : List (HLet × VLet × HLet × VLet) :=
  [ ((0, true), (0, true), (1, false), (1, false)),
    ((0, true), (1, true), (0, false), (0, false)),
    ((0, true), (2, true), (1, false), (2, false)),
    ((0, true), (2, false), (1, false), (1, true)),
    ((0, true), (0, false), (1, false), (2, true)),
    ((1, true), (1, true), (1, false), (0, false)),
    ((2, true), (0, true), (3, false), (1, false)),
    ((2, true), (1, true), (2, false), (0, false)),
    ((2, true), (2, true), (3, false), (2, false)),
    ((2, true), (2, false), (3, false), (1, true)),
    ((2, true), (0, false), (3, false), (2, true)),
    ((3, true), (1, true), (3, false), (0, false)),
    ((0, true), (3, true), (2, true), (3, true)),
    ((0, true), (3, false), (1, true), (3, false)),
    ((1, true), (3, true), (4, true), (3, true)),
    ((2, true), (3, false), (3, false), (3, false)),
    ((3, true), (3, false), (4, true), (3, false)),
    ((4, true), (0, true), (5, false), (1, true)),
    ((4, true), (1, true), (5, false), (1, false)),
    ((4, true), (2, true), (4, false), (2, false)),
    ((4, true), (1, false), (5, false), (0, false)),
    ((4, true), (0, false), (5, false), (0, true)),
    ((5, true), (2, true), (5, false), (3, false)),
    ((5, true), (3, true), (5, false), (2, true)) ]

/-- The `96` directed swap entries `((v, h), (h', v'))` induced by the `24` squares
(`v * h = h' * v'`). -/
private def swTable : List ((VLet × HLet) × (HLet × VLet)) :=
  rSquares.flatMap fun (h1, v1, h2, v2) =>
    [ ((v1, h2), (invH h1, invV v2)),
      ((v2, h1), (invH h2, invV v1)),
      ((invV v2, invH h2), (h1, v1)),
      ((invV v1, invH h1), (h2, v2)) ]

/-- The `24`-square swap bijection `sw : VLet → HLet → HLet × VLet`. -/
private def sw (v : VLet) (h : HLet) : HLet × VLet :=
  match swTable.find? (fun p => p.1 == (v, h)) with
  | some p => p.2
  | none => ((0, true), (0, true))

private lemma sw_cancel_H : ∀ (v : VLet) (h : HLet),
    sw (sw v h).2 (invH h) = (invH (sw v h).1, v) := by
  decide

private lemma sw_cancel_V : ∀ (v : VLet) (h : HLet),
    sw (invV v) (sw v h).1 = (h, invV (sw v h).2) := by
  decide

private lemma sw_mem_swTable : ∀ (v : VLet) (h : HLet), ((v, h), sw v h) ∈ swTable := by
  decide

private lemma sw_of_square : ∀ sq ∈ rSquares,
    sw sq.2.1 sq.2.2.1 = (invH sq.1, invV sq.2.2.2) := by
  decide

/-! ### Evaluating letters and verifying the swap law in `RattaggiSigma` -/

private def hToFin10 (i : Fin 6) : Fin 10 := ⟨i.val, by omega⟩
private def vToFin10 (i : Fin 4) : Fin 10 := ⟨i.val + 6, by omega⟩

private def hGen (h : HLet) : RattaggiSigma :=
  PresentedGroup.mk rattaggiRelators (rattaggiSGen (hToFin10 h.1) h.2)

private def vGen (v : VLet) : RattaggiSigma :=
  PresentedGroup.mk rattaggiRelators (rattaggiSGen (vToFin10 v.1) v.2)

private lemma hGen_invH (h : HLet) : hGen (invH h) = (hGen h)⁻¹ := by
  rcases h with ⟨i, b⟩
  cases b <;> simp [hGen, invH, rattaggiSGen]

private lemma vGen_invV (v : VLet) : vGen (invV v) = (vGen v)⁻¹ := by
  rcases v with ⟨i, b⟩
  cases b <;> simp [vGen, invV, rattaggiSGen]

private lemma square_rel_eq_one {sq : HLet × VLet × HLet × VLet} (hsq : sq ∈ rSquares) :
    hGen sq.1 * vGen sq.2.1 * hGen sq.2.2.1 * vGen sq.2.2.2 = 1 := by
  have hmem : rattaggiSqRel (hToFin10 sq.1.1, sq.1.2) (vToFin10 sq.2.1.1, sq.2.1.2)
      (hToFin10 sq.2.2.1.1, sq.2.2.1.2) (vToFin10 sq.2.2.2.1, sq.2.2.2.2) ∈ rattaggiRelators := by
    simp only [rSquares, List.mem_cons, List.not_mem_nil, or_false] at hsq
    rcases hsq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [rattaggiRelators, hToFin10, vToFin10]
  have hmk : PresentedGroup.mk rattaggiRelators
      (rattaggiSqRel (hToFin10 sq.1.1, sq.1.2) (vToFin10 sq.2.1.1, sq.2.1.2)
        (hToFin10 sq.2.2.1.1, sq.2.2.1.2) (vToFin10 sq.2.2.2.1, sq.2.2.2.2)) =
      (1 : RattaggiSigma) :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hmem)
  simpa [hGen, vGen, rattaggiSqRel, map_mul] using hmk

private lemma swTable_spec {p : (VLet × HLet) × (HLet × VLet)} (hp : p ∈ swTable) :
    vGen p.1.1 * hGen p.1.2 = hGen p.2.1 * vGen p.2.2 := by
  simp only [swTable, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
  obtain ⟨⟨h1, v1, h2, v2⟩, hsq, hor⟩ := hp
  have hrel : hGen h1 * vGen v1 * hGen h2 * vGen v2 = 1 := square_rel_eq_one hsq
  rcases hor with rfl | rfl | rfl | rfl
  · rw [hGen_invH, vGen_invV]
    apply mul_left_cancel (a := hGen h1)
    apply mul_right_cancel (b := vGen v2)
    simpa [mul_assoc] using hrel
  · rw [hGen_invH, vGen_invV]
    have hrot : vGen v2 * hGen h1 * vGen v1 * hGen h2 = 1 := by
      apply mul_left_cancel (a := hGen h1 * vGen v1 * hGen h2)
      calc hGen h1 * vGen v1 * hGen h2 * (vGen v2 * hGen h1 * vGen v1 * hGen h2)
          = (hGen h1 * vGen v1 * hGen h2 * vGen v2) * (hGen h1 * vGen v1 * hGen h2) := by
            simp only [mul_assoc]
        _ = hGen h1 * vGen v1 * hGen h2 * 1 := by rw [hrel, one_mul, mul_one]
    apply mul_left_cancel (a := hGen h2)
    apply mul_right_cancel (b := vGen v1)
    have hrot2 : hGen h2 * vGen v2 * hGen h1 * vGen v1 = 1 := by
      apply mul_left_cancel (a := vGen v2 * hGen h1 * vGen v1)
      calc vGen v2 * hGen h1 * vGen v1 * (hGen h2 * vGen v2 * hGen h1 * vGen v1)
          = (vGen v2 * hGen h1 * vGen v1 * hGen h2) * (vGen v2 * hGen h1 * vGen v1) := by
            simp only [mul_assoc]
        _ = vGen v2 * hGen h1 * vGen v1 * 1 := by rw [hrot, one_mul, mul_one]
    simpa [mul_assoc] using hrot2
  · rw [vGen_invV, hGen_invH]
    apply mul_right_cancel (b := hGen h2 * vGen v2)
    calc (vGen v2)⁻¹ * (hGen h2)⁻¹ * (hGen h2 * vGen v2) = 1 := by simp [mul_assoc]
      _ = hGen h1 * vGen v1 * (hGen h2 * vGen v2) := by simpa [mul_assoc] using hrel.symm
  · rw [vGen_invV, hGen_invH]
    apply mul_left_cancel (a := hGen h1 * vGen v1)
    calc hGen h1 * vGen v1 * ((vGen v1)⁻¹ * (hGen h1)⁻¹) = 1 := by simp [mul_assoc]
      _ = hGen h1 * vGen v1 * (hGen h2 * vGen v2) := by simpa [mul_assoc] using hrel.symm

private lemma sw_spec (v : VLet) (h : HLet) :
    vGen v * hGen h = hGen (sw v h).1 * vGen (sw v h).2 :=
  swTable_spec (sw_mem_swTable v h)

/-! ### Normal-form rewriting in `RattaggiSigma` -/

private def evalH : List HLet → RattaggiSigma
  | [] => 1
  | h :: hs => hGen h * evalH hs

private def evalV : List VLet → RattaggiSigma
  | [] => 1
  | v :: vs => vGen v * evalV vs

private def consRedH (h : HLet) : List HLet → List HLet
  | [] => [h]
  | h' :: hs => if h' == invH h then hs else h :: h' :: hs

private def consRedV (v : VLet) : List VLet → List VLet
  | [] => [v]
  | v' :: vs => if v' == invV v then vs else v :: v' :: vs

private lemma evalH_consRedH (h : HLet) (hs : List HLet) :
    evalH (consRedH h hs) = hGen h * evalH hs := by
  cases hs with
  | nil => simp [consRedH, evalH]
  | cons h' hs =>
    simp only [consRedH]
    split_ifs with heq
    · have hh : h' = invH h := beq_iff_eq.mp heq
      subst hh
      simp [evalH, hGen_invH, ← mul_assoc]
    · rfl

private lemma evalV_consRedV (v : VLet) (vs : List VLet) :
    evalV (consRedV v vs) = vGen v * evalV vs := by
  cases vs with
  | nil => simp [consRedV, evalV]
  | cons v' vs =>
    simp only [consRedV]
    split_ifs with heq
    · have hv : v' = invV v := beq_iff_eq.mp heq
      subst hv
      simp [evalV, vGen_invV, ← mul_assoc]
    · rfl

private def pushList (v : VLet) : List HLet → List HLet × VLet
  | [] => ([], v)
  | h :: hs =>
    let p := sw v h
    let q := pushList p.2 hs
    (consRedH p.1 q.1, q.2)

private lemma pushList_spec (v : VLet) (hs : List HLet) :
    vGen v * evalH hs = evalH (pushList v hs).1 * vGen (pushList v hs).2 := by
  induction hs generalizing v with
  | nil => simp [pushList, evalH]
  | cons h hs ih =>
    simp only [pushList, evalH, evalH_consRedH]
    rw [← mul_assoc, sw_spec v h, mul_assoc, ih (sw v h).2, mul_assoc]

private def evalGen10 (l : Fin 10 × Bool) : RattaggiSigma :=
  PresentedGroup.mk rattaggiRelators (rattaggiSGen l.1 l.2)

private def evalWord10 : List (Fin 10 × Bool) → RattaggiSigma
  | [] => 1
  | l :: ls => evalGen10 l * evalWord10 ls

private def normWord : List (Fin 10 × Bool) → List HLet × List VLet
  | [] => ([], [])
  | (i, b) :: ls =>
    let (u, w) := normWord ls
    if hlt : i.val < 6 then
      (consRedH (⟨i.val, hlt⟩, b) u, w)
    else
      let p := pushList (⟨i.val - 6, by omega⟩, b) u
      (p.1, consRedV p.2 w)

private lemma normWord_spec (ls : List (Fin 10 × Bool)) :
    evalWord10 ls = evalH (normWord ls).1 * evalV (normWord ls).2 := by
  induction ls with
  | nil => simp [evalWord10, normWord, evalH, evalV]
  | cons l ls ih =>
    rcases l with ⟨i, b⟩
    simp only [evalWord10, normWord]
    split_ifs with hlt
    · have hg : evalGen10 (i, b) = hGen (⟨i.val, hlt⟩, b) := by
        simp [evalGen10, hGen, hToFin10]
      rw [hg, ih, evalH_consRedH, mul_assoc]
    · have hg : evalGen10 (i, b) = vGen (⟨i.val - 6, by omega⟩, b) := by
        simp only [evalGen10, vGen, vToFin10]
        congr 2
        ext
        dsimp only
        omega
      rw [hg, ih, evalV_consRedV, ← mul_assoc, pushList_spec, mul_assoc]

/-! ### The faithful action of `RattaggiSigma` on `FreeGroup (Fin 6) × FreeGroup (Fin 4)` -/

private def pushFreeRaw (v : VLet) : List HLet → FreeGroup (Fin 6) × VLet
  | [] => (1, v)
  | h :: hs =>
    let p := sw v h
    let q := pushFreeRaw p.2 hs
    (FreeGroup.mk [p.1] * q.1, q.2)

private lemma pushFreeRaw_append (v : VLet) (l₁ l₂ : List HLet) :
    pushFreeRaw v (l₁ ++ l₂) =
      let q₁ := pushFreeRaw v l₁
      let q₂ := pushFreeRaw q₁.2 l₂
      (q₁.1 * q₂.1, q₂.2) := by
  induction l₁ generalizing v with
  | nil => simp [pushFreeRaw]
  | cons h hs ih =>
    simp only [List.cons_append, pushFreeRaw, ih, mul_assoc]

private lemma freeGroup_mk_cancel {α : Type*} (i : α) (b : Bool) :
    FreeGroup.mk [(i, b)] * FreeGroup.mk [(i, !b)] = (1 : FreeGroup α) := by
  change Quot.mk FreeGroup.Red.Step [(i, b), (i, !b)] = Quot.mk FreeGroup.Red.Step []
  exact Quot.sound (FreeGroup.Red.Step.not (L₁ := []) (L₂ := []))

private lemma freeGroup_mk_cancel_H (h : HLet) :
    FreeGroup.mk [h] * FreeGroup.mk [invH h] = (1 : FreeGroup (Fin 6)) :=
  freeGroup_mk_cancel h.1 h.2

private lemma freeGroup_mk_cancel_H_left (h : HLet) :
    FreeGroup.mk [invH h] * FreeGroup.mk [h] = (1 : FreeGroup (Fin 6)) := by
  simpa [invH_invH] using freeGroup_mk_cancel_H (invH h)

private lemma freeGroup_mk_cancel_V (v : VLet) :
    FreeGroup.mk [v] * FreeGroup.mk [invV v] = (1 : FreeGroup (Fin 4)) :=
  freeGroup_mk_cancel v.1 v.2

private lemma freeGroup_mk_cancel_V_left (v : VLet) :
    FreeGroup.mk [invV v] * FreeGroup.mk [v] = (1 : FreeGroup (Fin 4)) := by
  simpa [invV_invV] using freeGroup_mk_cancel_V (invV v)

private lemma pushFreeRaw_step (v : VLet) {l₁ l₂ : List HLet}
    (hs : FreeGroup.Red.Step l₁ l₂) : pushFreeRaw v l₁ = pushFreeRaw v l₂ := by
  cases hs with
  | @not a c x b =>
    rw [pushFreeRaw_append, pushFreeRaw_append]
    simp only [pushFreeRaw]
    have hcan : sw (sw (pushFreeRaw v a).2 (x, b)).2 (x, !b) =
        (invH (sw (pushFreeRaw v a).2 (x, b)).1, (pushFreeRaw v a).2) :=
      sw_cancel_H (pushFreeRaw v a).2 (x, b)
    rw [hcan]
    simp only [← mul_assoc]
    rw [mul_assoc (pushFreeRaw v a).1, freeGroup_mk_cancel_H, mul_one]

private def pushFree (v : VLet) : FreeGroup (Fin 6) → FreeGroup (Fin 6) × VLet :=
  Quot.lift (pushFreeRaw v) fun _ _ h => pushFreeRaw_step v h

private lemma pushFree_one (v : VLet) : pushFree v 1 = (1, v) := rfl

private lemma pushFree_mul (v : VLet) (u₁ u₂ : FreeGroup (Fin 6)) :
    pushFree v (u₁ * u₂) =
      let q₁ := pushFree v u₁
      let q₂ := pushFree q₁.2 u₂
      (q₁.1 * q₂.1, q₂.2) := by
  induction u₁ using Quot.inductionOn with
  | _ l₁ =>
    induction u₂ using Quot.inductionOn with
    | _ l₂ =>
      exact pushFreeRaw_append v l₁ l₂

private lemma pushFree_singleton (v : VLet) (h : HLet) :
    pushFree v (FreeGroup.mk [h]) = (FreeGroup.mk [(sw v h).1], (sw v h).2) := by
  change (FreeGroup.mk [(sw v h).1] * 1, (sw v h).2) = _
  rw [mul_one]

private lemma pushFree_inv_left (v : VLet) (u : FreeGroup (Fin 6)) :
    pushFree (invV v) (pushFree v u).1 = (u, invV (pushFree v u).2) := by
  induction u using Quot.inductionOn with
  | _ l =>
    induction l generalizing v with
    | nil => rfl
    | cons h hs ih =>
      have hstep : pushFree v (FreeGroup.mk (h :: hs)) =
          (FreeGroup.mk [(sw v h).1] * (pushFree (sw v h).2 (FreeGroup.mk hs)).1,
           (pushFree (sw v h).2 (FreeGroup.mk hs)).2) := rfl
      have hmk : Quot.mk FreeGroup.Red.Step (h :: hs) = FreeGroup.mk (h :: hs) := rfl
      rw [hmk, hstep]
      dsimp only
      rw [pushFree_mul, pushFree_singleton, sw_cancel_V]
      dsimp only
      have hih : pushFree (invV (sw v h).2) (pushFree (sw v h).2 (FreeGroup.mk hs)).1 =
          (FreeGroup.mk hs, invV (pushFree (sw v h).2 (FreeGroup.mk hs)).2) := ih (sw v h).2
      rw [hih]
      rfl

private def actHPerm (h : HLet) : Equiv.Perm (FreeGroup (Fin 6) × FreeGroup (Fin 4)) where
  toFun s := (FreeGroup.mk [h] * s.1, s.2)
  invFun s := (FreeGroup.mk [invH h] * s.1, s.2)
  left_inv s := by
    ext
    · dsimp only
      rw [← mul_assoc, freeGroup_mk_cancel_H_left h, one_mul]
    · rfl
  right_inv s := by
    ext
    · dsimp only
      rw [← mul_assoc, freeGroup_mk_cancel_H h, one_mul]
    · rfl

private def actVPerm (v : VLet) : Equiv.Perm (FreeGroup (Fin 6) × FreeGroup (Fin 4)) where
  toFun s :=
    let p := pushFree v s.1
    (p.1, FreeGroup.mk [p.2] * s.2)
  invFun s :=
    let p := pushFree (invV v) s.1
    (p.1, FreeGroup.mk [p.2] * s.2)
  left_inv s := by
    dsimp only
    rw [pushFree_inv_left]
    ext
    · rfl
    · dsimp only
      rw [← mul_assoc, freeGroup_mk_cancel_V_left (pushFree v s.1).2, one_mul]
  right_inv s := by
    dsimp only
    have h := pushFree_inv_left (invV v) s.1
    rw [invV_invV] at h
    rw [h]
    ext
    · rfl
    · dsimp only
      rw [← mul_assoc, freeGroup_mk_cancel_V_left (pushFree (invV v) s.1).2, one_mul]

private lemma actHPerm_inv (h : HLet) : (actHPerm h)⁻¹ = actHPerm (invH h) := by
  ext s <;> rfl

private lemma actVPerm_inv (v : VLet) : (actVPerm v)⁻¹ = actVPerm (invV v) := by
  ext s <;> rfl

private def genPerm (i : Fin 10) : Equiv.Perm (FreeGroup (Fin 6) × FreeGroup (Fin 4)) :=
  if hlt : i.val < 6 then actHPerm (⟨i.val, hlt⟩, true)
  else actVPerm (⟨i.val - 6, by omega⟩, true)

private lemma lift_sgen_H (h : HLet) :
    FreeGroup.lift genPerm (rattaggiSGen (hToFin10 h.1) h.2) = actHPerm h := by
  rcases h with ⟨i, b⟩
  cases b
  · simp [rattaggiSGen, genPerm, hToFin10, i.isLt, actHPerm_inv, invH]
  · simp [rattaggiSGen, genPerm, hToFin10, i.isLt]

private lemma lift_sgen_V (v : VLet) :
    FreeGroup.lift genPerm (rattaggiSGen (vToFin10 v.1) v.2) = actVPerm v := by
  rcases v with ⟨i, b⟩
  have hge : ¬(i.val + 6 < 6) := by omega
  cases b
  · simp [rattaggiSGen, genPerm, vToFin10, hge, actVPerm_inv, invV]
  · simp [rattaggiSGen, genPerm, vToFin10, hge]

private lemma act_square_eq_one {sq : HLet × VLet × HLet × VLet} (hsq : sq ∈ rSquares) :
    actHPerm sq.1 * actVPerm sq.2.1 * actHPerm sq.2.2.1 * actVPerm sq.2.2.2 = 1 := by
  rcases sq with ⟨h1, v1, h2, v2⟩
  have hsw : sw v1 h2 = (invH h1, invV v2) := sw_of_square _ hsq
  ext ⟨u, w⟩
  · change FreeGroup.mk [h1] *
      (pushFree v1 (FreeGroup.mk [h2] * (pushFree v2 u).1)).1 = u
    rw [pushFree_mul, pushFree_singleton, hsw]
    dsimp only
    rw [pushFree_inv_left, ← mul_assoc, freeGroup_mk_cancel_H h1, one_mul]
  · change FreeGroup.mk [(pushFree v1 (FreeGroup.mk [h2] * (pushFree v2 u).1)).2] *
      (FreeGroup.mk [(pushFree v2 u).2] * w) = w
    rw [pushFree_mul, pushFree_singleton, hsw]
    dsimp only
    rw [pushFree_inv_left]
    dsimp only
    rw [← mul_assoc, freeGroup_mk_cancel_V_left (pushFree v2 u).2, one_mul]

private lemma lift_square_eq_one {sq : HLet × VLet × HLet × VLet} (hsq : sq ∈ rSquares) :
    FreeGroup.lift genPerm
      (rattaggiSqRel (hToFin10 sq.1.1, sq.1.2) (vToFin10 sq.2.1.1, sq.2.1.2)
        (hToFin10 sq.2.2.1.1, sq.2.2.1.2) (vToFin10 sq.2.2.2.1, sq.2.2.2.2)) = 1 := by
  simp only [rattaggiSqRel, map_mul, lift_sgen_H, lift_sgen_V]
  exact act_square_eq_one hsq

private lemma mem_rattaggiRelators_exists_square {r : FreeGroup (Fin 10)}
    (hr : r ∈ rattaggiRelators) :
    ∃ sq ∈ rSquares, r = rattaggiSqRel (hToFin10 sq.1.1, sq.1.2)
      (vToFin10 sq.2.1.1, sq.2.1.2) (hToFin10 sq.2.2.1.1, sq.2.2.1.2)
      (vToFin10 sq.2.2.2.1, sq.2.2.2.2) := by
  simp only [rattaggiRelators, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨((0, true), (0, true), (1, false), (1, false)), by decide, rfl⟩
  · exact ⟨((0, true), (1, true), (0, false), (0, false)), by decide, rfl⟩
  · exact ⟨((0, true), (2, true), (1, false), (2, false)), by decide, rfl⟩
  · exact ⟨((0, true), (2, false), (1, false), (1, true)), by decide, rfl⟩
  · exact ⟨((0, true), (0, false), (1, false), (2, true)), by decide, rfl⟩
  · exact ⟨((1, true), (1, true), (1, false), (0, false)), by decide, rfl⟩
  · exact ⟨((2, true), (0, true), (3, false), (1, false)), by decide, rfl⟩
  · exact ⟨((2, true), (1, true), (2, false), (0, false)), by decide, rfl⟩
  · exact ⟨((2, true), (2, true), (3, false), (2, false)), by decide, rfl⟩
  · exact ⟨((2, true), (2, false), (3, false), (1, true)), by decide, rfl⟩
  · exact ⟨((2, true), (0, false), (3, false), (2, true)), by decide, rfl⟩
  · exact ⟨((3, true), (1, true), (3, false), (0, false)), by decide, rfl⟩
  · exact ⟨((0, true), (3, true), (2, true), (3, true)), by decide, rfl⟩
  · exact ⟨((0, true), (3, false), (1, true), (3, false)), by decide, rfl⟩
  · exact ⟨((1, true), (3, true), (4, true), (3, true)), by decide, rfl⟩
  · exact ⟨((2, true), (3, false), (3, false), (3, false)), by decide, rfl⟩
  · exact ⟨((3, true), (3, false), (4, true), (3, false)), by decide, rfl⟩
  · exact ⟨((4, true), (0, true), (5, false), (1, true)), by decide, rfl⟩
  · exact ⟨((4, true), (1, true), (5, false), (1, false)), by decide, rfl⟩
  · exact ⟨((4, true), (2, true), (4, false), (2, false)), by decide, rfl⟩
  · exact ⟨((4, true), (1, false), (5, false), (0, false)), by decide, rfl⟩
  · exact ⟨((4, true), (0, false), (5, false), (0, true)), by decide, rfl⟩
  · exact ⟨((5, true), (2, true), (5, false), (3, false)), by decide, rfl⟩
  · exact ⟨((5, true), (3, true), (5, false), (2, true)), by decide, rfl⟩

/-- The faithful permutation action `RattaggiSigma →* Equiv.Perm (F₆ × F₄)` on the product of
trees `T₁₂ × T₈`. -/
private def rattaggiAct : RattaggiSigma →* Equiv.Perm (FreeGroup (Fin 6) × FreeGroup (Fin 4)) :=
  PresentedGroup.toGroup (f := genPerm) fun _ hr => by
    obtain ⟨_, hsq, rfl⟩ := mem_rattaggiRelators_exists_square hr
    exact lift_square_eq_one hsq

private lemma rattaggiAct_hGen (h : HLet) : rattaggiAct (hGen h) = actHPerm h :=
  lift_sgen_H h

private lemma rattaggiAct_vGen (v : VLet) : rattaggiAct (vGen v) = actVPerm v :=
  lift_sgen_V v

/-! ### The explicit 4-element Klein-bottle cycle and 13-element ravel in `RattaggiSigma0` -/

private def rx0 : RattaggiSigma := hGen (0, true) * hGen (1, false)
private def rx1 : RattaggiSigma :=
  vGen (3, true) * vGen (0, false) * vGen (2, true) * vGen (3, false)
private def rx2 : RattaggiSigma := hGen (2, false) * hGen (4, true)
private def rx3 : RattaggiSigma :=
  vGen (3, true) * vGen (2, false) * vGen (1, true) * vGen (3, false)

private lemma rx0_mem : rx0 ∈ RattaggiSigma0 := by
  simp only [RattaggiSigma0, MonoidHom.mem_ker, rx0, hGen, hToFin10, rattaggiSGen,
    map_mul, rattaggiParity]
  decide

private lemma rx1_mem : rx1 ∈ RattaggiSigma0 := by
  simp only [RattaggiSigma0, MonoidHom.mem_ker, rx1, vGen, vToFin10, rattaggiSGen,
    map_mul, rattaggiParity]
  decide

private lemma rx2_mem : rx2 ∈ RattaggiSigma0 := by
  simp only [RattaggiSigma0, MonoidHom.mem_ker, rx2, hGen, hToFin10, rattaggiSGen,
    map_mul, rattaggiParity]
  decide

private lemma rx3_mem : rx3 ∈ RattaggiSigma0 := by
  simp only [RattaggiSigma0, MonoidHom.mem_ker, rx3, vGen, vToFin10, rattaggiSGen,
    map_mul, rattaggiParity]
  decide

private def s0 : RattaggiSigma0 := ⟨rx0, rx0_mem⟩
private def s1 : RattaggiSigma0 := ⟨rx1, rx1_mem⟩
private def s2 : RattaggiSigma0 := ⟨rx2, rx2_mem⟩
private def s3 : RattaggiSigma0 := ⟨rx3, rx3_mem⟩

private lemma eq_one_of_normWord_nil {ls : List (Fin 10 × Bool)} (h : normWord ls = ([], [])) :
    evalWord10 ls = 1 := by
  rw [normWord_spec, h]
  simp [evalH, evalV]

private lemma rel_01 : s0 * s1 * s0⁻¹ = s1⁻¹ := by
  apply mul_eq_one_iff_eq_inv.mp
  apply Subtype.ext
  have h := eq_one_of_normWord_nil
    (ls := [(0, true), (1, false), (9, true), (6, false), (8, true), (9, false),
            (1, true), (0, false), (9, true), (6, false), (8, true), (9, false)])
    (by decide)
  simpa [s0, s1, rx0, rx1, evalWord10, evalGen10, hGen, vGen, hToFin10, vToFin10,
    rattaggiSGen, mul_assoc] using h

private lemma rel_12 : s1 * (s2 * s2) * s1⁻¹ = (s2 * s2)⁻¹ := by
  apply mul_eq_one_iff_eq_inv.mp
  apply Subtype.ext
  have h := eq_one_of_normWord_nil
    (ls := [(9, true), (6, false), (8, true), (9, false),
            (2, false), (4, true), (2, false), (4, true),
            (9, true), (8, false), (6, true), (9, false),
            (2, false), (4, true), (2, false), (4, true)])
    (by decide)
  simpa [s1, s2, rx1, rx2, evalWord10, evalGen10, hGen, vGen, hToFin10, vToFin10,
    rattaggiSGen, mul_assoc] using h

private lemma rel_23 : s2 * s3 * s2⁻¹ = s3⁻¹ := by
  apply mul_eq_one_iff_eq_inv.mp
  apply Subtype.ext
  have h := eq_one_of_normWord_nil
    (ls := [(2, false), (4, true), (9, true), (8, false), (7, true), (9, false),
            (4, false), (2, true), (9, true), (8, false), (7, true), (9, false)])
    (by decide)
  simpa [s2, s3, rx2, rx3, evalWord10, evalGen10, hGen, vGen, hToFin10, vToFin10,
    rattaggiSGen, mul_assoc] using h

private lemma rel_30 : s3 * (s0 * s0) * s3⁻¹ = (s0 * s0)⁻¹ := by
  apply mul_eq_one_iff_eq_inv.mp
  apply Subtype.ext
  have h := eq_one_of_normWord_nil
    (ls := [(9, true), (8, false), (7, true), (9, false),
            (0, true), (1, false), (0, true), (1, false),
            (9, true), (7, false), (8, true), (9, false),
            (0, true), (1, false), (0, true), (1, false)])
    (by decide)
  simpa [s3, s0, rx3, rx0, evalWord10, evalGen10, hGen, vGen, hToFin10, vToFin10,
    rattaggiSGen, mul_assoc] using h

private lemma freeGroup_mk_ne_one {α : Type*} [DecidableEq α] {l : List (α × Bool)}
    (hl : FreeGroup.reduce l ≠ []) : FreeGroup.mk l ≠ (1 : FreeGroup α) := by
  intro h
  have := congrArg FreeGroup.toWord h
  simp only [FreeGroup.toWord_mk, FreeGroup.toWord_one] at this
  exact hl this

private lemma s0_pow4_ne_one : s0 * s0 * (s0 * s0) ≠ 1 := by
  intro h
  have hact := congrArg (fun g : RattaggiSigma0 => (rattaggiAct g.1 (1, 1)).1) h
  simp only [Subgroup.coe_mul, OneMemClass.coe_one, s0, rx0, map_mul, rattaggiAct_hGen,
    Equiv.Perm.mul_apply, actHPerm, Equiv.coe_fn_mk, map_one, Equiv.Perm.one_apply,
    mul_one] at hact
  have hl : FreeGroup.mk [(0, true), (1, false), (0, true), (1, false),
      (0, true), (1, false), (0, true), (1, false)] = (1 : FreeGroup (Fin 6)) := by
    simpa [FreeGroup.mul_mk, mul_assoc] using hact
  exact freeGroup_mk_ne_one (by decide) hl

private lemma s0_ne_one : s0 ≠ 1 := by
  intro h; apply s0_pow4_ne_one; simp [h]

private lemma s2_pow4_ne_one : s2 * s2 * (s2 * s2) ≠ 1 := by
  intro h
  have hact := congrArg (fun g : RattaggiSigma0 => (rattaggiAct g.1 (1, 1)).1) h
  simp only [Subgroup.coe_mul, OneMemClass.coe_one, s2, rx2, map_mul, rattaggiAct_hGen,
    Equiv.Perm.mul_apply, actHPerm, Equiv.coe_fn_mk, map_one, Equiv.Perm.one_apply,
    mul_one] at hact
  have hl : FreeGroup.mk [(2, false), (4, true), (2, false), (4, true),
      (2, false), (4, true), (2, false), (4, true)] = (1 : FreeGroup (Fin 6)) := by
    simpa [FreeGroup.mul_mk, mul_assoc] using hact
  exact freeGroup_mk_ne_one (by decide) hl

private lemma s2_ne_one : s2 ≠ 1 := by
  intro h; apply s2_pow4_ne_one; simp [h]

private lemma s1_pow2_ne_one : s1 * s1 ≠ 1 := by
  intro h
  have hact := congrArg (fun g : RattaggiSigma0 => (rattaggiAct g.1 (1, 1)).2) h
  simp only [Subgroup.coe_mul, OneMemClass.coe_one, s1, rx1, map_mul, rattaggiAct_vGen,
    Equiv.Perm.mul_apply, actVPerm, Equiv.coe_fn_mk, pushFree_one, map_one,
    Equiv.Perm.one_apply, mul_one] at hact
  have hl : FreeGroup.mk [(3, true), (0, false), (2, true), (3, false),
      (3, true), (0, false), (2, true), (3, false)] = (1 : FreeGroup (Fin 4)) := by
    simpa [FreeGroup.mul_mk, mul_assoc] using hact
  exact freeGroup_mk_ne_one (by decide) hl

private lemma s3_pow2_ne_one : s3 * s3 ≠ 1 := by
  intro h
  have hact := congrArg (fun g : RattaggiSigma0 => (rattaggiAct g.1 (1, 1)).2) h
  simp only [Subgroup.coe_mul, OneMemClass.coe_one, s3, rx3, map_mul, rattaggiAct_vGen,
    Equiv.Perm.mul_apply, actVPerm, Equiv.coe_fn_mk, pushFree_one, map_one,
    Equiv.Perm.one_apply, mul_one] at hact
  have hl : FreeGroup.mk [(3, true), (2, false), (1, true), (3, false),
      (3, true), (2, false), (1, true), (3, false)] = (1 : FreeGroup (Fin 4)) := by
    simpa [FreeGroup.mul_mk, mul_assoc] using hact
  exact freeGroup_mk_ne_one (by decide) hl

private lemma boundary_step {H : Type*} [Group H] {u a : H}
    (hconj : u * a * u⁻¹ = a⁻¹) (ha2 : a * a ≠ 1) :
    u * a⁻¹ ≠ 1 ∧ (u * a⁻¹) * a = u ∧ (u * a⁻¹)⁻¹ * a = u⁻¹ := by
  refine ⟨?_, by simp [mul_assoc], ?_⟩
  · intro h1
    have hua : u = a := mul_inv_eq_one.mp h1
    subst hua
    have heq : u = u⁻¹ := by simpa [mul_assoc] using hconj
    apply ha2
    calc u * u = u * u⁻¹ := by rw [← heq]
      _ = 1 := mul_inv_cancel u
  · have hleft : a * u⁻¹ = u⁻¹ * a⁻¹ := by
      calc a * u⁻¹ = u⁻¹ * (u * a * u⁻¹) := by simp [mul_assoc]
        _ = u⁻¹ * a⁻¹ := by rw [hconj]
    calc (u * a⁻¹)⁻¹ * a = a * u⁻¹ * a := by simp [mul_assoc]
      _ = u⁻¹ * a⁻¹ * a := by rw [hleft]
      _ = u⁻¹ := by simp [mul_assoc]

private lemma inv_conj {H : Type*} [Group H] {u a : H} (h : u * a * u⁻¹ = a⁻¹) :
    u * a⁻¹ * u⁻¹ = (a⁻¹)⁻¹ := by
  simpa [mul_assoc] using congrArg Inv.inv h

private lemma inv_sq_ne_one {H : Type*} [Group H] {a : H} (h : a * a ≠ 1) :
    a⁻¹ * a⁻¹ ≠ 1 := by
  intro heq
  apply h
  have := congrArg Inv.inv heq
  simpa [mul_assoc] using this

/-- Rattaggi's simple subgroup `Σ₀` contains an explicit `13`-element ravel arising from a
`4`-element Klein-bottle cycle `(a₁a₂⁻¹, b₄b₁⁻¹b₃b₄⁻¹, a₃⁻¹a₅, b₄b₃⁻¹b₂b₄⁻¹)` with exponents
`(2, 1, 2, 1)`. -/
theorem rattaggiSigma0_exists_ravel_13 :
    ∃ A : Finset RattaggiSigma0, Collision.IsRavel A ∧ A.card ≤ 13 := by
  classical
  let L : List RattaggiSigma0 :=
    [1, s0, s0⁻¹, s0 * s0, (s0 * s0)⁻¹, s1, s1⁻¹, s2, s2⁻¹, s2 * s2, (s2 * s2)⁻¹, s3, s3⁻¹]
  let A : Finset RattaggiSigma0 := L.toFinset
  have hmem : ∀ x, x ∈ L → x ∈ A := fun _ hx => List.mem_toFinset.mpr hx
  have h1A : (1 : RattaggiSigma0) ∈ A := hmem _ (by simp only [L, List.mem_cons, true_or])
  have hs0A : s0 ∈ A := hmem _ (by simp only [L, List.mem_cons, true_or, or_true])
  have hs0iA : s0⁻¹ ∈ A := hmem _ (by simp only [L, List.mem_cons, true_or, or_true])
  have hs02A : s0 * s0 ∈ A := hmem _ (by simp only [L, List.mem_cons, true_or, or_true])
  have hs02iA : (s0 * s0)⁻¹ ∈ A := hmem _ (by simp only [L, List.mem_cons, true_or, or_true])
  have hs1A : s1 ∈ A := hmem _ (by simp only [L, List.mem_cons, true_or, or_true])
  have hs1iA : s1⁻¹ ∈ A := hmem _ (by simp only [L, List.mem_cons, true_or, or_true])
  have hs2A : s2 ∈ A := hmem _ (by simp only [L, List.mem_cons, true_or, or_true])
  have hs2iA : s2⁻¹ ∈ A := hmem _ (by simp only [L, List.mem_cons, true_or, or_true])
  have hs22A : s2 * s2 ∈ A := hmem _ (by simp only [L, List.mem_cons, true_or, or_true])
  have hs22iA : (s2 * s2)⁻¹ ∈ A := hmem _ (by simp only [L, List.mem_cons, true_or, or_true])
  have hs3A : s3 ∈ A := hmem _ (by simp only [L, List.mem_cons, true_or, or_true])
  have hs3iA : s3⁻¹ ∈ A := hmem _ (by simp only [L, List.mem_cons, true_or, or_true])
  have hcard : A.card ≤ 13 := (List.toFinset_card_le L).trans (by decide)
  refine ⟨A, ⟨⟨1, h1A⟩, ?_⟩, hcard⟩
  intro a ha
  simp only [A, L, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨s0, s0_ne_one, by rw [mul_one]; exact hs0A, by rw [mul_one]; exact hs0iA⟩
  · exact ⟨s0, s0_ne_one, hs02A, by rw [inv_mul_cancel]; exact h1A⟩
  · exact ⟨s0, s0_ne_one, by rw [mul_inv_cancel]; exact h1A,
      by rw [← mul_inv_rev]; exact hs02iA⟩
  · obtain ⟨hg, h1, h2⟩ := boundary_step rel_30 s0_pow4_ne_one
    exact ⟨s3 * (s0 * s0)⁻¹, hg, by rw [h1]; exact hs3A, by rw [h2]; exact hs3iA⟩
  · obtain ⟨hg, h1, h2⟩ := boundary_step (inv_conj rel_30) (inv_sq_ne_one s0_pow4_ne_one)
    exact ⟨s3 * ((s0 * s0)⁻¹)⁻¹, hg, by rw [h1]; exact hs3A, by rw [h2]; exact hs3iA⟩
  · obtain ⟨hg, h1, h2⟩ := boundary_step rel_01 s1_pow2_ne_one
    exact ⟨s0 * s1⁻¹, hg, by rw [h1]; exact hs0A, by rw [h2]; exact hs0iA⟩
  · obtain ⟨hg, h1, h2⟩ := boundary_step (inv_conj rel_01) (inv_sq_ne_one s1_pow2_ne_one)
    exact ⟨s0 * (s1⁻¹)⁻¹, hg, by rw [h1]; exact hs0A, by rw [h2]; exact hs0iA⟩
  · exact ⟨s2, s2_ne_one, hs22A, by rw [inv_mul_cancel]; exact h1A⟩
  · exact ⟨s2, s2_ne_one, by rw [mul_inv_cancel]; exact h1A,
      by rw [← mul_inv_rev]; exact hs22iA⟩
  · obtain ⟨hg, h1, h2⟩ := boundary_step rel_12 s2_pow4_ne_one
    exact ⟨s1 * (s2 * s2)⁻¹, hg, by rw [h1]; exact hs1A, by rw [h2]; exact hs1iA⟩
  · obtain ⟨hg, h1, h2⟩ := boundary_step (inv_conj rel_12) (inv_sq_ne_one s2_pow4_ne_one)
    exact ⟨s1 * ((s2 * s2)⁻¹)⁻¹, hg, by rw [h1]; exact hs1A, by rw [h2]; exact hs1iA⟩
  · obtain ⟨hg, h1, h2⟩ := boundary_step rel_23 s3_pow2_ne_one
    exact ⟨s2 * s3⁻¹, hg, by rw [h1]; exact hs2A, by rw [h2]; exact hs2iA⟩
  · obtain ⟨hg, h1, h2⟩ := boundary_step (inv_conj rel_23) (inv_sq_ne_one s3_pow2_ne_one)
    exact ⟨s2 * (s3⁻¹)⁻¹, hg, by rw [h1]; exact hs2A, by rw [h2]; exact hs2iA⟩

/-- Rattaggi's subgroup `Σ₀` is not diffuse. -/
theorem rattaggiSigma0_not_diffuse : ¬ Collision.Diffuse RattaggiSigma0 := by
  intro hdiff
  obtain ⟨A, hA, -⟩ := rattaggiSigma0_exists_ravel_13
  exact (Collision.diffuse_iff_forall_not_isRavel.mp hdiff) A hA

end Collision.Cocompact.Proof
