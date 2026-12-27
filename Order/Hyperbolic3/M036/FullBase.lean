module
public import Order.Hyperbolic3.M036.Condition

/-!
# `V₄` symmetry and 8-ary tree sharded `W₂₂`-closure engine for `Boundary.Full` (Item 10)

Uses a depth-5 8-ary tree `RepTree8` (5 pattern matches per random lookup in the Lean kernel
instead of `O(N)` `Array.getElem?` list scans), a 30-step shared-prefix `W₂₂` trie
(`neighbors22`, definitionally equal to `W22.map (stepWord v)`), and lockstep DFS shard
checking (`checkSubTree`).
-/

@[expose] public section
namespace M036.FullBase

open Proof Proof.L Witness.M44 Boundary Complex Character
open M036.Rep M036.Sym M036.DirichletData M036.Dirichlet M036.Faithful M036.Condition

/-! ## Part 1: Exact integer `V₄` actions on `Five.Four ℤ` -/

def vSwap (x : Five.Four ℤ) : Five.Four ℤ :=
  let (u, v, w, h) := x
  let zh := Five.Z h
  let th := Five.T h
  ((u.1 + 2 * zh.1, u.2 + 2 * zh.2), w + th, v + th, -h)

def vInv (x : Five.Four ℤ) : Five.Four ℤ :=
  let (u, v, w, h) := x
  let tv := Five.T v
  let tw := Five.T w
  let th := Five.T h
  let zh := Five.Z h
  (u + tv + tw - zh, -v - th, -w - th, h)

def vSym : Fin 4 → Five.Four ℤ → Five.Four ℤ
  | ⟨0, _⟩ => id
  | ⟨1, _⟩ => vSwap
  | ⟨2, _⟩ => vInv
  | ⟨3, _⟩ => fun x => vSwap (vInv x)

def symLetter : Fin 4 → L → L
  | ⟨0, _⟩, c => c
  | ⟨1, _⟩, a => b
  | ⟨1, _⟩, b => a
  | ⟨1, _⟩, A => B
  | ⟨1, _⟩, B => A
  | ⟨2, _⟩, a => A
  | ⟨2, _⟩, A => a
  | ⟨2, _⟩, b => B
  | ⟨2, _⟩, B => b
  | ⟨3, _⟩, a => B
  | ⟨3, _⟩, B => a
  | ⟨3, _⟩, b => A
  | ⟨3, _⟩, A => b

def symWord (k : Fin 4) (w : Word) : Word := w.map (symLetter k)

lemma vSwap_invol (x : Five.Four ℤ) : vSwap (vSwap x) = x := by
  rcases x with ⟨⟨u0, u1⟩, ⟨v0, v1⟩, ⟨w0, w1⟩, ⟨h0, h1⟩⟩
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))) <;>
    (simp only [vSwap, Five.Z, Five.T, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]; try omega)

lemma vInv_invol (x : Five.Four ℤ) : vInv (vInv x) = x := by
  rcases x with ⟨⟨u0, u1⟩, ⟨v0, v1⟩, ⟨w0, w1⟩, ⟨h0, h1⟩⟩
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))) <;>
    (simp only [vInv, Five.Z, Five.T, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]; try omega)

lemma vSwap_vInv_comm (x : Five.Four ℤ) : vSwap (vInv x) = vInv (vSwap x) := by
  rcases x with ⟨⟨u0, u1⟩, ⟨v0, v1⟩, ⟨w0, w1⟩, ⟨h0, h1⟩⟩
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))) <;>
    (simp only [vSwap, vInv, Five.Z, Five.T, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]; try omega)

lemma vSym_invol (k : Fin 4) (x : Five.Four ℤ) : vSym k (vSym k x) = x := by
  fin_cases k
  · rfl
  · exact vSwap_invol x
  · exact vInv_invol x
  · change vSwap (vInv (vSwap (vInv x))) = x
    rw [← vSwap_vInv_comm (vInv x), vSwap_invol, vInv_invol]

lemma vSwap_step (x : Five.Four ℤ) (c : L) :
    vSwap (Five.step x c) = Five.step (vSwap x) (symLetter ⟨1, by decide⟩ c) := by
  rcases x with ⟨⟨u0, u1⟩, ⟨v0, v1⟩, ⟨w0, w1⟩, ⟨h0, h1⟩⟩
  cases c <;>
    (refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))) <;>
     (simp only [vSwap, Five.step, symLetter, Five.Z, Five.T,
       Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]; try omega))

lemma vInv_step (x : Five.Four ℤ) (c : L) :
    vInv (Five.step x c) = Five.step (vInv x) (symLetter ⟨2, by decide⟩ c) := by
  rcases x with ⟨⟨u0, u1⟩, ⟨v0, v1⟩, ⟨w0, w1⟩, ⟨h0, h1⟩⟩
  cases c <;>
    (refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))) <;>
     (simp only [vInv, Five.step, symLetter, Five.Z, Five.T,
       Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]; try omega))

lemma vSym_step (k : Fin 4) (x : Five.Four ℤ) (c : L) :
    vSym k (Five.step x c) = Five.step (vSym k x) (symLetter k c) := by
  fin_cases k
  · rfl
  · exact vSwap_step x c
  · exact vInv_step x c
  · change vSwap (vInv (Five.step x c)) = Five.step (vSwap (vInv x)) (symLetter ⟨3, by decide⟩ c)
    rw [vInv_step, vSwap_step]
    cases c <;> rfl

lemma vSym_stepWord (k : Fin 4) (x : Five.Four ℤ) (w : Word) :
    vSym k (stepWord x w) = stepWord (vSym k x) (symWord k w) := by
  induction w generalizing x with
  | nil => rfl
  | cons c u ih =>
    simp only [stepWord, symWord, List.map_cons, List.foldl_cons]
    change vSym k (stepWord (Five.step x c) u) = stepWord (Five.step (vSym k x) (symLetter k c)) (symWord k u)
    rw [ih, vSym_step]

lemma score_vSwap (x : Five.Four ℤ) : score (vSwap x) = score x := by
  rcases x with ⟨⟨u0, u1⟩, ⟨v0, v1⟩, ⟨w0, w1⟩, ⟨h0, h1⟩⟩
  simp only [score, coords, vSwap, eNorm, Five.Z, Five.T, Prod.mk.injEq,
    Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
  constructor <;> ring

lemma score_vInv (x : Five.Four ℤ) : score (vInv x) = score x := by
  rcases x with ⟨⟨u0, u1⟩, ⟨v0, v1⟩, ⟨w0, w1⟩, ⟨h0, h1⟩⟩
  simp only [score, coords, vInv, eNorm, Five.Z, Five.T, Prod.mk.injEq,
    Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
  constructor <;> ring

lemma score_vSym (k : Fin 4) (x : Five.Four ℤ) : score (vSym k x) = score x := by
  fin_cases k
  · rfl
  · exact score_vSwap x
  · exact score_vInv x
  · change score (vSwap (vInv x)) = score x
    rw [score_vSwap, score_vInv]

lemma F_evalSym_vSym (k : Fin 4) (x : Five.Four ℤ) :
    F (evalSym (vSym k x)) = F (evalSym x) := by
  have h1 := F_evalSym (vSym k x)
  have h2 := F_evalSym x
  rw [score_vSym] at h1
  linarith

/-! ## Part 2: Depth-5 8-ary tree `RepTree8`, 30-step `W₂₂` trie, and DFS shard checker -/

def unpackV (p : Nat) : Five.Four ℤ :=
  let c0 : ℤ := ((p % 64 : Nat) : ℤ) - 32
  let p1 := p / 64
  let c1 : ℤ := ((p1 % 64 : Nat) : ℤ) - 32
  let p2 := p1 / 64
  let c2 : ℤ := ((p2 % 64 : Nat) : ℤ) - 32
  let p3 := p2 / 64
  let c3 : ℤ := ((p3 % 64 : Nat) : ℤ) - 32
  let p4 := p3 / 64
  let c4 : ℤ := ((p4 % 64 : Nat) : ℤ) - 32
  let p5 := p4 / 64
  let c5 : ℤ := ((p5 % 64 : Nat) : ℤ) - 32
  let p6 := p5 / 64
  let c6 : ℤ := ((p6 % 64 : Nat) : ℤ) - 32
  let c7 : ℤ := (((p6 / 64) % 64 : Nat) : ℤ) - 32
  ((c0, c1), (c2, c3), (c4, c5), (c6, c7))

/-- 8-ary lookup tree for `O(1)` (5-step) random access in Lean's kernel. -/
inductive RepTree8 where
  | empty : RepTree8
  | leaf : Nat → RepTree8
  | node : RepTree8 → RepTree8 → RepTree8 → RepTree8 →
           RepTree8 → RepTree8 → RepTree8 → RepTree8 → RepTree8

def getRep8 : Nat → RepTree8 → Option (Five.Four ℤ)
  | _, .empty => none
  | _, .leaf p => some (unpackV p)
  | idx, .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    let q := idx / 8
    match idx % 8 with
    | 0 => getRep8 q c0
    | 1 => getRep8 q c1
    | 2 => getRep8 q c2
    | 3 => getRep8 q c3
    | 4 => getRep8 q c4
    | 5 => getRep8 q c5
    | 6 => getRep8 q c6
    | _ => getRep8 q c7

def RepTree8.toList : RepTree8 → List Nat
  | .empty => []
  | .leaf p => [p]
  | .node c0 c1 c2 c3 c4 c5 c6 c7 =>
      c0.toList ++ c1.toList ++ c2.toList ++ c3.toList ++
      c4.toList ++ c5.toList ++ c6.toList ++ c7.toList

lemma mem_toList_of_getRep8 : ∀ {t : RepTree8} {idx : Nat} {u : Five.Four ℤ},
    getRep8 idx t = some u → ∃ p ∈ t.toList, unpackV p = u
  | .empty, _, _, h => by simp [getRep8] at h
  | .leaf p, _, u, h => by
    simp only [getRep8, Option.some.injEq] at h
    exact ⟨p, by simp [RepTree8.toList], h⟩
  | .node c0 c1 c2 c3 c4 c5 c6 c7, idx, u, h => by
    simp only [getRep8] at h
    have hm : idx % 8 < 8 := Nat.mod_lt idx (by decide)
    match hrem : idx % 8 with
    | 0 => rw [hrem] at h; obtain ⟨p, hp, hu⟩ := mem_toList_of_getRep8 h; exact ⟨p, by simp [RepTree8.toList, hp], hu⟩
    | 1 => rw [hrem] at h; obtain ⟨p, hp, hu⟩ := mem_toList_of_getRep8 h; exact ⟨p, by simp [RepTree8.toList, hp], hu⟩
    | 2 => rw [hrem] at h; obtain ⟨p, hp, hu⟩ := mem_toList_of_getRep8 h; exact ⟨p, by simp [RepTree8.toList, hp], hu⟩
    | 3 => rw [hrem] at h; obtain ⟨p, hp, hu⟩ := mem_toList_of_getRep8 h; exact ⟨p, by simp [RepTree8.toList, hp], hu⟩
    | 4 => rw [hrem] at h; obtain ⟨p, hp, hu⟩ := mem_toList_of_getRep8 h; exact ⟨p, by simp [RepTree8.toList, hp], hu⟩
    | 5 => rw [hrem] at h; obtain ⟨p, hp, hu⟩ := mem_toList_of_getRep8 h; exact ⟨p, by simp [RepTree8.toList, hp], hu⟩
    | 6 => rw [hrem] at h; obtain ⟨p, hp, hu⟩ := mem_toList_of_getRep8 h; exact ⟨p, by simp [RepTree8.toList, hp], hu⟩
    | 7 => rw [hrem] at h; obtain ⟨p, hp, hu⟩ := mem_toList_of_getRep8 h; exact ⟨p, by simp [RepTree8.toList, hp], hu⟩
    | n + 8 => omega

def neighbors22 (v : Five.Four ℤ) : List (Five.Four ℤ) :=
  let va := Five.step v a
  let vA := Five.step v A
  let vb := Five.step v b
  let vB := Five.step v B
  let vaa := Five.step va a
  let vab := Five.step va b
  let vba := Five.step vb a
  let vbb := Five.step vb b
  let vAA := Five.step vA A
  let vAB := Five.step vA B
  let vBA := Five.step vB A
  let vBB := Five.step vB B
  let vaba := Five.step vab a
  let vbab := Five.step vba b
  let vABA := Five.step vAB A
  let vBAB := Five.step vBA B
  let vaab := Five.step vaa b
  let vAAB := Five.step vAA B
  let vbba := Five.step vbb a
  let vBBA := Five.step vBB A
  let vaaba := Five.step vaab a
  let vabaa := Five.step vaba a
  let vAABA := Five.step vAAB A
  let vABAA := Five.step vABA A
  let vbabb := Five.step vbab b
  let vbbab := Five.step vbba b
  let vBABB := Five.step vBAB B
  let vBBAB := Five.step vBBA B
  let vaabaa := Five.step vaaba a
  let vAABAA := Five.step vAABA A
  [va, vA, vb, vB,
   vab, vba, vAB, vBA,
   vaba, vbab, vABA, vBAB,
   vaaba, vabaa, vAABA, vABAA,
   vbabb, vbbab, vBABB, vBBAB,
   vaabaa, vAABAA]

lemma neighbors22_eq (v : Five.Four ℤ) : neighbors22 v = W22.map (stepWord v) := rfl

def checkEdge (root : RepTree8) (v' : Five.Four ℤ) (code : Nat) : Bool :=
  if code == 0 then
    !insideScore 700 v'
  else
    let c := code - 1
    let idx := c / 4
    let sym : Fin 4 := ⟨c % 4, Nat.mod_lt c (by decide)⟩
    match getRep8 idx root with
    | none => false
    | some u => decide (v' = vSym sym u)

def checkListEdges (root : RepTree8) : List (Five.Four ℤ) → Nat → Bool
  | [], _ => true
  | v' :: vs, packed =>
    checkEdge root v' (packed % 131072) && checkListEdges root vs (packed / 131072)

def checkRow (root : RepTree8) (v : Five.Four ℤ) (packed : Nat) : Bool :=
  checkListEdges root (neighbors22 v) packed

/-- Lockstep DFS over a subtree `t`, consuming one packed 22-edge code per `.leaf p`. -/
def checkSubTree (root : RepTree8) : RepTree8 → List Nat → Option (List Nat)
  | .empty, cs => some cs
  | .leaf p, c :: cs => if checkRow root (unpackV p) c then some cs else none
  | .leaf _, [] => none
  | .node c0 c1 c2 c3 c4 c5 c6 c7, cs =>
    match checkSubTree root c0 cs with
    | none => none
    | some cs1 => match checkSubTree root c1 cs1 with
    | none => none
    | some cs2 => match checkSubTree root c2 cs2 with
    | none => none
    | some cs3 => match checkSubTree root c3 cs3 with
    | none => none
    | some cs4 => match checkSubTree root c4 cs4 with
    | none => none
    | some cs5 => match checkSubTree root c5 cs5 with
    | none => none
    | some cs6 => match checkSubTree root c6 cs6 with
    | none => none
    | some cs7 => checkSubTree root c7 cs7

def checkSubTreeOk (root t : RepTree8) (cs : List Nat) : Bool :=
  match checkSubTree root t cs with
  | some [] => true
  | _ => false

def checkW22Sym : Bool :=
  W22.all (fun w => W22.any (fun w' => decide (Five.coeff (back w) = Five.coeff w'))) &&
  (List.finRange 4).all (fun k =>
    W22.all (fun w => W22.any (fun w' => decide (Five.coeff (symWord k w) = Five.coeff w'))))

lemma checkW22Sym_ok : checkW22Sym = true := by decide +kernel

/-! ## Part 3: Soundness of `RepTree8` sharded `W₂₂`-closure and `Boundary.Full` -/

def InOrbit (root : RepTree8) (v : Five.Four ℤ) : Prop :=
  ∃ idx : Nat, ∃ u, getRep8 idx root = some u ∧ ∃ k : Fin 4, v = vSym k u

lemma checkEdge_sound {root : RepTree8} {v' : Five.Four ℤ} {code : Nat}
    (hok : checkEdge root v' code = true) (hF : F (evalSym v') ≤ 350) :
    InOrbit root v' := by
  unfold checkEdge at hok
  split_ifs at hok with h0
  · have hins : insideScore 700 v' = true := by
      rw [insideScore_iff]; push_cast; linarith
    simp [hins] at hok
  · dsimp only at hok
    cases hget : getRep8 ((code - 1) / 4) root with
    | none => simp [hget] at hok
    | some u =>
      simp only [hget, decide_eq_true_eq] at hok
      exact ⟨(code - 1) / 4, u, hget, ⟨(code - 1) % 4, Nat.mod_lt _ (by decide)⟩, hok⟩

lemma checkListEdges_sound {root : RepTree8} :
    ∀ {vs : List (Five.Four ℤ)} {packed : Nat},
      checkListEdges root vs packed = true →
      ∀ v' ∈ vs, F (evalSym v') ≤ 350 → InOrbit root v'
  | [], _, _, _, hv, _ => by simp at hv
  | v1 :: vs, packed, hok, v', hv, hF => by
    simp only [checkListEdges, Bool.and_eq_true] at hok
    rcases List.mem_cons.mp hv with rfl | hmem
    · exact checkEdge_sound hok.1 hF
    · exact checkListEdges_sound hok.2 v' hmem hF

/-- Soundness of DFS `checkSubTree`: if `checkSubTree root t cs = some rest`, then EVERY leaf
reachable by `getRep8 idx t = some u` is `W₂₂`-closed in `InOrbit root`. -/
lemma checkSubTree_sound {root : RepTree8} :
    ∀ {t : RepTree8} {cs rest : List Nat},
      checkSubTree root t cs = some rest →
      ∀ {idx : Nat} {u : Five.Four ℤ}, getRep8 idx t = some u →
        ∀ w ∈ W22, F (evalSym (stepWord u w)) ≤ 350 → InOrbit root (stepWord u w)
  | .empty, _, _, _, _, _, hget => by simp [getRep8] at hget
  | .leaf p, c :: cs, rest, hok, _, u, hget => by
    simp only [checkSubTree] at hok
    split_ifs at hok with hr
    simp only [getRep8, Option.some.injEq] at hget
    rw [← hget]
    dsimp only [checkRow] at hr
    rw [neighbors22_eq] at hr
    intro w hw hF
    exact checkListEdges_sound hr (stepWord (unpackV p) w) (List.mem_map_of_mem hw) hF
  | .leaf _, [], _, hok, _, _, _ => by simp [checkSubTree] at hok
  | .node c0 c1 c2 c3 c4 c5 c6 c7, cs, rest, hok, idx, u, hget => by
    simp only [checkSubTree] at hok
    cases h0 : checkSubTree root c0 cs with
    | none => simp [h0] at hok
    | some cs1 =>
      rw [h0] at hok; dsimp only at hok
      cases h1 : checkSubTree root c1 cs1 with
      | none => simp [h1] at hok
      | some cs2 =>
        rw [h1] at hok; dsimp only at hok
        cases h2 : checkSubTree root c2 cs2 with
        | none => simp [h2] at hok
        | some cs3 =>
          rw [h2] at hok; dsimp only at hok
          cases h3 : checkSubTree root c3 cs3 with
          | none => simp [h3] at hok
          | some cs4 =>
            rw [h3] at hok; dsimp only at hok
            cases h4 : checkSubTree root c4 cs4 with
            | none => simp [h4] at hok
            | some cs5 =>
              rw [h4] at hok; dsimp only at hok
              cases h5 : checkSubTree root c5 cs5 with
              | none => simp [h5] at hok
              | some cs6 =>
                rw [h5] at hok; dsimp only at hok
                cases h6 : checkSubTree root c6 cs6 with
                | none => simp [h6] at hok
                | some cs7 =>
                  rw [h6] at hok; dsimp only at hok
                  simp only [getRep8] at hget
                  have hm : idx % 8 < 8 := Nat.mod_lt idx (by decide)
                  match hrem : idx % 8 with
                  | 0 => rw [hrem] at hget; exact checkSubTree_sound h0 hget
                  | 1 => rw [hrem] at hget; exact checkSubTree_sound h1 hget
                  | 2 => rw [hrem] at hget; exact checkSubTree_sound h2 hget
                  | 3 => rw [hrem] at hget; exact checkSubTree_sound h3 hget
                  | 4 => rw [hrem] at hget; exact checkSubTree_sound h4 hget
                  | 5 => rw [hrem] at hget; exact checkSubTree_sound h5 hget
                  | 6 => rw [hrem] at hget; exact checkSubTree_sound h6 hget
                  | 7 => rw [hrem] at hget; exact checkSubTree_sound hok hget
                  | n + 8 => omega

lemma checkSubTreeOk_sound {root t : RepTree8} {cs : List Nat}
    (hok : checkSubTreeOk root t cs = true)
    {idx : Nat} {u : Five.Four ℤ} (hget : getRep8 idx t = some u) :
    ∀ w ∈ W22, F (evalSym (stepWord u w)) ≤ 350 → InOrbit root (stepWord u w) := by
  unfold checkSubTreeOk at hok
  cases h : checkSubTree root t cs with
  | none => simp [h] at hok
  | some rest =>
    cases rest with
    | nil => exact checkSubTree_sound h hget
    | cons _ _ => simp [h] at hok

/-- Child projector for splitting `RepTree8` verification into small kernel-checked chunks. -/
def child8 (k : Nat) : RepTree8 → RepTree8
  | .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    match k with
    | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3
    | 4 => c4 | 5 => c5 | 6 => c6 | _ => c7
  | _ => .empty

/-- Every leaf in `t` is `W₂₂`-closed within `InOrbit root` at `F_sym ≤ 350`. -/
def SubTreeClosed (root t : RepTree8) : Prop :=
  ∀ {idx : Nat} {u : Five.Four ℤ}, getRep8 idx t = some u →
    ∀ w ∈ W22, F (evalSym (stepWord u w)) ≤ 350 → InOrbit root (stepWord u w)

lemma subTreeClosed_of_ok {root t : RepTree8} {cs : List Nat}
    (hok : checkSubTreeOk root t cs = true) : SubTreeClosed root t :=
  fun hget => checkSubTreeOk_sound hok hget

lemma subTreeClosed_node {root c0 c1 c2 c3 c4 c5 c6 c7 : RepTree8}
    (h0 : SubTreeClosed root c0) (h1 : SubTreeClosed root c1)
    (h2 : SubTreeClosed root c2) (h3 : SubTreeClosed root c3)
    (h4 : SubTreeClosed root c4) (h5 : SubTreeClosed root c5)
    (h6 : SubTreeClosed root c6) (h7 : SubTreeClosed root c7) :
    SubTreeClosed root (.node c0 c1 c2 c3 c4 c5 c6 c7) := by
  intro idx u hget
  simp only [getRep8] at hget
  have hm : idx % 8 < 8 := Nat.mod_lt idx (by decide)
  match hrem : idx % 8 with
  | 0 => rw [hrem] at hget; exact h0 hget
  | 1 => rw [hrem] at hget; exact h1 hget
  | 2 => rw [hrem] at hget; exact h2 hget
  | 3 => rw [hrem] at hget; exact h3 hget
  | 4 => rw [hrem] at hget; exact h4 hget
  | 5 => rw [hrem] at hget; exact h5 hget
  | 6 => rw [hrem] at hget; exact h6 hget
  | 7 => rw [hrem] at hget; exact h7 hget
  | _ + 8 => omega

lemma subTreeClosed_split {root t : RepTree8}
    (ht : t = .node (child8 0 t) (child8 1 t) (child8 2 t) (child8 3 t)
                    (child8 4 t) (child8 5 t) (child8 6 t) (child8 7 t))
    (h0 : SubTreeClosed root (child8 0 t)) (h1 : SubTreeClosed root (child8 1 t))
    (h2 : SubTreeClosed root (child8 2 t)) (h3 : SubTreeClosed root (child8 3 t))
    (h4 : SubTreeClosed root (child8 4 t)) (h5 : SubTreeClosed root (child8 5 t))
    (h6 : SubTreeClosed root (child8 6 t)) (h7 : SubTreeClosed root (child8 7 t)) :
    SubTreeClosed root t :=
  ht ▸ subTreeClosed_node h0 h1 h2 h3 h4 h5 h6 h7

lemma inOrbit_vSym {root : RepTree8} {v : Five.Four ℤ}
    (hv : InOrbit root v) (k : Fin 4) : InOrbit root (vSym k v) := by
  obtain ⟨idx, u, hget, k0, rfl⟩ := hv
  have hcomp : ∃ k1 : Fin 4, vSym k (vSym k0 u) = vSym k1 u := by
    fin_cases k <;> fin_cases k0
    · exact ⟨⟨0, by decide⟩, rfl⟩
    · exact ⟨⟨1, by decide⟩, rfl⟩
    · exact ⟨⟨2, by decide⟩, rfl⟩
    · exact ⟨⟨3, by decide⟩, rfl⟩
    · exact ⟨⟨1, by decide⟩, rfl⟩
    · exact ⟨⟨0, by decide⟩, vSwap_invol _⟩
    · exact ⟨⟨3, by decide⟩, rfl⟩
    · exact ⟨⟨2, by decide⟩, by change vSwap (vSwap (vInv _)) = vInv _; rw [vSwap_invol]⟩
    · exact ⟨⟨2, by decide⟩, rfl⟩
    · exact ⟨⟨3, by decide⟩, (vSwap_vInv_comm _).symm⟩
    · exact ⟨⟨0, by decide⟩, vInv_invol _⟩
    · exact ⟨⟨1, by decide⟩, by
        change vInv (vSwap (vInv _)) = vSwap _
        rw [← vSwap_vInv_comm, vInv_invol]⟩
    · exact ⟨⟨3, by decide⟩, rfl⟩
    · exact ⟨⟨2, by decide⟩, by
        change vSwap (vInv (vSwap _)) = vInv _
        rw [← vSwap_vInv_comm, vSwap_invol]⟩
    · exact ⟨⟨1, by decide⟩, by
        change vSwap (vInv (vInv _)) = vSwap _
        rw [vInv_invol]⟩
    · exact ⟨⟨0, by decide⟩, vSym_invol ⟨3, by decide⟩ _⟩
  obtain ⟨k1, hk1⟩ := hcomp
  exact ⟨idx, u, hget, k1, hk1⟩

lemma vSym_small_in_orbit {root : RepTree8}
    (h0 : getRep8 0 root = some (Five.coeff []))
    (h1 : getRep8 1 root = some (Five.coeff [a])) :
    InOrbit root (Five.coeff []) ∧
    InOrbit root (Five.coeff [a]) ∧
    InOrbit root (Five.coeff [A]) ∧
    InOrbit root (Five.coeff [b]) ∧
    InOrbit root (Five.coeff [B]) := by
  refine ⟨⟨0, Five.coeff [], h0, ⟨0, by decide⟩, rfl⟩,
          ⟨1, Five.coeff [a], h1, ⟨0, by decide⟩, rfl⟩,
          ⟨1, Five.coeff [a], h1, ⟨2, by decide⟩, by decide +kernel⟩,
          ⟨1, Five.coeff [a], h1, ⟨1, by decide⟩, by decide +kernel⟩,
          ⟨1, Five.coeff [a], h1, ⟨3, by decide⟩, by decide +kernel⟩⟩

/-- Complete certification of `B₃₅₀` from sharded `V₄`-orbit `W₂₂`-closure. -/
theorem ball350_complete_of_closed {root : RepTree8}
    (h0 : getRep8 0 root = some (Five.coeff []))
    (h1 : getRep8 1 root = some (Five.coeff [a]))
    (hclosed : ∀ (idx : Nat) (u : Five.Four ℤ), getRep8 idx root = some u →
      ∀ w ∈ W22, F (evalSym (stepWord u w)) ≤ 350 → InOrbit root (stepWord u w))
    (g : Γ) (hF : F (ρSym g) ≤ 350) :
    ∃ v : Five.Four ℤ, InOrbit root v ∧ ρSym g = evalSym v := by
  classical
  have hfin : {v : Five.Four ℤ | F (evalSym v) ≤ 350}.Finite := finite_sublevel 350
  let S : Finset (Five.Four ℤ) := hfin.toFinset
  have hrank : ∀ n : ℕ, ∀ g : Γ, F (ρSym g) ≤ 350 →
      (S.filter (fun v => F (evalSym v) < F (ρSym g))).card = n →
      ∃ v : Five.Four ℤ, InOrbit root v ∧ ρSym g = evalSym v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro g hFg hcard
      by_cases hsm : F (ρSym g) ≤ 7 / 2
      · obtain ⟨o0, oa, oA, ob, oB⟩ := vSym_small_in_orbit h0 h1
        rcases small_elements g hsm with h | h | h | h | h
        · exact ⟨Five.coeff [], o0, by rw [h, ← ρSym_val_eq_eval []]; exact ρSym_one.symm⟩
        · exact ⟨Five.coeff [a], oa, by rw [h, ← ρSym_val_eq_eval [a]]; simp [val, ev, letter, ρSym_gen_a]⟩
        · exact ⟨Five.coeff [A], oA, by rw [h, ← ρSym_val_eq_eval [A]]; simp [val, ev, letter, ρSym_inv, ρSym_gen_a]⟩
        · exact ⟨Five.coeff [b], ob, by rw [h, ← ρSym_val_eq_eval [b]]; simp [val, ev, letter, ρSym_gen_b]⟩
        · exact ⟨Five.coeff [B], oB, by rw [h, ← ρSym_val_eq_eval [B]]; simp [val, ev, letter, ρSym_inv, ρSym_gen_b]⟩
      · obtain ⟨w, hw, hlt⟩ := dirichlet_descent g (lt_of_not_ge hsm)
        let g' := g * val r s w
        have hFg' : F (ρSym g') ≤ 350 := le_trans hlt.le hFg
        have hsub : S.filter (fun v => F (evalSym v) < F (ρSym g')) ⊂
            S.filter (fun v => F (evalSym v) < F (ρSym g)) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun v hv => ?_, ?_⟩
          · simp only [Finset.mem_filter] at hv ⊢
            exact ⟨hv.1, lt_trans hv.2 hlt⟩
          · intro heq
            obtain ⟨wg', hwg'⟩ := Five.represented g'
            have hvmem : Five.coeff wg' ∈ S.filter (fun v => F (evalSym v) < F (ρSym g)) := by
              rw [Finset.mem_filter, Set.Finite.mem_toFinset]
              change F (evalSym (Five.coeff wg')) ≤ 350 ∧ F (evalSym (Five.coeff wg')) < F (ρSym g)
              rw [← ρSym_val_eq_eval, hwg']
              exact ⟨hFg', hlt⟩
            rw [← heq, Finset.mem_filter, ← ρSym_val_eq_eval, hwg'] at hvmem
            exact lt_irrefl _ hvmem.2
        have hlt_card : (S.filter (fun v => F (evalSym v) < F (ρSym g'))).card < n := by
          rw [← hcard]; exact Finset.card_lt_card hsub
        obtain ⟨v, ⟨idx, u, hget, k, rfl⟩, hv_eq⟩ := ih _ hlt_card g' hFg' rfl
        have hWinv : W22.all (fun w => W22.any (fun w' => decide (Five.coeff (back w) = Five.coeff w'))) = true := by
          have h := checkW22Sym_ok; unfold checkW22Sym at h; exact (Bool.and_eq_true ..).mp h |>.1
        obtain ⟨w', hw', hcw'⟩ := List.any_eq_true.mp (List.all_eq_true.mp hWinv w hw)
        rw [decide_eq_true_eq] at hcw'
        have hρw' : ρSym (val r s w') = ρSym (val r s w)⁻¹ := by
          rw [ρSym_val_eq_eval, ← hcw', ← ρSym_val_eq_eval, val, ev_back]
        have hg_eq : ρSym g = evalSym (stepWord (vSym k u) w') := by
          rw [stepWord_evalSym, ← hv_eq, hρw', ← ρSym_mul]
          dsimp [g']; rw [mul_inv_cancel_right]
        have hWsym : W22.any (fun w'' => decide (Five.coeff (symWord k w') = Five.coeff w'')) = true := by
          have h := checkW22Sym_ok; unfold checkW22Sym at h
          have h2 := ((Bool.and_eq_true ..).mp h).2
          exact List.all_eq_true.mp (List.all_eq_true.mp h2 k (List.mem_finRange k)) w' hw'
        obtain ⟨w'', hw'', hcw''⟩ := List.any_eq_true.mp hWsym
        rw [decide_eq_true_eq] at hcw''
        have hstep_eq : vSym k (stepWord (vSym k u) w') = stepWord u w'' := by
          rw [vSym_stepWord, vSym_invol]
          apply evalSym_inj
          rw [stepWord_evalSym, stepWord_evalSym, ρSym_val_eq_eval, ρSym_val_eq_eval, hcw'']
        have hFw'' : F (evalSym (stepWord u w'')) ≤ 350 := by
          rw [← hstep_eq, F_evalSym_vSym, ← hg_eq]; exact hFg
        have horb'' : InOrbit root (stepWord u w'') := hclosed idx u hget w'' hw'' hFw''
        have horb : InOrbit root (stepWord (vSym k u) w') := by
          have := inOrbit_vSym horb'' k
          rwa [← hstep_eq, vSym_invol] at this
        exact ⟨stepWord (vSym k u) w', horb, hg_eq⟩
  exact hrank _ g hF rfl

noncomputable section Pool
open Classical

/-- Finite move pool `pool350 root ⊂ Γ \ {1}` containing every nonidentity element in the `V₄`-orbit of `root`. -/
def pool350 (root : RepTree8) : Finset Γ :=
  let allV : Finset (Five.Four ℤ) :=
    root.toList.toFinset.biUnion fun p =>
      Finset.univ.image (fun k : Fin 4 => vSym k (unpackV p))
  (allV.biUnion fun v =>
    if h : ∃ g : Γ, ρSym g = evalSym v then {Classical.choose h} else ∅).erase 1

lemma mem_pool350 {root : RepTree8} {idx : Nat}
    {u : Five.Four ℤ} (hget : getRep8 idx root = some u) (k : Fin 4)
    {g : Γ} (hne : g ≠ 1) (heq : ρSym g = evalSym (vSym k u)) :
    g ∈ pool350 root := by
  obtain ⟨p, hp, hu⟩ := mem_toList_of_getRep8 hget
  unfold pool350
  rw [Finset.mem_erase]
  refine ⟨hne, Finset.mem_biUnion.mpr ⟨vSym k u, ?_, ?_⟩⟩
  · refine Finset.mem_biUnion.mpr ⟨p, List.mem_toFinset.mpr hp, ?_⟩
    rw [← hu]
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  · have hex : ∃ g' : Γ, ρSym g' = evalSym (vSym k u) := ⟨g, heq⟩
    change g ∈ if h : ∃ g' : Γ, ρSym g' = evalSym (vSym k u) then {Classical.choose h} else ∅
    simp only [hex, ↓reduceDIte, Finset.mem_singleton]
    exact ρSym_inj (heq.trans (Classical.choose_spec hex).symm)

/-- Item 10 (`Boundary.Full M036.Faithful.model (pool350 root)`) from sharded `V₄`-orbit closure! -/
theorem full_of_closed {root : RepTree8}
    (h0 : getRep8 0 root = some (Five.coeff []))
    (h1 : getRep8 1 root = some (Five.coeff [a]))
    (hclosed : ∀ (idx : Nat) (u : Five.Four ℤ), getRep8 idx root = some u →
      ∀ w ∈ W22, F (evalSym (stepWord u w)) ≤ 350 → InOrbit root (stepWord u w)) :
    Boundary.Full M036.Faithful.model (pool350 root) := by
  intro g hne hFdiag
  have hFsym : F (ρSym g) ≤ 350 := by
    have hcond := sym_le_seven_fourths_diag g
    change F (Rep.ρ g) ≤ 200 at hFdiag
    linarith
  obtain ⟨v, ⟨_, u, hget, k, rfl⟩, heq⟩ := ball350_complete_of_closed h0 h1 hclosed g hFsym
  exact mem_pool350 hget k hne heq

end Pool
end M036.FullBase
end
