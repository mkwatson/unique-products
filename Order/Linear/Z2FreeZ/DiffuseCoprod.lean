/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Collision.Diffuse
public import Order.Depth.Inv.Proved
public import Order.HigherRank.RavelWhy
public import Order.Linear.Z2FreeZ.CoprodWord
public import Order.Linear.Z2FreeZ.Statement

/-!
# Bowditch's free-product diffuseness theorem and the thinness barrier in `SL₃(ℤ)`

Proves Theorems 10a and 10b from `Z2Z/Statement.lean`:

* `Z2Z.DiffuseCoprod.diffuse_coprod`: the binary free product `Monoid.Coprod G H` of two diffuse
  groups is diffuse (Bowditch 2000), proved by strong induction on maximal reduced-word length,
  producing an extremal point of maximal length.
* `Z2Z.DiffuseCoprod.sl3_int_z2FreeZ_thin_and_ravelFree`: `Z2FreeZ` is diffuse, has unique
  products, and has pairing depth `0`; hence every hypothetical `H ≤ SL₃(ℤ)` isomorphic to
  `ℤ² * ℤ` is diffuse, has unique products, has pairing depth `0`, is ravel-free, and has infinite
  index (via `HigherRank.Proved.sl_finiteIndex_not_diffuse`).
-/

@[expose] public section

namespace Z2Z.DiffuseCoprod

universe u v

open Finset Monoid Z2Z.CoprodWord

section WordArithmetic

variable {G H : Type u} [Group G] [Group H] [DecidableEq G] [DecidableEq H]

instance instDecidableEqBoolFamily (b : Bool) : DecidableEq (BoolFamily G H b) :=
  match b with
  | true => inferInstanceAs (DecidableEq G)
  | false => inferInstanceAs (DecidableEq H)

private lemma word_equiv_prod (w : Monoid.CoprodI.Word (BoolFamily G H)) :
    Monoid.CoprodI.Word.equiv w.prod = w :=
  Equiv.apply_symm_apply Monoid.CoprodI.Word.equiv w

private lemma word_prod_equiv (x : Monoid.CoprodI (BoolFamily G H)) :
    (Monoid.CoprodI.Word.equiv x).prod = x :=
  Equiv.symm_apply_apply Monoid.CoprodI.Word.equiv x

private lemma word_equiv_one :
    (Monoid.CoprodI.Word.equiv (1 : Monoid.CoprodI (BoolFamily G H))) =
      Monoid.CoprodI.Word.empty := by
  have := word_equiv_prod (G := G) (H := H) Monoid.CoprodI.Word.empty
  simpa [Monoid.CoprodI.Word.prod_empty] using this

/-- Length of the reduced word of an element of `Monoid.CoprodI (BoolFamily G H)`. -/
def wordLen (x : Monoid.CoprodI (BoolFamily G H)) : ℕ :=
  (Monoid.CoprodI.Word.equiv x).toList.length

/-- Multiplying a reduced word `w` on the left by `of b c` (`c ≠ 1`) when `w.fstIdx ≠ some b`
simply prepends `⟨b, c⟩`. -/
lemma toList_equiv_of_mul_of_fstIdx_ne (b : Bool) {c : BoolFamily G H b} (hc : c ≠ 1)
    (w : Monoid.CoprodI.Word (BoolFamily G H)) (hw : w.fstIdx ≠ some b) :
    (Monoid.CoprodI.Word.equiv (Monoid.CoprodI.of (i := b) c * w.prod)).toList =
      ⟨b, c⟩ :: w.toList := by
  have hcons : Monoid.CoprodI.Word.cons (i := b) c w hw hc =
      Monoid.CoprodI.Word.equiv (Monoid.CoprodI.of (i := b) c * w.prod) := by
    rw [← Monoid.CoprodI.Word.prod_cons b c w hc hw]
    exact (word_equiv_prod _).symm
  rw [← hcons]
  rfl

/-- Multiplying a reduced word `u` (nonempty, starting in `b₁`, ending in `b₂`) on the left of a
reduced word `v`: either `u` does not cancel completely (so `u * v` starts in `b₁`), or `u` cancels
completely with a prefix of `v` (so `|u * v| ≤ |v| - |u| < |v|`). -/
lemma prod_mul_fstIdx_or_len_lt :
    ∀ (l : List (Σ b : Bool, BoolFamily G H b)),
      (hne : l ≠ []) →
      (hne1 : ∀ x ∈ l, x.2 ≠ 1) →
      (hchain : l.IsChain (fun a b => a.1 ≠ b.1)) →
      ∀ (v : Monoid.CoprodI.Word (BoolFamily G H)),
        let u : Monoid.CoprodI.Word (BoolFamily G H) := ⟨l, hne1, hchain⟩
        let uv := Monoid.CoprodI.Word.equiv (u.prod * v.prod)
        uv.fstIdx = some (l.head hne).1 ∨ uv.toList.length + l.length ≤ v.toList.length := by
  intro l
  induction l with
  | nil => intro hne; exact (hne rfl).elim
  | cons hd tl ih =>
    intro _ hne1 hchain v
    rcases hd with ⟨b, c⟩
    have hc : c ≠ 1 := hne1 ⟨b, c⟩ (by simp)
    cases tl with
    | nil =>
      -- `u` is a single letter `⟨b, c⟩`
      dsimp only
      let u : Monoid.CoprodI.Word (BoolFamily G H) := ⟨[⟨b, c⟩], hne1, hchain⟩
      have hu_prod : u.prod = Monoid.CoprodI.of (i := b) c := by
        simp [u, Monoid.CoprodI.Word.prod]
      rw [hu_prod]
      cases hv : v.toList with
      | nil =>
        left
        have hv_eq : v = Monoid.CoprodI.Word.empty := Monoid.CoprodI.Word.ext hv
        rw [hv_eq, Monoid.CoprodI.Word.prod_empty, mul_one]
        have heq : Monoid.CoprodI.Word.equiv (Monoid.CoprodI.of (i := b) c) = u := by
          rw [← hu_prod, word_equiv_prod]
        simp [heq, u, Monoid.CoprodI.Word.fstIdx]
      | cons vhd vtl =>
        rcases vhd with ⟨vb, vc⟩
        have hvc : vc ≠ 1 := v.ne_one ⟨vb, vc⟩ (by simp [hv])
        have hv_chain : (⟨vb, vc⟩ :: vtl).IsChain (fun a b => a.1 ≠ b.1) := hv ▸ v.chain_ne
        let vtail : Monoid.CoprodI.Word (BoolFamily G H) :=
          ⟨vtl, fun x hx => v.ne_one x (by simp [hv, hx]), (List.isChain_cons.mp hv_chain).2⟩
        have hvtail_fst : vtail.fstIdx ≠ some vb := by
          cases hvtl : vtl with
          | nil => simp [vtail, Monoid.CoprodI.Word.fstIdx, hvtl]
          | cons a as =>
            have hrel := (List.isChain_cons.mp hv_chain).1 a (by simp [hvtl])
            simp [vtail, Monoid.CoprodI.Word.fstIdx, hvtl, Ne.symm hrel]
        have hv_eq : v = Monoid.CoprodI.Word.cons (i := vb) vc vtail hvtail_fst hvc :=
          Monoid.CoprodI.Word.ext hv
        by_cases hbe : vb = b
        · subst hbe
          rw [hv_eq, Monoid.CoprodI.Word.prod_cons, ← mul_assoc, ← map_mul]
          by_cases hmul : c * vc = 1
          · right
            rw [hmul, map_one, one_mul, word_equiv_prod]
            simp [vtail]
          · left
            have hlist := toList_equiv_of_mul_of_fstIdx_ne vb hmul vtail hvtail_fst
            rw [Monoid.CoprodI.Word.fstIdx, hlist]; rfl
        · left
          have hvfst : v.fstIdx ≠ some b := by
            simp [Monoid.CoprodI.Word.fstIdx, hv, hbe]
          have hlist := toList_equiv_of_mul_of_fstIdx_ne b hc v hvfst
          simp [Monoid.CoprodI.Word.fstIdx, hlist]
    | cons hd2 tl2 =>
      -- `u = ⟨b, c⟩ :: (hd2 :: tl2)` with `b ≠ hd2.1`
      have hne_tl : hd2 :: tl2 ≠ [] := List.cons_ne_nil _ _
      have hne1_tl : ∀ x ∈ hd2 :: tl2, x.2 ≠ 1 := fun x hx => hne1 x (List.mem_cons_of_mem _ hx)
      have hchain_tl : (hd2 :: tl2).IsChain (fun a b => a.1 ≠ b.1) :=
        (List.isChain_cons.mp hchain).2
      have hb_ne : b ≠ hd2.1 := (List.isChain_cons.mp hchain).1 hd2 (by simp)
      let u_tl : Monoid.CoprodI.Word (BoolFamily G H) := ⟨hd2 :: tl2, hne1_tl, hchain_tl⟩
      let u : Monoid.CoprodI.Word (BoolFamily G H) := ⟨⟨b, c⟩ :: hd2 :: tl2, hne1, hchain⟩
      have hu_prod : u.prod = Monoid.CoprodI.of (i := b) c * u_tl.prod := by
        simp [u, u_tl, Monoid.CoprodI.Word.prod]
      dsimp only
      change (Monoid.CoprodI.Word.equiv (u.prod * v.prod)).fstIdx = some b ∨
        (Monoid.CoprodI.Word.equiv (u.prod * v.prod)).toList.length +
          (⟨b, c⟩ :: hd2 :: tl2).length ≤ v.toList.length
      rw [hu_prod, mul_assoc]
      set w := Monoid.CoprodI.Word.equiv (u_tl.prod * v.prod) with hw_def
      have hw_prod : w.prod = u_tl.prod * v.prod := word_prod_equiv _
      rw [← hw_prod]
      rcases ih hne_tl hne1_tl hchain_tl v with hfst | hlen
      · -- `w` starts in `hd2.1 ≠ b`, so prepending `⟨b, c⟩` gives NO cancellation!
        left
        have hwfst : w.fstIdx ≠ some b := by
          rw [hfst]
          simp [Ne.symm hb_ne]
        have hlist := toList_equiv_of_mul_of_fstIdx_ne b hc w hwfst
        simp [Monoid.CoprodI.Word.fstIdx, hlist]
      · -- `w.toList.length + (hd2 :: tl2).length ≤ v.toList.length`
        -- Now multiply `w` on the left by `of b c`:
        cases hw : w.toList with
        | nil =>
          left
          have hw_eq : w = Monoid.CoprodI.Word.empty := Monoid.CoprodI.Word.ext hw
          rw [hw_eq, Monoid.CoprodI.Word.prod_empty, mul_one]
          let u1 : Monoid.CoprodI.Word (BoolFamily G H) :=
            ⟨[⟨b, c⟩], fun x hx => by simp at hx; subst hx; exact hc, List.isChain_singleton _⟩
          have heq : Monoid.CoprodI.Word.equiv (Monoid.CoprodI.of (i := b) c) = u1 := by
            have : Monoid.CoprodI.of (i := b) c = u1.prod := by simp [u1, Monoid.CoprodI.Word.prod]
            rw [this, word_equiv_prod]
          simp [heq, u1, Monoid.CoprodI.Word.fstIdx]
        | cons whd wtl =>
          rcases whd with ⟨wb, wc⟩
          have hwc : wc ≠ 1 := w.ne_one ⟨wb, wc⟩ (by simp [hw])
          have hw_chain : (⟨wb, wc⟩ :: wtl).IsChain (fun a b => a.1 ≠ b.1) := hw ▸ w.chain_ne
          let wtail : Monoid.CoprodI.Word (BoolFamily G H) :=
            ⟨wtl, fun x hx => w.ne_one x (by simp [hw, hx]), (List.isChain_cons.mp hw_chain).2⟩
          have hwtail_fst : wtail.fstIdx ≠ some wb := by
            cases hwtl : wtl with
            | nil => simp [wtail, Monoid.CoprodI.Word.fstIdx, hwtl]
            | cons a as =>
              have hrel := (List.isChain_cons.mp hw_chain).1 a (by simp [hwtl])
              simp [wtail, Monoid.CoprodI.Word.fstIdx, hwtl, Ne.symm hrel]
          have hw_eq : w = Monoid.CoprodI.Word.cons (i := wb) wc wtail hwtail_fst hwc :=
            Monoid.CoprodI.Word.ext hw
          by_cases hbe : wb = b
          · subst hbe
            rw [hw_eq, Monoid.CoprodI.Word.prod_cons, ← mul_assoc, ← map_mul]
            by_cases hmul : c * wc = 1
            · right
              rw [hmul, map_one, one_mul, word_equiv_prod]
              simp only [wtail, List.length_cons] at hlen ⊢
              rw [hw, List.length_cons] at hlen
              omega
            · left
              have hlist := toList_equiv_of_mul_of_fstIdx_ne wb hmul wtail hwtail_fst
              rw [Monoid.CoprodI.Word.fstIdx, hlist]; rfl
          · left
            have hwfst : w.fstIdx ≠ some b := by
              simp [Monoid.CoprodI.Word.fstIdx, hw, hbe]
            have hlist := toList_equiv_of_mul_of_fstIdx_ne b hc w hwfst
            simp [Monoid.CoprodI.Word.fstIdx, hlist]

/-- If `g` has reduced word of length `≥ 2`, `a = (of b c₀) * t₀` with `t₀.fstIdx ≠ some b`
(so `|a| = |t₀| + 1`), and `|g * a| ≤ |a|`, then the last letter of `g` must be `⟨b, c₀⁻¹⟩`. -/
lemma last_letter_of_mul_len_le
    {g : Monoid.CoprodI.Word (BoolFamily G H)} (hg2 : 2 ≤ g.toList.length)
    (b : Bool) {c₀ : BoolFamily G H b} (hc₀ : c₀ ≠ 1)
    {t₀ : Monoid.CoprodI.Word (BoolFamily G H)} (ht₀ : t₀.fstIdx ≠ some b)
    (hle : (Monoid.CoprodI.Word.equiv
      (g.prod * (Monoid.CoprodI.of (i := b) c₀ * t₀.prod))).toList.length ≤
      t₀.toList.length + 1) :
    g.toList.getLast (by intro h; simp [h] at hg2) = ⟨b, c₀⁻¹⟩ := by
  have hgne : g.toList ≠ [] := by intro h; simp [h] at hg2
  set init := g.toList.dropLast
  set lst := g.toList.getLast hgne
  have hsplit : init ++ [lst] = g.toList := List.dropLast_append_getLast hgne
  have hinit_ne : init ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hsplit
    rw [hnil] at hlen
    simp at hlen
    omega
  have hchain_split : (init ++ [lst]).IsChain (fun a b => a.1 ≠ b.1) := hsplit.symm ▸ g.chain_ne
  have hchain_init : init.IsChain (fun a b => a.1 ≠ b.1) :=
    (List.isChain_append.mp hchain_split).1
  have hne1_init : ∀ x ∈ init, x.2 ≠ 1 := fun x hx =>
    g.ne_one x (hsplit ▸ List.mem_append_left _ hx)
  let g_init : Monoid.CoprodI.Word (BoolFamily G H) := ⟨init, hne1_init, hchain_init⟩
  have hlast_init_ne : (init.getLast hinit_ne).1 ≠ lst.1 := by
    exact (List.isChain_append.mp hchain_split).2.2 (init.getLast hinit_ne)
      (by simp [List.getLast?_eq_some_getLast hinit_ne]) lst (by simp)
  rcases hlst : lst with ⟨bl, cl⟩
  have hcl : cl ≠ 1 := g.ne_one ⟨bl, cl⟩ (hsplit ▸ hlst ▸ List.mem_append_right _ (by simp))
  have hg_prod : g.prod = g_init.prod * Monoid.CoprodI.of (i := bl) cl := by
    simp only [g_init, Monoid.CoprodI.Word.prod]
    rw [← hsplit, hlst, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
  have ha_cons : Monoid.CoprodI.of (i := b) c₀ * t₀.prod =
      (Monoid.CoprodI.Word.cons (i := b) c₀ t₀ ht₀ hc₀).prod := by
    rw [Monoid.CoprodI.Word.prod_cons]
  -- Case 1: `bl ≠ b`, then `g.toList ++ (⟨b, c₀⟩ :: t₀.toList)` is ALREADY reduced!
  by_cases hbl : bl = b
  · subst hbl
    -- Now `bl = b`. Suppose `cl * c₀ ≠ 1`. Then `init ++ (⟨b, cl * c₀⟩ :: t₀.toList)` is reduced!
    by_cases hmul : cl * c₀ = 1
    · have hcl_eq : cl = c₀⁻¹ := eq_inv_of_mul_eq_one_left hmul
      subst hcl_eq
      rfl
    · exfalso
      let l_comb : List (Σ x : Bool, BoolFamily G H x) :=
        init ++ (⟨bl, cl * c₀⟩ :: t₀.toList)
      have hl_ne1 : ∀ x ∈ l_comb, x.2 ≠ 1 := by
        intro x hx
        simp only [l_comb, List.mem_append, List.mem_cons] at hx
        rcases hx with hx | rfl | hx
        · exact hne1_init x hx
        · exact hmul
        · exact t₀.ne_one x hx
      have hl_chain : l_comb.IsChain (fun a b => a.1 ≠ b.1) := by
        have htail_chain : (⟨bl, cl * c₀⟩ :: t₀.toList).IsChain (fun a b => a.1 ≠ b.1) := by
          refine List.isChain_cons.mpr ⟨?_, t₀.chain_ne⟩
          intro y hy
          cases htlist : t₀.toList with
          | nil => simp [htlist] at hy
          | cons a as =>
            rw [htlist] at hy
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
            subst hy
            intro heq
            apply ht₀
            simp [Monoid.CoprodI.Word.fstIdx, htlist, heq.symm]
        rw [List.isChain_append]
        refine ⟨hchain_init, htail_chain, ?_⟩
        intro x hx y hy
        rw [List.getLast?_eq_some_getLast hinit_ne] at hx
        simp only [Option.mem_def, Option.some.injEq] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hx hy
        simpa [hlst] using hlast_init_ne
      let w_comb : Monoid.CoprodI.Word (BoolFamily G H) := ⟨l_comb, hl_ne1, hl_chain⟩
      have hw_prod : w_comb.prod = g.prod * (Monoid.CoprodI.of (i := bl) c₀ * t₀.prod) := by
        rw [hg_prod, mul_assoc, ← mul_assoc (Monoid.CoprodI.of (i := bl) cl), ← map_mul]
        simp [w_comb, l_comb, g_init, Monoid.CoprodI.Word.prod, mul_assoc]
      rw [← hw_prod, word_equiv_prod] at hle
      have hlen_init : init.length ≥ 1 := List.length_pos_of_ne_nil hinit_ne
      simp only [w_comb, l_comb, List.length_append, List.length_cons] at hle
      omega
  · exfalso
    let l_comb : List (Σ x : Bool, BoolFamily G H x) :=
      g.toList ++ (⟨b, c₀⟩ :: t₀.toList)
    have hl_ne1 : ∀ x ∈ l_comb, x.2 ≠ 1 := by
      intro x hx
      simp only [l_comb, List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact g.ne_one x hx
      · exact hc₀
      · exact t₀.ne_one x hx
    have hl_chain : l_comb.IsChain (fun a b => a.1 ≠ b.1) := by
      have htail_chain : (⟨b, c₀⟩ :: t₀.toList).IsChain (fun a b => a.1 ≠ b.1) :=
        (Monoid.CoprodI.Word.cons (i := b) c₀ t₀ ht₀ hc₀).chain_ne
      rw [List.isChain_append]
      refine ⟨g.chain_ne, htail_chain, ?_⟩
      intro x hx y hy
      rw [List.getLast?_eq_some_getLast hgne] at hx
      simp only [Option.mem_def, Option.some.injEq] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hx hy
      simpa [lst, hlst] using hbl
    let w_comb : Monoid.CoprodI.Word (BoolFamily G H) := ⟨l_comb, hl_ne1, hl_chain⟩
    have hw_prod : w_comb.prod = g.prod * (Monoid.CoprodI.of (i := b) c₀ * t₀.prod) := by
      simp [w_comb, l_comb, Monoid.CoprodI.Word.prod, mul_assoc]
    rw [← hw_prod, word_equiv_prod] at hle
    simp only [w_comb, l_comb, List.length_append, List.length_cons] at hle
    omega

/-- The inverse of a reduced word `w` has the reversed list with inverted letters. -/
def wordInv (w : Monoid.CoprodI.Word (BoolFamily G H)) :
    Monoid.CoprodI.Word (BoolFamily G H) where
  toList := w.toList.reverse.map (fun x => ⟨x.1, x.2⁻¹⟩)
  ne_one := by
    intro x hx
    simp only [List.mem_map, List.mem_reverse] at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact inv_ne_one.mpr (w.ne_one y hy)
  chain_ne := by
    have hrev : w.toList.reverse.IsChain (fun a b => a.1 ≠ b.1) := by
      rw [List.isChain_reverse]
      exact w.chain_ne.imp (fun _ _ h => h.symm)
    rw [List.isChain_map]
    exact hrev

omit [DecidableEq G] [DecidableEq H] in
lemma wordInv_prod (w : Monoid.CoprodI.Word (BoolFamily G H)) :
    (wordInv w).prod = w.prod⁻¹ := by
  have h : ∀ l : List (Σ b : Bool, BoolFamily G H b),
      ((l.reverse.map fun x => ⟨x.1, x.2⁻¹⟩ : List (Σ b : Bool, BoolFamily G H b)).map
        fun x => Monoid.CoprodI.of (i := x.1) x.2).prod =
      (l.map fun x => Monoid.CoprodI.of (i := x.1) x.2).prod⁻¹ := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev, ih, map_inv]
  exact h w.toList

end WordArithmetic

/-! ### Bowditch's theorem on `Monoid.CoprodI (BoolFamily G H)` -/

section Bowditch

variable {G H : Type u} [Group G] [Group H] [DecidableEq G] [DecidableEq H]
  [Collision.Diffuse G] [Collision.Diffuse H]

private instance instDiffuseBoolFamily : ∀ b : Bool, Collision.Diffuse (BoolFamily G H b)
  | true => inferInstanceAs (Collision.Diffuse G)
  | false => inferInstanceAs (Collision.Diffuse H)

/-- Strong Bowditch lemma: every nonempty finite subset `A ⊆ Monoid.CoprodI (BoolFamily G H)`
contains an extremal point of maximal reduced-word length. -/
theorem exists_isExtremal_maxLen :
    ∀ k : ℕ, ∀ A : Finset (Monoid.CoprodI (BoolFamily G H)),
      A.Nonempty →
      (∀ x ∈ A, wordLen x ≤ k) →
      (∃ x ∈ A, wordLen x = k) →
      ∃ a ∈ A, Collision.IsExtremal A a ∧ wordLen a = k := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A hAne hle hex
    cases k with
    | zero =>
      obtain ⟨x, hxA, hx0⟩ := hex
      have hx1 : x = 1 := by
        have hlen0 : (Monoid.CoprodI.Word.equiv x).toList = [] := List.eq_nil_of_length_eq_zero hx0
        have hw : Monoid.CoprodI.Word.equiv x = Monoid.CoprodI.Word.empty :=
          Monoid.CoprodI.Word.ext hlen0
        have := congrArg Monoid.CoprodI.Word.prod hw
        simpa [word_prod_equiv, Monoid.CoprodI.Word.prod_empty] using this
      have hA_sub : A = {1} := by
        ext y
        simp only [mem_singleton]
        constructor
        · intro hy
          have hly : (Monoid.CoprodI.Word.equiv y).toList = [] :=
            List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hle y hy))
          have hw : Monoid.CoprodI.Word.equiv y = Monoid.CoprodI.Word.empty :=
            Monoid.CoprodI.Word.ext hly
          have := congrArg Monoid.CoprodI.Word.prod hw
          simpa [word_prod_equiv, Monoid.CoprodI.Word.prod_empty] using this
        · rintro rfl; exact hx1 ▸ hxA
      subst hA_sub
      exact ⟨1, mem_singleton_self 1, Collision.isExtremal_singleton.mpr rfl, by
        simp [wordLen, word_equiv_one, Monoid.CoprodI.Word.empty]⟩
    | succ k' =>
      -- Pick a maximal-length word `x_max ∈ A` to determine the leading factor `b : Bool`.
      obtain ⟨x_max, hx_maxA, hx_max_len⟩ := hex
      have hx_ne : (Monoid.CoprodI.Word.equiv x_max).toList ≠ [] := by
        intro hnil; simp [wordLen, hnil] at hx_max_len
      set b : Bool := ((Monoid.CoprodI.Word.equiv x_max).toList.head hx_ne).1
      -- Collect all leading letters in factor `b` among max-length elements of `A`, together with `1`.
      let firstLetter (x : Monoid.CoprodI (BoolFamily G H)) : BoolFamily G H b :=
        match (Monoid.CoprodI.Word.equiv x).toList with
        | Sigma.mk b' c :: _ => if h : b' = b then h ▸ c else 1
        | [] => 1
      let Amax : Finset (Monoid.CoprodI (BoolFamily G H)) :=
        A.filter (fun x => wordLen x = k' + 1)
      let C : Finset (BoolFamily G H b) := insert (1 : BoolFamily G H b) (Amax.image firstLetter)
      have h1C : (1 : BoolFamily G H b) ∈ C := mem_insert_self _ _
      have hxmax_Amax : x_max ∈ Amax := mem_filter.mpr ⟨hx_maxA, hx_max_len⟩
      have hxmax_first_ne : firstLetter x_max ≠ 1 := by
        rcases hlist : (Monoid.CoprodI.Word.equiv x_max).toList with _ | ⟨⟨b', c⟩, tl⟩
        · exact (hx_ne hlist).elim
        · have hb' : b' = b := by simp [b, hlist]
          subst hb'
          have hc : c ≠ 1 := (Monoid.CoprodI.Word.equiv x_max).ne_one ⟨b, c⟩ (by simp [hlist])
          simpa [firstLetter, hlist] using hc
      have hC_card : 2 ≤ C.card := by
        have hmem : firstLetter x_max ∈ C :=
          mem_insert_of_mem (mem_image.mpr ⟨x_max, hxmax_Amax, rfl⟩)
        exact one_lt_card.mpr ⟨firstLetter x_max, hmem, 1, h1C, hxmax_first_ne⟩
      -- By Bowditch's 2-extremal-points theorem (`Collision.Diffuse.exists_two_isExtremal`),
      -- `C` has an extremal point `c₀ ≠ 1`.
      obtain ⟨c₁, hc₁C, c₂, hc₂C, hc12, hc₁ext, hc₂ext⟩ :=
        Collision.Diffuse.exists_two_isExtremal hC_card
      obtain ⟨c₀, hc₀C, hc₀_ne1, hc₀ext⟩ :
          ∃ c₀ ∈ C, c₀ ≠ 1 ∧ Collision.IsExtremal C c₀ := by
        by_cases h1 : c₁ = 1
        · exact ⟨c₂, hc₂C, fun h2 => hc12 (h1.trans h2.symm), hc₂ext⟩
        · exact ⟨c₁, hc₁C, h1, hc₁ext⟩
      -- Build the slice `T` at `c₀`: all `t` with `(of b c₀) * t ∈ A` and either `|t| < k'` or
      -- (`|t| = k'` and `t.fstIdx ≠ some b`).
      let g₀ : Monoid.CoprodI (BoolFamily G H) := Monoid.CoprodI.of (i := b) c₀
      let T : Finset (Monoid.CoprodI (BoolFamily G H)) :=
        (A.image (fun x => g₀⁻¹ * x)).filter (fun t =>
          wordLen t < k' ∨ (wordLen t = k' ∧ (Monoid.CoprodI.Word.equiv t).fstIdx ≠ some b))
      -- Show `T` has an element of length `k'`.
      have hT_ex : ∃ t ∈ T, wordLen t = k' := by
        have hc₀_img : c₀ ∈ Amax.image firstLetter :=
          (mem_insert.mp hc₀C).resolve_left hc₀_ne1
        obtain ⟨x, hxAmax, hfx⟩ := mem_image.mp hc₀_img
        obtain ⟨hxA, hxlen⟩ := mem_filter.mp hxAmax
        rcases hlist : (Monoid.CoprodI.Word.equiv x).toList with _ | ⟨⟨b', c⟩, tl⟩
        · simp [wordLen, hlist] at hxlen
        · have hb' : b' = b := by
            by_contra hne
            simp [firstLetter, hlist, hne] at hfx
            exact hc₀_ne1 hfx.symm
          subst hb'
          have hc_eq : c = c₀ := by
            simpa [firstLetter, hlist] using hfx
          have hc_ne1 : c ≠ 1 := by rw [hc_eq]; exact hc₀_ne1
          have hchain_x : (⟨b, c⟩ :: tl).IsChain (fun a b => a.1 ≠ b.1) :=
            hlist ▸ (Monoid.CoprodI.Word.equiv x).chain_ne
          let tword : Monoid.CoprodI.Word (BoolFamily G H) :=
            ⟨tl, fun y hy => (Monoid.CoprodI.Word.equiv x).ne_one y (by simp [hlist, hy]),
              (List.isChain_cons.mp hchain_x).2⟩
          have htword_fst : tword.fstIdx ≠ some b := by
            cases htl : tl with
            | nil => simp [tword, Monoid.CoprodI.Word.fstIdx, htl]
            | cons y ys =>
              have hrel : b ≠ y.1 := (List.isChain_cons.mp hchain_x).1 y (by simp [htl])
              simp [tword, Monoid.CoprodI.Word.fstIdx, htl, Ne.symm hrel]
          have hx_eq : x = g₀ * tword.prod := by
            have h1 : Monoid.CoprodI.Word.equiv x =
                Monoid.CoprodI.Word.cons (i := b) c tword htword_fst hc_ne1 :=
              Monoid.CoprodI.Word.ext hlist
            have h2 := congrArg Monoid.CoprodI.Word.prod h1
            rw [word_prod_equiv, Monoid.CoprodI.Word.prod_cons, hc_eq] at h2
            exact h2
          refine ⟨tword.prod, ?_, ?_⟩
          · rw [mem_filter]
            refine ⟨mem_image.mpr ⟨x, hxA, by rw [hx_eq, inv_mul_cancel_left]⟩, Or.inr ⟨?_, ?_⟩⟩
            · simp only [wordLen, word_equiv_prod, tword]
              simp only [wordLen, hlist, List.length_cons] at hxlen
              omega
            · simpa [word_equiv_prod] using htword_fst
          · simp only [wordLen, word_equiv_prod, tword]
            simp only [wordLen, hlist, List.length_cons] at hxlen
            omega
      have ⟨t_ex, ht_exT, _⟩ := hT_ex
      have hT_ne : T.Nonempty := ⟨t_ex, ht_exT⟩
      have hT_le : ∀ t ∈ T, wordLen t ≤ k' := by
        intro t ht
        rcases (mem_filter.mp ht).2 with hlt | ⟨heq, _⟩
        · omega
        · omega
      -- Apply induction hypothesis to `T` (at length `k' < k' + 1`).
      obtain ⟨t₀, ht₀T, ht₀ext, ht₀len⟩ := ih k' (Nat.lt_succ_self k') T hT_ne hT_le hT_ex
      have ht₀_cond := (mem_filter.mp ht₀T).2
      have ht₀_fst : (Monoid.CoprodI.Word.equiv t₀).fstIdx ≠ some b := by
        rcases ht₀_cond with hlt | ⟨_, hfst⟩
        · omega
        · exact hfst
      have ht₀A : g₀ * t₀ ∈ A := by
        obtain ⟨x, hxA, hx_eq⟩ := mem_image.mp (mem_filter.mp ht₀T).1
        rw [← hx_eq, mul_inv_cancel_left]
        exact hxA
      set a := g₀ * t₀
      set wt₀ := Monoid.CoprodI.Word.equiv t₀
      have hwt₀_prod : wt₀.prod = t₀ := word_prod_equiv t₀
      have ha_list : (Monoid.CoprodI.Word.equiv a).toList = ⟨b, c₀⟩ :: wt₀.toList := by
        simpa [a, g₀, hwt₀_prod] using
          toList_equiv_of_mul_of_fstIdx_ne b hc₀_ne1 wt₀ ht₀_fst
      have ha_len : wordLen a = k' + 1 := by
        simp [wordLen, ha_list]
        exact ht₀len
      refine ⟨a, ht₀A, ?_, ha_len⟩
      rw [Collision.isExtremal_iff]
      refine ⟨ht₀A, fun g hga hgia => ?_⟩
      by_contra hg1
      set wg := Monoid.CoprodI.Word.equiv g
      have hwg_prod : wg.prod = g := word_prod_equiv g
      have hwg_ne : wg.toList ≠ [] := by
        intro hnil
        apply hg1
        have hw : wg = Monoid.CoprodI.Word.empty := Monoid.CoprodI.Word.ext hnil
        have := congrArg Monoid.CoprodI.Word.prod hw
        simpa [hwg_prod, Monoid.CoprodI.Word.prod_empty] using this
      -- Split on `|wg| = 1` vs `|wg| ≥ 2`.
      by_cases hlen1 : wg.toList.length = 1
      · -- Case 1: `g` is a single letter `of b' u`
        rcases hgl : wg.toList with _ | ⟨⟨b', u⟩, tl⟩
        · exact hwg_ne hgl
        · have htl_nil : tl = [] := by
            rw [hgl, List.length_cons] at hlen1
            exact List.eq_nil_of_length_eq_zero (by omega)
          subst htl_nil
          have hu_ne1 : u ≠ 1 := wg.ne_one ⟨b', u⟩ (by simp [hgl])
          have hg_eq : g = Monoid.CoprodI.of (i := b') u := by
            rw [← hwg_prod]
            simp [Monoid.CoprodI.Word.prod, hgl]
          have hga_len_le : wordLen (g * a) ≤ k' + 1 := hle _ hga
          have hgia_len_le : wordLen (g⁻¹ * a) ≤ k' + 1 := hle _ hgia
          by_cases hbb : b' = b
          · subst hbb
            -- `g = of b u`, so `g * a = of b (u * c₀) * t₀` and `g⁻¹ * a = of b (u⁻¹ * c₀) * t₀`
            have huc₀ : u * c₀ ∈ C := by
              by_cases h1 : u * c₀ = 1
              · rw [h1]; exact h1C
              · have hga_eq : g * a = Monoid.CoprodI.of (i := b) (u * c₀) * wt₀.prod := by
                  rw [hg_eq, hwt₀_prod]
                  simp [a, g₀, mul_assoc, map_mul]
                have hga_list : (Monoid.CoprodI.Word.equiv (g * a)).toList =
                    ⟨b, u * c₀⟩ :: wt₀.toList := by
                  rw [hga_eq]
                  exact toList_equiv_of_mul_of_fstIdx_ne b h1 wt₀ ht₀_fst
                have hga_Amax : g * a ∈ Amax := by
                  rw [mem_filter]
                  refine ⟨hga, ?_⟩
                  simp [wordLen, hga_list]
                  exact ht₀len
                have hfl : firstLetter (g * a) = u * c₀ := by
                  simp [firstLetter, hga_list]
                exact mem_insert_of_mem (mem_image.mpr ⟨g * a, hga_Amax, hfl⟩)
            have huic₀ : u⁻¹ * c₀ ∈ C := by
              by_cases h1 : u⁻¹ * c₀ = 1
              · rw [h1]; exact h1C
              · have hgia_eq : g⁻¹ * a = Monoid.CoprodI.of (i := b) (u⁻¹ * c₀) * wt₀.prod := by
                  rw [hg_eq, hwt₀_prod, map_mul]
                  simp [a, g₀, mul_assoc]
                have hgia_list : (Monoid.CoprodI.Word.equiv (g⁻¹ * a)).toList =
                    ⟨b, u⁻¹ * c₀⟩ :: wt₀.toList := by
                  rw [hgia_eq]
                  exact toList_equiv_of_mul_of_fstIdx_ne b h1 wt₀ ht₀_fst
                have hgia_Amax : g⁻¹ * a ∈ Amax := by
                  rw [mem_filter]
                  refine ⟨hgia, ?_⟩
                  simp [wordLen, hgia_list]
                  exact ht₀len
                have hfl : firstLetter (g⁻¹ * a) = u⁻¹ * c₀ := by
                  simp [firstLetter, hgia_list]
                exact mem_insert_of_mem (mem_image.mpr ⟨g⁻¹ * a, hgia_Amax, hfl⟩)
            exact hu_ne1 (hc₀ext.eq_one_of_mul_mem huc₀ huic₀)
          · -- `b' ≠ b`: `g * a` has length `k' + 2 > k' + 1`, contradiction!
            have ha_fst : (Monoid.CoprodI.Word.equiv a).fstIdx ≠ some b' := by
              simp [Monoid.CoprodI.Word.fstIdx, ha_list, Ne.symm hbb]
            have hga_list : (Monoid.CoprodI.Word.equiv (g * a)).toList =
                ⟨b', u⟩ :: (Monoid.CoprodI.Word.equiv a).toList := by
              have ha_prod : (Monoid.CoprodI.Word.equiv a).prod = a :=
                word_prod_equiv a
              simpa [hg_eq, ha_prod] using
                toList_equiv_of_mul_of_fstIdx_ne b' hu_ne1 (Monoid.CoprodI.Word.equiv a) ha_fst
            have hga_len : wordLen (g * a) = k' + 2 := by
              simp [wordLen, hga_list, ha_list]
              exact ht₀len
            omega
      · -- Case 2: `|wg| ≥ 2`
        have hlen2 : 2 ≤ wg.toList.length := by
          have hpos : 1 ≤ wg.toList.length := List.length_pos_of_ne_nil hwg_ne
          omega
        -- Both the last letter of `wg` and the last letter of `wordInv wg` must be `⟨b, c₀⁻¹⟩`.
        have hga_le : (Monoid.CoprodI.Word.equiv
            (wg.prod * (Monoid.CoprodI.of (i := b) c₀ * wt₀.prod))).toList.length ≤
            wt₀.toList.length + 1 := by
          rw [hwg_prod, hwt₀_prod]
          have h1 := hle (g * a) hga
          have h2 : wt₀.toList.length = k' := ht₀len
          simpa [wordLen, a, g₀, h2] using h1
        have hlast_g : wg.toList.getLast hwg_ne = ⟨b, c₀⁻¹⟩ :=
          last_letter_of_mul_len_le hlen2 b hc₀_ne1 ht₀_fst hga_le
        have hwinv_len : (wordInv wg).toList.length = wg.toList.length := by
          simp [wordInv]
        have hwinv_ne : (wordInv wg).toList ≠ [] := by
          intro hnil; simp [hnil] at hwinv_len; exact hwg_ne (List.eq_nil_of_length_eq_zero hwinv_len.symm)
        have hgia_le : (Monoid.CoprodI.Word.equiv
            ((wordInv wg).prod * (Monoid.CoprodI.of (i := b) c₀ * wt₀.prod))).toList.length ≤
            wt₀.toList.length + 1 := by
          rw [wordInv_prod, hwg_prod, hwt₀_prod]
          have h1 := hle (g⁻¹ * a) hgia
          have h2 : wt₀.toList.length = k' := ht₀len
          simpa [wordLen, a, g₀, h2] using h1
        have hlast_gi : (wordInv wg).toList.getLast hwinv_ne = ⟨b, c₀⁻¹⟩ :=
          last_letter_of_mul_len_le (hwinv_len ▸ hlen2) b hc₀_ne1 ht₀_fst hgia_le
        -- Deduce that the first letter of `wg` is `⟨b, c₀⟩`!
        have hfirst_g : wg.toList.head hwg_ne = ⟨b, c₀⟩ := by
          have h1 : (wordInv wg).toList.getLast hwinv_ne =
              ⟨(wg.toList.head hwg_ne).1, (wg.toList.head hwg_ne).2⁻¹⟩ := by
            simp [wordInv, List.getLast_reverse]
          rw [h1] at hlast_gi
          rcases hhd : wg.toList.head hwg_ne with ⟨b1, c1⟩
          rw [hhd] at hlast_gi
          simp only [Sigma.mk.injEq] at hlast_gi
          rcases hlast_gi with ⟨rfl, hheq⟩
          have hc1 : c1⁻¹ = c₀⁻¹ := eq_of_heq hheq
          have hc1' : c1 = c₀ := inv_injective hc1
          subst hc1'
          rfl
        -- Strip both endpoints: `wg.toList = ⟨b, c₀⟩ :: mid ++ [⟨b, c₀⁻¹⟩]` with `mid ≠ []`!
        cases hgl : wg.toList with
        | nil => exact (hwg_ne hgl).elim
        | cons hd tl =>
          have hhd : hd = ⟨b, c₀⟩ := by simpa [hgl] using hfirst_g
          subst hhd
          have htl_ne : tl ≠ [] := by
            intro hnil; simp [hgl, hnil] at hlen2
          set mid := tl.dropLast
          have htl_last : tl.getLast htl_ne = ⟨b, c₀⁻¹⟩ := by
            simpa [hgl, List.getLast_cons htl_ne] using hlast_g
          have htl_split : mid ++ [⟨b, c₀⁻¹⟩] = tl := by
            rw [← htl_last]
            exact List.dropLast_append_getLast htl_ne
          have hchain_g : (⟨b, c₀⟩ :: (mid ++ [⟨b, c₀⁻¹⟩])).IsChain (fun a b => a.1 ≠ b.1) := by
            rw [htl_split, ← hgl]; exact wg.chain_ne
          have hmid_ne : mid ≠ [] := by
            intro hnil
            rw [hnil, List.nil_append] at hchain_g
            have := (List.isChain_cons.mp hchain_g).1 ⟨b, c₀⁻¹⟩ (by simp)
            exact this rfl
          have hmid_ne1 : ∀ x ∈ mid, x.2 ≠ 1 := fun x hx =>
            wg.ne_one x (by rw [hgl, ← htl_split]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hx))
          have hchain_tl :
              (mid ++ ([⟨b, c₀⁻¹⟩] : List (Σ x : Bool, BoolFamily G H x))).IsChain
                (fun a b => a.1 ≠ b.1) :=
            (List.isChain_cons.mp hchain_g).2
          have hmid_chain : mid.IsChain (fun a b => a.1 ≠ b.1) :=
            (List.isChain_append.mp hchain_tl).1
          let wmid : Monoid.CoprodI.Word (BoolFamily G H) := ⟨mid, hmid_ne1, hmid_chain⟩
          have hmid_head_ne : (mid.head hmid_ne).1 ≠ b := by
            have hmem : mid.head hmid_ne ∈
                (mid ++ ([⟨b, c₀⁻¹⟩] : List (Σ x : Bool, BoolFamily G H x))).head? := by
              rw [List.head?_append_of_ne_nil _ hmid_ne, List.head?_eq_some_head hmid_ne]
              rfl
            exact ((List.isChain_cons.mp hchain_g).1 (mid.head hmid_ne) hmem).symm
          have hmid_last_ne : (mid.getLast hmid_ne).1 ≠ b := by
            exact (List.isChain_append.mp hchain_tl).2.2 (mid.getLast hmid_ne)
              (by simp [List.getLast?_eq_some_getLast hmid_ne]) ⟨b, c₀⁻¹⟩ (by simp)
          have hg_conj : g = g₀ * wmid.prod * g₀⁻¹ := by
            rw [← hwg_prod]
            simp [Monoid.CoprodI.Word.prod, hgl, ← htl_split, wmid, g₀, mul_assoc]
          have hwmid_ne1 : wmid.prod ≠ 1 := by
            intro h1
            have h2 := congrArg Monoid.CoprodI.Word.equiv h1
            rw [word_equiv_prod, word_equiv_one] at h2
            have h3 := congrArg Monoid.CoprodI.Word.toList h2
            exact hmid_ne (by simpa [wmid, Monoid.CoprodI.Word.empty] using h3)
          -- Show `wmid.prod * t₀ ∈ T` and `(wmid.prod)⁻¹ * t₀ ∈ T`!
          have hmemT_of : ∀ (u : Monoid.CoprodI.Word (BoolFamily G H)),
              (hne_u : u.toList ≠ []) →
              (u.toList.head hne_u).1 ≠ b →
              g₀ * (u.prod * t₀) ∈ A →
              u.prod * t₀ ∈ T := by
            intro u hne_u hhead_ne hmemA
            rw [mem_filter]
            refine ⟨mem_image.mpr ⟨g₀ * (u.prod * t₀), hmemA, by simp⟩, ?_⟩
            set ut := Monoid.CoprodI.Word.equiv (u.prod * wt₀.prod)
            have hut_eq : Monoid.CoprodI.Word.equiv (u.prod * t₀) = ut := by
              change Monoid.CoprodI.Word.equiv (u.prod * t₀) =
                Monoid.CoprodI.Word.equiv (u.prod * wt₀.prod)
              rw [hwt₀_prod]
            rcases prod_mul_fstIdx_or_len_lt u.toList hne_u u.ne_one u.chain_ne wt₀ with
              hfst | hlen_u
            · -- `ut` starts in `(u.toList.head hne_u).1 ≠ b`
              have hut_fst : ut.fstIdx ≠ some b := by
                rw [hfst]
                simpa using hhead_ne
              have hlist_g : (Monoid.CoprodI.Word.equiv (g₀ * (u.prod * t₀))).toList =
                  ⟨b, c₀⟩ :: ut.toList := by
                have hprod_ut : ut.prod = u.prod * t₀ := by
                  rw [← hut_eq, word_prod_equiv]
                simpa [g₀, hprod_ut] using toList_equiv_of_mul_of_fstIdx_ne b hc₀_ne1 ut hut_fst
              have hlen_g := hle _ hmemA
              simp only [wordLen, hlist_g, List.length_cons] at hlen_g
              have hut_len_le : wordLen (u.prod * t₀) ≤ k' := by
                rw [wordLen, hut_eq]
                omega
              rcases Nat.lt_or_eq_of_le hut_len_le with hlt | heq
              · exact Or.inl hlt
              · exact Or.inr ⟨heq, hut_eq ▸ hut_fst⟩
            · -- `ut` has length `≤ k' - u.toList.length < k'`!
              left
              have hpos : 1 ≤ u.toList.length := List.length_pos_of_ne_nil hne_u
              have hwt₀_k : wt₀.toList.length = k' := ht₀len
              have hlen_u' : ut.toList.length + u.toList.length ≤ wt₀.toList.length := hlen_u
              rw [wordLen, hut_eq]
              omega
          have h1T : wmid.prod * t₀ ∈ T := by
            apply hmemT_of wmid hmid_ne hmid_head_ne
            have : g₀ * (wmid.prod * t₀) = g * a := by
              simp [hg_conj, a, mul_assoc]
            rw [this]; exact hga
          have h2T : (wmid.prod)⁻¹ * t₀ ∈ T := by
            rw [← wordInv_prod wmid]
            have hinv_ne : (wordInv wmid).toList ≠ [] := by
              simp [wordInv, wmid, hmid_ne]
            have hinv_head : ((wordInv wmid).toList.head hinv_ne).1 ≠ b := by
              have hrev_ne : mid.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hmid_ne
              have hmap_ne : (mid.reverse.map (fun x : Σ b : Bool, BoolFamily G H b =>
                  (⟨x.1, x.2⁻¹⟩ : Σ b : Bool, BoolFamily G H b))) ≠ [] := by
                simpa [wordInv, wmid] using hinv_ne
              have h1 : (wordInv wmid).toList.head hinv_ne =
                  (⟨(mid.reverse.head hrev_ne).1, (mid.reverse.head hrev_ne).2⁻¹⟩ :
                    Σ b : Bool, BoolFamily G H b) := by
                simpa [wordInv, wmid] using
                  List.head_map (f := fun x : Σ b : Bool, BoolFamily G H b =>
                    (⟨x.1, x.2⁻¹⟩ : Σ b : Bool, BoolFamily G H b)) hmap_ne
              rw [h1]
              have h2 : mid.reverse.head hrev_ne = mid.getLast hmid_ne :=
                List.head_reverse hrev_ne
              rw [h2]
              exact hmid_last_ne
            apply hmemT_of (wordInv wmid) hinv_ne hinv_head
            have : g₀ * ((wordInv wmid).prod * t₀) = g⁻¹ * a := by
              rw [wordInv_prod]
              simp [hg_conj, a, mul_inv_rev, mul_assoc]
            rw [this]; exact hgia
          exact hwmid_ne1 (ht₀ext.eq_one_of_mul_mem h1T h2T)

end Bowditch

/-! ### Headlines 10a and 10b -/

/-- **Theorem 10a (Bowditch's free-product diffuseness theorem)**:
The free product `Monoid.Coprod G H` of two diffuse groups is diffuse. -/
theorem diffuse_coprod {G : Type u} {H : Type v} [Group G] [Group H]
    [Collision.Diffuse G] [Collision.Diffuse H] :
    Collision.Diffuse (Monoid.Coprod G H) := by
  classical
  have : Collision.Diffuse (ULift.{v} G) := (MulEquiv.ulift (α := G)).diffuse_iff.mpr inferInstance
  have : Collision.Diffuse (ULift.{u} H) := (MulEquiv.ulift (α := H)).diffuse_iff.mpr inferInstance
  letI : DecidableEq (ULift.{v} G) := Classical.decEq _
  letI : DecidableEq (ULift.{u} H) := Classical.decEq _
  let eLift : Monoid.Coprod G H ≃* Monoid.Coprod (ULift.{v} G) (ULift.{u} H) :=
    let toF := Monoid.Coprod.map
      (MulEquiv.ulift (α := G)).symm.toMonoidHom
      (MulEquiv.ulift (α := H)).symm.toMonoidHom
    let invF := Monoid.Coprod.map
      (MulEquiv.ulift (α := G)).toMonoidHom
      (MulEquiv.ulift (α := H)).toMonoidHom
    { toFun := toF
      invFun := invF
      left_inv := fun x => by
        have h : invF.comp toF = MonoidHom.id _ := by
          apply Monoid.Coprod.hom_ext <;> ext y <;> simp [toF, invF]
        exact DFunLike.congr_fun h x
      right_inv := fun x => by
        have h : toF.comp invF = MonoidHom.id _ := by
          apply Monoid.Coprod.hom_ext <;> ext y <;> simp [toF, invF]
        exact DFunLike.congr_fun h x
      map_mul' := toF.map_mul' }
  rw [eLift.diffuse_iff, (coprodEquivCoprodI (ULift.{v} G) (ULift.{u} H)).diffuse_iff]
  refine ⟨fun A hA => ?_⟩
  obtain ⟨x, hxA, hmax⟩ := Finset.exists_max_image A wordLen hA
  obtain ⟨a, _, ha_ext, _⟩ := exists_isExtremal_maxLen (wordLen x) A hA hmax ⟨x, hxA, rfl⟩
  exact ⟨a, ha_ext⟩

/-- `Multiplicative (ℤ × ℤ)` is left-orderable (via the lexicographic order on `ℤ × ℤ`), hence
diffuse. -/
private theorem diffuse_mult_int_prod_int : Collision.Diffuse (Multiplicative (ℤ × ℤ)) := by
  let f : Multiplicative (ℤ × ℤ) → ℤ ×ₗ ℤ := fun x => toLex (Multiplicative.toAdd x)
  have hf : Function.Injective f := fun x y h => by
    have h1 : Multiplicative.toAdd x = Multiplicative.toAdd y := by
      have := congrArg ofLex h
      exact this
    exact Multiplicative.toAdd.injective h1
  let instLO : LinearOrder (Multiplicative (ℤ × ℤ)) := LinearOrder.lift' f hf
  have hmono : @MulLeftStrictMono (Multiplicative (ℤ × ℤ)) _ instLO.toLT := by
    refine ⟨fun a b c hbc => ?_⟩
    change f (a * b) < f (a * c)
    change f b < f c at hbc
    rw [Prod.Lex.lt_iff] at hbc ⊢
    rcases hbc with hlt | ⟨heq, hlt⟩
    · left
      have hlt' : (Multiplicative.toAdd b).1 < (Multiplicative.toAdd c).1 := hlt
      change (Multiplicative.toAdd a).1 + (Multiplicative.toAdd b).1 <
        (Multiplicative.toAdd a).1 + (Multiplicative.toAdd c).1
      omega
    · right
      refine ⟨?_, ?_⟩
      · change (Multiplicative.toAdd a).1 + (Multiplicative.toAdd b).1 =
          (Multiplicative.toAdd a).1 + (Multiplicative.toAdd c).1
        have heq' : (Multiplicative.toAdd b).1 = (Multiplicative.toAdd c).1 := heq
        omega
      · have hlt' : (Multiplicative.toAdd b).2 < (Multiplicative.toAdd c).2 := hlt
        change (Multiplicative.toAdd a).2 + (Multiplicative.toAdd b).2 <
          (Multiplicative.toAdd a).2 + (Multiplicative.toAdd c).2
        omega
  exact Collision.IsLeftOrderable.diffuse ⟨instLO, hmono⟩

/-- `Multiplicative ℤ` is left-orderable, hence diffuse. -/
private theorem diffuse_mult_int : Collision.Diffuse (Multiplicative ℤ) :=
  Collision.IsLeftOrderable.diffuse
    (Collision.IsLeftOrderable.of_mulLeftStrictMono (G := Multiplicative ℤ))

/-- **Theorem 10b (Diffuseness, unique products, depth zero, and thinness barrier)**:
`Z2FreeZ` is diffuse, has unique products, and has pairing depth `0`. Consequently, every
subgroup `H ≤ SL₃(ℤ)` isomorphic to `ℤ² * ℤ` is diffuse, has unique products, has pairing depth
`0`, contains no ravel, and must be thin (infinite index in `SL₃(ℤ)`). -/
theorem sl3_int_z2FreeZ_thin_and_ravelFree :
    (Collision.Diffuse Z2FreeZ ∧ UniqueProds Z2FreeZ ∧ DepthInv.pairingDepth Z2FreeZ = 0) ∧
    (∀ H : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ), Nonempty (H ≃* Z2FreeZ) →
      Collision.Diffuse H ∧
      UniqueProds H ∧
      DepthInv.pairingDepth H = 0 ∧
      (∀ A : Finset H, ¬ Collision.IsRavel A) ∧
      ¬ H.FiniteIndex) := by
  haveI : Collision.Diffuse (Multiplicative (ℤ × ℤ)) := diffuse_mult_int_prod_int
  haveI : Collision.Diffuse (Multiplicative ℤ) := diffuse_mult_int
  haveI hDiffZ : Collision.Diffuse Z2FreeZ := diffuse_coprod
  have hUPZ : UniqueProds Z2FreeZ := Collision.Diffuse.toUniqueProds
  have hDepthZ : DepthInv.pairingDepth Z2FreeZ = 0 :=
    (DepthInv.Proved.pairingDepth_eq_zero_iff_diffuse Z2FreeZ).1.mpr hDiffZ
  refine ⟨⟨hDiffZ, hUPZ, hDepthZ⟩, fun H ⟨e⟩ => ?_⟩
  haveI hDiffH : Collision.Diffuse H := e.diffuse_iff.mpr hDiffZ
  have hUPH : UniqueProds H := Collision.Diffuse.toUniqueProds
  have hDepthH : DepthInv.pairingDepth H = 0 :=
    (DepthInv.Proved.pairingDepth_eq_zero_iff_diffuse H).1.mpr hDiffH
  have hNoRavel : ∀ A : Finset H, ¬ Collision.IsRavel A :=
    Collision.diffuse_iff_forall_not_isRavel.mp hDiffH
  have hNotFin : ¬ H.FiniteIndex := by
    intro hfin
    exact HigherRank.Proved.sl_finiteIndex_not_diffuse (by omega : 3 ≤ 3) H
      (fun A hA => hDiffH.exists_isExtremal hA)
  exact ⟨hDiffH, hUPH, hDepthH, hNoRavel, hNotFin⟩

end Z2Z.DiffuseCoprod
