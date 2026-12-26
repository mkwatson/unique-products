module

public import Collision
public import Order.Kappa.CoprodWord
public import Order.Kappa.Modular
public import Order.Kappa.Geom.TreeAction
public import Order.Kappa.Geom.Statement

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# The Bass–Serre tree of `C₂ ∗ C₃` and exact capacity of `SL₂(ℤ)` and `GL₂(ℤ)`

This file constructs the bipartite Bass–Serre tree of `C₂ ∗ C₃` and its inversion-free actions,
used by `Order.Kappa.Geom.ModularTree` to prove the four exact linear evaluations:

* `KappaGeom.Proved.collisionCapacity_sl2_int`: `κ(SL₂(ℤ)) = 6`.
* `KappaGeom.Proved.twelve_le_index_of_diffuse_sl2_int`: every finite-index diffuse subgroup of
  `SL₂(ℤ)` has index at least `12`.
* `KappaGeom.Proved.collisionCapacity_gl2_int`: `κ(GL₂(ℤ)) = 12`.
* `KappaGeom.Proved.twentyfour_le_index_of_diffuse_gl2_int`: every finite-index diffuse subgroup of
  `GL₂(ℤ)` has index at least `24`.

We establish `SL₂(ℤ) / {±I} ≃* C₂ ∗ C₃` directly via the Euclidean algorithm (surjectivity) and a
sign/L¹-norm ping-pong on `ℤ²` (injectivity), extend this to a surjective homomorphism
`GL₂(ℤ) →* (C₂ ∗ C₃) ⋊_σ C₂` with kernel `{±I}`, and act without inversions on the bipartite
Bass–Serre tree `((C₂ ∗ C₃) ⧸ C₂) ⊕ ((C₂ ∗ C₃) ⧸ C₃)`.
-/

@[expose] public section

namespace KappaGeom.Proved

open Collision Finset SimpleGraph Kappa.CoprodWord
open scoped Pointwise

/-! ### General tree recognition via unique smaller neighbor -/

/-- A simple graph equipped with a depth function `depth : V → ℕ` and a root `r` of depth `0`
such that no edge joins vertices of equal depth and every `v ≠ r` has a unique neighbor of
strictly smaller depth is a tree. -/
lemma isTree_of_unique_smaller_neighbor {V : Type*} (T : SimpleGraph V) (r : V) (depth : V → ℕ)
    (hroot : depth r = 0)
    (hpos : ∀ v, v ≠ r → 0 < depth v)
    (hne : ∀ u v, T.Adj u v → depth u ≠ depth v)
    (hparent : ∀ v, v ≠ r → ∃! u, T.Adj v u ∧ depth u < depth v) :
    T.IsTree := by
  have : Nonempty V := ⟨r⟩
  have hreach_root : ∀ v : V, T.Reachable v r := by
    intro v
    suffices h : ∀ n : ℕ, ∀ x : V, depth x ≤ n → T.Reachable x r from h (depth v) v le_rfl
    intro n
    induction n with
    | zero =>
      intro x hx
      by_cases hxr : x = r
      · rw [hxr]
      · have := hpos x hxr; omega
    | succ n ih =>
      intro x hx
      by_cases hxr : x = r
      · rw [hxr]
      · obtain ⟨u, ⟨hadj, hlt⟩, _⟩ := hparent x hxr
        exact hadj.reachable.trans (ih u (by omega))
  refine ⟨⟨fun u v ↦ (hreach_root u).trans (hreach_root v).symm⟩, ?_⟩
  intro v c hc
  classical
  have hsupp_ne : c.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨w, hw_fin, hw_max⟩ := Finset.exists_max_image c.support.toFinset depth hsupp_ne
  have hw_mem : w ∈ c.support := List.mem_toFinset.mp hw_fin
  set c' : T.Walk w w := c.rotate w hw_mem
  have hc' : c'.IsCycle := hc.rotate hw_mem
  have hlen3 : 3 ≤ c'.length := hc'.three_le_length
  set u₁ := c'.getVert 1
  set u₂ := c'.getVert (c'.length - 1)
  have hadj1 : T.Adj w u₁ := by
    have h := c'.adj_getVert_succ (i := 0) (by omega)
    simpa [u₁] using h
  have hadj2 : T.Adj w u₂ := by
    have h := c'.adj_getVert_succ (i := c'.length - 1) (by omega)
    have hlen_eq : c'.length - 1 + 1 = c'.length := by omega
    rw [hlen_eq, Walk.getVert_length] at h
    exact h.symm
  have hu1_mem : u₁ ∈ c.support := by
    have hmem : u₁ ∈ c'.support := c'.getVert_mem_support 1
    exact (Walk.mem_support_rotate_iff c w hw_mem).mp hmem
  have hu2_mem : u₂ ∈ c.support := by
    have hmem : u₂ ∈ c'.support := c'.getVert_mem_support (c'.length - 1)
    exact (Walk.mem_support_rotate_iff c w hw_mem).mp hmem
  have hdu1_le : depth u₁ ≤ depth w := hw_max u₁ (List.mem_toFinset.mpr hu1_mem)
  have hdu2_le : depth u₂ ≤ depth w := hw_max u₂ (List.mem_toFinset.mpr hu2_mem)
  have hdu1_lt : depth u₁ < depth w := lt_of_le_of_ne hdu1_le (hne w u₁ hadj1).symm
  have hdu2_lt : depth u₂ < depth w := lt_of_le_of_ne hdu2_le (hne w u₂ hadj2).symm
  have hwr : w ≠ r := by
    intro h
    rw [h] at hdu1_lt
    omega
  obtain ⟨u, _, huniq⟩ := hparent w hwr
  have hu12 : u₁ = u₂ := (huniq u₁ ⟨hadj1, hdu1_lt⟩).trans (huniq u₂ ⟨hadj2, hdu2_lt⟩).symm
  have hnd : c'.support.tail.Nodup := hc'.support_nodup
  have hlen_supp : c'.support.length = c'.length + 1 := Walk.length_support c'
  have hlen_tail : c'.support.tail.length = c'.length := by
    rw [List.length_tail, hlen_supp]; omega
  have hget1 : c'.support.tail[0]'(by omega) = u₁ := by
    rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem c' (by omega)]
  have hget2 : c'.support.tail[c'.length - 2]'(by omega) = u₂ := by
    rw [List.getElem_tail]
    have hidx : c'.length - 2 + 1 = c'.length - 1 := by omega
    simp only [hidx]
    exact (Walk.getVert_eq_support_getElem c' (by omega)).symm
  have hidx_eq := (List.Nodup.getElem_inj_iff hnd).mp (hget1.trans (hu12.trans hget2.symm))
  omega

/-! ### The free product `G0 = C₂ ∗ C₃`, its involution `σ`, and the Bass–Serre tree -/

section BassSerreTree

/-- The cyclic group `C₂` written multiplicatively. -/
abbrev C2 := Multiplicative (ZMod 2)

/-- The cyclic group `C₃` written multiplicatively. -/
abbrev C3 := Multiplicative (ZMod 3)

/-- The modular free product `C₂ ∗ C₃`. -/
abbrev G0 := Monoid.Coprod C2 C3

/-- The left factor `C₂ ≤ C₂ ∗ C₃`. -/
def H2 : Subgroup G0 := (Monoid.Coprod.inl : C2 →* G0).range

/-- The right factor `C₃ ≤ C₂ ∗ C₃`. -/
def H3 : Subgroup G0 := (Monoid.Coprod.inr : C3 →* G0).range

/-- Helper characterization of equality to the identity coset in a left-coset quotient. -/
lemma mk_eq_mk_one_iff {G : Type*} [Group G] (H : Subgroup G) (x : G) :
    (x : G ⧸ H) = ((1 : G) : G ⧸ H) ↔ x ∈ H := by
  rw [QuotientGroup.eq, mul_one]
  exact H.inv_mem_iff

/-- The outer involution `σ : C₂ ∗ C₃ →* C₂ ∗ C₃` inverting both abelian free factors. -/
noncomputable def sigmaG0 : G0 →* G0 :=
  Monoid.Coprod.lift
    (Monoid.Coprod.inl.comp (MulEquiv.inv C2).toMonoidHom)
    (Monoid.Coprod.inr.comp (MulEquiv.inv C3).toMonoidHom)

lemma sigmaG0_inl (a : C2) : sigmaG0 (Monoid.Coprod.inl a) = Monoid.Coprod.inl a⁻¹ := by
  simp [sigmaG0]

lemma sigmaG0_inr (b : C3) : sigmaG0 (Monoid.Coprod.inr b) = Monoid.Coprod.inr b⁻¹ := by
  simp [sigmaG0]

lemma sigmaG0_invol (x : G0) : sigmaG0 (sigmaG0 x) = x := by
  induction x using Monoid.Coprod.induction_on with
  | inl a => simp [sigmaG0_inl]
  | inr b => simp [sigmaG0_inr]
  | mul x y ihx ihy => simp [map_mul, ihx, ihy]

lemma sigmaG0_mem_H2 {x : G0} (hx : x ∈ H2) : sigmaG0 x ∈ H2 := by
  rcases hx with ⟨a, rfl⟩
  exact ⟨a⁻¹, (sigmaG0_inl a).symm⟩

lemma sigmaG0_mem_H3 {x : G0} (hx : x ∈ H3) : sigmaG0 x ∈ H3 := by
  rcases hx with ⟨b, rfl⟩
  exact ⟨b⁻¹, (sigmaG0_inr b).symm⟩

/-- Semidirect product `(C₂ ∗ C₃) ⋊_σ C₂`, modelling `PGL₂(ℤ)`. -/
structure PGLModel where
  /-- Element of the index-2 subgroup `C₂ ∗ C₃`. -/
  g : G0
  /-- Orientation bit (`false` for `PSL₂(ℤ)`, `true` for the `J`-coset). -/
  flip : Bool

@[ext]
lemma PGLModel.ext {x y : PGLModel} (hg : x.g = y.g) (hf : x.flip = y.flip) : x = y := by
  cases x; cases y; simp only at hg hf; subst hg; subst hf; rfl

noncomputable instance : One PGLModel := ⟨⟨1, false⟩⟩

noncomputable instance : Mul PGLModel :=
  ⟨fun x y ↦ ⟨x.g * (if x.flip then sigmaG0 y.g else y.g), xor x.flip y.flip⟩⟩

noncomputable instance : Inv PGLModel :=
  ⟨fun x ↦ ⟨if x.flip then sigmaG0 x.g⁻¹ else x.g⁻¹, x.flip⟩⟩

@[simp] lemma PGLModel.one_g : (1 : PGLModel).g = 1 := rfl
@[simp] lemma PGLModel.one_flip : (1 : PGLModel).flip = false := rfl
@[simp] lemma PGLModel.mul_g (x y : PGLModel) :
    (x * y).g = x.g * (if x.flip then sigmaG0 y.g else y.g) := rfl
@[simp] lemma PGLModel.mul_flip (x y : PGLModel) : (x * y).flip = xor x.flip y.flip := rfl
@[simp] lemma PGLModel.inv_g (x : PGLModel) :
    (x⁻¹).g = if x.flip then sigmaG0 x.g⁻¹ else x.g⁻¹ := rfl
@[simp] lemma PGLModel.inv_flip (x : PGLModel) : (x⁻¹).flip = x.flip := rfl

noncomputable instance : Group PGLModel where
  mul_assoc x y z := by
    cases x with | mk gx bx =>
    cases y with | mk gy by_ =>
    cases z with | mk gz bz =>
    apply PGLModel.ext
    · cases bx <;> cases by_ <;> simp [map_mul, sigmaG0_invol, mul_assoc]
    · cases bx <;> cases by_ <;> cases bz <;> rfl
  one_mul x := by
    cases x with | mk gx bx =>
    apply PGLModel.ext <;> simp
  mul_one x := by
    cases x with | mk gx bx =>
    apply PGLModel.ext <;> cases bx <;> simp
  inv_mul_cancel x := by
    cases x with | mk gx bx =>
    apply PGLModel.ext
    · cases bx <;> simp [map_inv]
    · cases bx <;> rfl

/-- Vertices of the bipartite Bass–Serre tree of `C₂ ∗ C₃`: cosets of `C₂` and cosets of `C₃`. -/
abbrev BSVert := (G0 ⧸ H2) ⊕ (G0 ⧸ H3)

/-- The base left vertex `1 H₂`. -/
def bsRoot : BSVert := .inl ((1 : G0) : G0 ⧸ H2)

/-- The base right vertex `1 H₃`. -/
def bsBaseR : BSVert := .inr ((1 : G0) : G0 ⧸ H3)

/-- The action of `σ` on `G0 ⧸ H2`. -/
noncomputable def sigmaH2 (q : G0 ⧸ H2) : G0 ⧸ H2 :=
  Quotient.liftOn' q (fun x ↦ (sigmaG0 x : G0 ⧸ H2)) fun x y hxy ↦ by
    apply QuotientGroup.eq.mpr
    have hmem : x⁻¹ * y ∈ H2 := QuotientGroup.leftRel_apply.mp hxy
    have hs := sigmaG0_mem_H2 hmem
    simpa [map_mul, map_inv] using hs

/-- The action of `σ` on `G0 ⧸ H3`. -/
noncomputable def sigmaH3 (q : G0 ⧸ H3) : G0 ⧸ H3 :=
  Quotient.liftOn' q (fun x ↦ (sigmaG0 x : G0 ⧸ H3)) fun x y hxy ↦ by
    apply QuotientGroup.eq.mpr
    have hmem : x⁻¹ * y ∈ H3 := QuotientGroup.leftRel_apply.mp hxy
    have hs := sigmaG0_mem_H3 hmem
    simpa [map_mul, map_inv] using hs

@[simp] lemma sigmaH2_mk (x : G0) : sigmaH2 (x : G0 ⧸ H2) = (sigmaG0 x : G0 ⧸ H2) := rfl
@[simp] lemma sigmaH3_mk (x : G0) : sigmaH3 (x : G0 ⧸ H3) = (sigmaG0 x : G0 ⧸ H3) := rfl

lemma sigmaH2_invol (q : G0 ⧸ H2) : sigmaH2 (sigmaH2 q) = q := by
  induction q using QuotientGroup.induction_on with
  | H x => rw [sigmaH2_mk, sigmaH2_mk, sigmaG0_invol]

lemma sigmaH3_invol (q : G0 ⧸ H3) : sigmaH3 (sigmaH3 q) = q := by
  induction q using QuotientGroup.induction_on with
  | H x => rw [sigmaH3_mk, sigmaH3_mk, sigmaG0_invol]

lemma sigmaH2_smul (g : G0) (q : G0 ⧸ H2) : sigmaH2 (g • q) = sigmaG0 g • sigmaH2 q := by
  induction q using QuotientGroup.induction_on with
  | H x =>
    change sigmaH2 ((g * x : G0) : G0 ⧸ H2) = ((sigmaG0 g * sigmaG0 x : G0) : G0 ⧸ H2)
    rw [sigmaH2_mk, map_mul]

lemma sigmaH3_smul (g : G0) (q : G0 ⧸ H3) : sigmaH3 (g • q) = sigmaG0 g • sigmaH3 q := by
  induction q using QuotientGroup.induction_on with
  | H x =>
    change sigmaH3 ((g * x : G0) : G0 ⧸ H3) = ((sigmaG0 g * sigmaG0 x : G0) : G0 ⧸ H3)
    rw [sigmaH3_mk, map_mul]

noncomputable instance : SMul PGLModel BSVert where
  smul m v :=
    match v with
    | .inl q => .inl (m.g • if m.flip then sigmaH2 q else q)
    | .inr q => .inr (m.g • if m.flip then sigmaH3 q else q)

@[simp] lemma pgl_smul_inl (m : PGLModel) (q : G0 ⧸ H2) :
    m • (.inl q : BSVert) = .inl (m.g • if m.flip then sigmaH2 q else q) := rfl

@[simp] lemma pgl_smul_inr (m : PGLModel) (q : G0 ⧸ H3) :
    m • (.inr q : BSVert) = .inr (m.g • if m.flip then sigmaH3 q else q) := rfl

noncomputable instance : MulAction PGLModel BSVert where
  one_smul v := by cases v <;> simp
  mul_smul m₁ m₂ v := by
    cases m₁ with | mk g₁ b₁ =>
    cases m₂ with | mk g₂ b₂ =>
    cases v with
    | inl q =>
      cases b₁ <;> cases b₂ <;> simp [mul_smul, sigmaH2_smul, sigmaH2_invol]
    | inr q =>
      cases b₁ <;> cases b₂ <;> simp [mul_smul, sigmaH3_smul, sigmaH3_invol]

/-- The bipartite Bass–Serre graph on `BSVert`: `inl (x H2)` is adjacent to `inr (x H3)` for every
`x : G0`. -/
def bsGraph : SimpleGraph BSVert where
  Adj u v :=
    (∃ x : G0, u = .inl (x : G0 ⧸ H2) ∧ v = .inr (x : G0 ⧸ H3)) ∨
    (∃ x : G0, u = .inr (x : G0 ⧸ H3) ∧ v = .inl (x : G0 ⧸ H2))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨x, hu, hv⟩ | ⟨x, hu, hv⟩
    · exact Or.inr ⟨x, hv, hu⟩
    · exact Or.inl ⟨x, hv, hu⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> simp [h1] at h2⟩

/-- Canonical reduced-word strip helpers for proving `bsGraph.IsTree`. -/
def stripEnd (c : Bool) (l : List (C2 ⊕ C3)) : List (C2 ⊕ C3) :=
  match l.getLast? with
  | some a => if side a = c then l.dropLast else l
  | none => []

lemma stripEnd_nil (c : Bool) : stripEnd c [] = [] := rfl

lemma stripEnd_append_singleton (c : Bool) (p : List (C2 ⊕ C3)) (a : C2 ⊕ C3) :
    stripEnd c (p ++ [a]) = if side a = c then p else p ++ [a] := by
  simp [stripEnd]

lemma toWord_one_toList : (toWord (1 : G0)).toList = [] := by
  have h1 : ofWord (emptyWord (G := C2) (H := C3)) = 1 := rfl
  have h2 := toWord_ofWord (emptyWord (G := C2) (H := C3))
  rw [h1] at h2
  exact congrArg ReducedWord.toList h2

/-- Multiplying a reduced word on the right by an element of `C₂` preserves `stripEnd false`. -/
lemma stripEnd_false_mul_inl (x : G0) (a : C2) :
    stripEnd false (toWord (x * Monoid.Coprod.inl a)).toList =
      stripEnd false (toWord x).toList := by
  by_cases ha : a = 1
  · subst ha; simp
  set w := toWord x
  have hx : x = ofWord w := (ofWord_toWord x).symm
  rcases hlist : w.toList.reverse with _ | ⟨last, pRev⟩
  · have hnil : (toWord x).toList = [] := List.reverse_eq_nil_iff.mp hlist
    have hx1 : x = 1 := by
      rw [hx]
      have : w = emptyWord := ReducedWord.ext hnil
      rw [this]; rfl
    rw [hx1, one_mul]
    have htw : (toWord (Monoid.Coprod.inl a : G0)).toList = [.inl a] := by
      let wa : ReducedWord C2 C3 :=
        ⟨[.inl a], fun c hc ↦ by simpa [isNonTriv] using (List.mem_singleton.mp hc ▸ ha),
          List.IsChain.singleton _⟩
      have hof : ofWord wa = Monoid.Coprod.inl a := by simp [ofWord, wa, evalLetter]
      have h2 := toWord_ofWord wa
      rw [hof] at h2
      exact congrArg ReducedWord.toList h2
    rw [htw, hnil]
    simp [stripEnd, side]
  · have hw_eq : (toWord x).toList = pRev.reverse ++ [last] := by
      have := congrArg List.reverse hlist
      simpa using this
    have hp_nt : ∀ c ∈ pRev.reverse, isNonTriv c := fun c hc ↦
      w.nontriv c (by
        rw [show w.toList = pRev.reverse ++ [last] from hw_eq]
        exact List.mem_append_left _ hc)
    have hp_alt : pRev.reverse.IsChain (fun u v ↦ side u ≠ side v) :=
      isChain_left_of_append (hw_eq ▸ w.alt)
    let wp : ReducedWord C2 C3 := ⟨pRev.reverse, hp_nt, hp_alt⟩
    have hof : x = ofWord wp * evalLetter last := by
      rw [hx]; simp [ofWord, wp, show w.toList = pRev.reverse ++ [last] from hw_eq]
    cases last with
    | inl a₀ =>
      have hprod : x * Monoid.Coprod.inl a = ofWord wp * Monoid.Coprod.inl (a₀ * a) := by
        rw [hof, mul_assoc]; simp [evalLetter, map_mul]
      by_cases h1 : a₀ * a = 1
      · rw [hprod, h1, map_one, mul_one, toWord_ofWord, hw_eq, stripEnd_append_singleton]
        simp only [side, ↓reduceIte]
        change stripEnd false pRev.reverse = pRev.reverse
        rcases hp_last : pRev.reverse.getLast? with _ | c
        · have hnil : pRev.reverse = [] := List.getLast?_eq_none_iff.mp hp_last
          rw [hnil]; rfl
        · have hne_side : side c ≠ false := by
            have := isChain_rel_append (hw_eq ▸ w.alt) hp_last rfl
            simpa [side] using this
          simp [stripEnd, hp_last, hne_side]
      · have hjoin : ∀ u v, pRev.reverse.getLast? = some u →
            ([Sum.inl (a₀ * a)] : List (C2 ⊕ C3)).head? = some v → side u ≠ side v := by
          intro u v hu hv
          have hv' : v = .inl (a₀ * a) := Option.some.inj hv.symm
          subst hv'
          have := isChain_rel_append (hw_eq ▸ w.alt) hu rfl
          simpa [side] using this
        let wm : ReducedWord C2 C3 :=
          { toList := pRev.reverse ++ [.inl (a₀ * a)]
            nontriv := fun c hc ↦ by
              rcases List.mem_append.mp hc with h | h
              · exact hp_nt c h
              · exact (List.mem_singleton.mp h) ▸ h1
            alt := isChain_append_of_boundary hp_alt (List.IsChain.singleton _) hjoin }
        have hofm : ofWord wm = x * Monoid.Coprod.inl a := by
          rw [hprod]; simp [ofWord, wm, wp, evalLetter]
        rw [← hofm, toWord_ofWord, hw_eq]
        simp [wm, stripEnd_append_singleton, side]
    | inr b₀ =>
      have hjoin : ∀ u v, (pRev.reverse ++ [Sum.inr b₀]).getLast? = some u →
          ([Sum.inl a] : List (C2 ⊕ C3)).head? = some v → side u ≠ side v := by
        intro u v hu hv
        have hu' : u = .inr b₀ := by simpa using hu.symm
        have hv' : v = .inl a := Option.some.inj hv.symm
        subst hu'; subst hv'; simp [side]
      let wm : ReducedWord C2 C3 :=
        { toList := (pRev.reverse ++ [.inr b₀]) ++ [.inl a]
          nontriv := fun c hc ↦ by
            rcases List.mem_append.mp hc with h | h
            · exact w.nontriv c (hw_eq ▸ h)
            · exact (List.mem_singleton.mp h) ▸ ha
          alt := isChain_append_of_boundary (hw_eq ▸ w.alt) (List.IsChain.singleton _) hjoin }
      have hofm : ofWord wm = x * Monoid.Coprod.inl a := by
        rw [hx]
        change (((pRev.reverse ++ [Sum.inr b₀]) ++ [Sum.inl a]).map evalLetter).prod =
          (w.toList.map evalLetter).prod * Monoid.Coprod.inl a
        rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
          ← show w.toList = pRev.reverse ++ [Sum.inr b₀] from hw_eq]
        rfl
      rw [← hofm, toWord_ofWord, hw_eq]
      change stripEnd false ((pRev.reverse ++ [Sum.inr b₀]) ++ [Sum.inl a]) =
        stripEnd false (pRev.reverse ++ [Sum.inr b₀])
      rw [stripEnd_append_singleton, stripEnd_append_singleton]
      simp [side]

/-- Multiplying a reduced word on the right by an element of `C₃` preserves `stripEnd true`. -/
lemma stripEnd_true_mul_inr (x : G0) (b : C3) :
    stripEnd true (toWord (x * Monoid.Coprod.inr b)).toList =
      stripEnd true (toWord x).toList := by
  by_cases hb : b = 1
  · subst hb; simp
  set w := toWord x
  have hx : x = ofWord w := (ofWord_toWord x).symm
  rcases hlist : w.toList.reverse with _ | ⟨last, pRev⟩
  · have hnil : (toWord x).toList = [] := List.reverse_eq_nil_iff.mp hlist
    have hx1 : x = 1 := by
      rw [hx]
      have : w = emptyWord := ReducedWord.ext hnil
      rw [this]; rfl
    rw [hx1, one_mul]
    have htw : (toWord (Monoid.Coprod.inr b : G0)).toList = [.inr b] := by
      let wb : ReducedWord C2 C3 :=
        ⟨[.inr b], fun c hc ↦ by simpa [isNonTriv] using (List.mem_singleton.mp hc ▸ hb),
          List.IsChain.singleton _⟩
      have hof : ofWord wb = Monoid.Coprod.inr b := by simp [ofWord, wb, evalLetter]
      have h2 := toWord_ofWord wb
      rw [hof] at h2
      exact congrArg ReducedWord.toList h2
    rw [htw, hnil]
    simp [stripEnd, side]
  · have hw_eq : (toWord x).toList = pRev.reverse ++ [last] := by
      have := congrArg List.reverse hlist
      simpa using this
    have hp_nt : ∀ c ∈ pRev.reverse, isNonTriv c := fun c hc ↦
      w.nontriv c (by
        rw [show w.toList = pRev.reverse ++ [last] from hw_eq]
        exact List.mem_append_left _ hc)
    have hp_alt : pRev.reverse.IsChain (fun u v ↦ side u ≠ side v) :=
      isChain_left_of_append (hw_eq ▸ w.alt)
    let wp : ReducedWord C2 C3 := ⟨pRev.reverse, hp_nt, hp_alt⟩
    have hof : x = ofWord wp * evalLetter last := by
      rw [hx]; simp [ofWord, wp, show w.toList = pRev.reverse ++ [last] from hw_eq]
    cases last with
    | inr b₀ =>
      have hprod : x * Monoid.Coprod.inr b = ofWord wp * Monoid.Coprod.inr (b₀ * b) := by
        rw [hof, mul_assoc]; simp [evalLetter, map_mul]
      by_cases h1 : b₀ * b = 1
      · rw [hprod, h1, map_one, mul_one, toWord_ofWord, hw_eq, stripEnd_append_singleton]
        simp only [side, ↓reduceIte]
        change stripEnd true pRev.reverse = pRev.reverse
        rcases hp_last : pRev.reverse.getLast? with _ | c
        · have hnil : pRev.reverse = [] := List.getLast?_eq_none_iff.mp hp_last
          rw [hnil]; rfl
        · have hne_side : side c ≠ true := by
            have := isChain_rel_append (hw_eq ▸ w.alt) hp_last rfl
            simpa [side] using this
          simp [stripEnd, hp_last, hne_side]
      · have hjoin : ∀ u v, pRev.reverse.getLast? = some u →
            ([Sum.inr (b₀ * b)] : List (C2 ⊕ C3)).head? = some v → side u ≠ side v := by
          intro u v hu hv
          have hv' : v = .inr (b₀ * b) := Option.some.inj hv.symm
          subst hv'
          have := isChain_rel_append (hw_eq ▸ w.alt) hu rfl
          simpa [side] using this
        let wm : ReducedWord C2 C3 :=
          { toList := pRev.reverse ++ [.inr (b₀ * b)]
            nontriv := fun c hc ↦ by
              rcases List.mem_append.mp hc with h | h
              · exact hp_nt c h
              · exact (List.mem_singleton.mp h) ▸ h1
            alt := isChain_append_of_boundary hp_alt (List.IsChain.singleton _) hjoin }
        have hofm : ofWord wm = x * Monoid.Coprod.inr b := by
          rw [hprod]; simp [ofWord, wm, wp, evalLetter]
        rw [← hofm, toWord_ofWord, hw_eq]
        simp [wm, stripEnd_append_singleton, side]
    | inl a₀ =>
      have hjoin : ∀ u v, (pRev.reverse ++ [Sum.inl a₀]).getLast? = some u →
          ([Sum.inr b] : List (C2 ⊕ C3)).head? = some v → side u ≠ side v := by
        intro u v hu hv
        have hu' : u = .inl a₀ := by simpa using hu.symm
        have hv' : v = .inr b := Option.some.inj hv.symm
        subst hu'; subst hv'; simp [side]
      let wm : ReducedWord C2 C3 :=
        { toList := (pRev.reverse ++ [.inl a₀]) ++ [.inr b]
          nontriv := fun c hc ↦ by
            rcases List.mem_append.mp hc with h | h
            · exact w.nontriv c (hw_eq ▸ h)
            · exact (List.mem_singleton.mp h) ▸ hb
          alt := isChain_append_of_boundary (hw_eq ▸ w.alt) (List.IsChain.singleton _) hjoin }
      have hofm : ofWord wm = x * Monoid.Coprod.inr b := by
        rw [hx]
        change (((pRev.reverse ++ [Sum.inl a₀]) ++ [Sum.inr b]).map evalLetter).prod =
          (w.toList.map evalLetter).prod * Monoid.Coprod.inr b
        rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
          ← show w.toList = pRev.reverse ++ [Sum.inl a₀] from hw_eq]
        rfl
      rw [← hofm, toWord_ofWord, hw_eq]
      change stripEnd true ((pRev.reverse ++ [Sum.inl a₀]) ++ [Sum.inr b]) =
        stripEnd true (pRev.reverse ++ [Sum.inl a₀])
      rw [stripEnd_append_singleton, stripEnd_append_singleton]
      simp [side]

/-- Canonical word invariant on `G0 ⧸ H2`. -/
noncomputable def wordH2 (q : G0 ⧸ H2) : List (C2 ⊕ C3) :=
  Quotient.liftOn' q (fun x ↦ stripEnd false (toWord x).toList) fun x y hxy ↦ by
    have ⟨a, ha⟩ : x⁻¹ * y ∈ H2 := QuotientGroup.leftRel_apply.mp hxy
    have hy : y = x * Monoid.Coprod.inl a := by
      have : x⁻¹ * y = Monoid.Coprod.inl a := ha.symm
      calc
        y = x * (x⁻¹ * y) := by group
        _ = x * Monoid.Coprod.inl a := by rw [this]
    rw [hy]
    exact (stripEnd_false_mul_inl x a).symm

/-- Canonical word invariant on `G0 ⧸ H3`. -/
noncomputable def wordH3 (q : G0 ⧸ H3) : List (C2 ⊕ C3) :=
  Quotient.liftOn' q (fun x ↦ stripEnd true (toWord x).toList) fun x y hxy ↦ by
    have ⟨b, hb⟩ : x⁻¹ * y ∈ H3 := QuotientGroup.leftRel_apply.mp hxy
    have hy : y = x * Monoid.Coprod.inr b := by
      have : x⁻¹ * y = Monoid.Coprod.inr b := hb.symm
      calc
        y = x * (x⁻¹ * y) := by group
        _ = x * Monoid.Coprod.inr b := by rw [this]
    rw [hy]
    exact (stripEnd_true_mul_inr x b).symm

@[simp] lemma wordH2_mk (x : G0) : wordH2 (x : G0 ⧸ H2) = stripEnd false (toWord x).toList := rfl
@[simp] lemma wordH3_mk (x : G0) : wordH3 (x : G0 ⧸ H3) = stripEnd true (toWord x).toList := rfl

lemma wordH2_one : wordH2 ((1 : G0) : G0 ⧸ H2) = [] := by
  rw [wordH2_mk, toWord_one_toList]; rfl

/-- `wordH2` is injective on `G0 ⧸ H2`. -/
lemma wordH2_injective : Function.Injective wordH2 := by
  intro q₁ q₂ heq
  induction q₁ using QuotientGroup.induction_on with
  | H x =>
    induction q₂ using QuotientGroup.induction_on with
    | H y =>
      rw [wordH2_mk, wordH2_mk] at heq
      have hrep : ∀ z : G0, (z : G0 ⧸ H2) =
          (((stripEnd false (toWord z).toList).map evalLetter).prod : G0 ⧸ H2) := by
        intro z
        have hz : z = ((toWord z).toList.map evalLetter).prod := (ofWord_toWord z).symm
        rcases hrev : (toWord z).toList.reverse with _ | ⟨last, pRev⟩
        · have hnil : (toWord z).toList = [] := List.reverse_eq_nil_iff.mp hrev
          rw [hnil] at hz ⊢
          simp [stripEnd, hz]
        · have hlist : (toWord z).toList = pRev.reverse ++ [last] := by
            have := congrArg List.reverse hrev; simpa using this
          rw [hlist] at hz ⊢
          rw [stripEnd_append_singleton]
          cases last with
          | inl a =>
            simp only [side, ↓reduceIte]
            apply QuotientGroup.eq.mpr
            rw [hz, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
            refine ⟨a⁻¹, ?_⟩
            change Monoid.Coprod.inl a⁻¹ =
              ((pRev.reverse.map evalLetter).prod * Monoid.Coprod.inl a)⁻¹ *
                (pRev.reverse.map evalLetter).prod
            rw [map_inv]
            group
          | inr b =>
            simp [side, hz]
      rw [hrep x, hrep y, heq]

/-- `wordH3` is injective on `G0 ⧸ H3`. -/
lemma wordH3_injective : Function.Injective wordH3 := by
  intro q₁ q₂ heq
  induction q₁ using QuotientGroup.induction_on with
  | H x =>
    induction q₂ using QuotientGroup.induction_on with
    | H y =>
      rw [wordH3_mk, wordH3_mk] at heq
      have hrep : ∀ z : G0, (z : G0 ⧸ H3) =
          (((stripEnd true (toWord z).toList).map evalLetter).prod : G0 ⧸ H3) := by
        intro z
        have hz : z = ((toWord z).toList.map evalLetter).prod := (ofWord_toWord z).symm
        rcases hrev : (toWord z).toList.reverse with _ | ⟨last, pRev⟩
        · have hnil : (toWord z).toList = [] := List.reverse_eq_nil_iff.mp hrev
          rw [hnil] at hz ⊢
          simp [stripEnd, hz]
        · have hlist : (toWord z).toList = pRev.reverse ++ [last] := by
            have := congrArg List.reverse hrev; simpa using this
          rw [hlist] at hz ⊢
          rw [stripEnd_append_singleton]
          cases last with
          | inr b =>
            simp only [side, ↓reduceIte]
            apply QuotientGroup.eq.mpr
            rw [hz, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
            refine ⟨b⁻¹, ?_⟩
            change Monoid.Coprod.inr b⁻¹ =
              ((pRev.reverse.map evalLetter).prod * Monoid.Coprod.inr b)⁻¹ *
                (pRev.reverse.map evalLetter).prod
            rw [map_inv]
            group
          | inl a =>
            simp [side, hz]
      rw [hrep x, hrep y, heq]

/-- Depth of a vertex in the Bass–Serre tree rooted at `bsRoot`. -/
def wordDepth (isRight : Bool) (l : List (C2 ⊕ C3)) : ℕ :=
  match l.head? with
  | none => if isRight then 1 else 0
  | some (.inl _) => l.length
  | some (.inr _) => l.length + 1

/-- Depth function on `BSVert`. -/
noncomputable def bsDepth : BSVert → ℕ
  | .inl q => wordDepth false (wordH2 q)
  | .inr q => wordDepth true (wordH3 q)

lemma wordDepth_append_singleton_inl (p : List (C2 ⊕ C3)) (a : C2) :
    wordDepth true (p ++ [.inl a]) = wordDepth false p + 1 := by
  cases p with
  | nil => simp [wordDepth]
  | cons c t => cases c <;> simp [wordDepth]

lemma wordDepth_append_singleton_inr (p : List (C2 ⊕ C3)) (b : C3) :
    wordDepth false (p ++ [.inr b]) = wordDepth true p + 1 := by
  cases p with
  | nil => simp [wordDepth]
  | cons c t => cases c <;> simp [wordDepth]

lemma bsDepth_root : bsDepth bsRoot = 0 := by
  rw [bsRoot, bsDepth, wordH2_one]; rfl

lemma bsDepth_pos_of_ne_root (v : BSVert) (hv : v ≠ bsRoot) : 0 < bsDepth v := by
  cases v with
  | inr q =>
    change 0 < wordDepth true (wordH3 q)
    cases h : wordH3 q with
    | nil => simp [wordDepth]
    | cons c t => cases c <;> simp [wordDepth]
  | inl q =>
    have hne : wordH2 q ≠ [] := by
      intro hnil
      apply hv
      simp only [bsRoot]
      congr 1
      exact wordH2_injective (hnil.trans wordH2_one.symm)
    change 0 < wordDepth false (wordH2 q)
    cases h : wordH2 q with
    | nil => exact (hne h).elim
    | cons c t => cases c <;> simp [wordDepth]

/-- On any edge `(inl (x H2), inr (x H3))`, the two endpoints have depths differing by `1`. -/
lemma bsDepth_edge_cases (x : G0) :
    (bsDepth (.inl (x : G0 ⧸ H2)) + 1 = bsDepth (.inr (x : G0 ⧸ H3)) ∧
      ((wordH2 (x : G0 ⧸ H2) = [] ∧ wordH3 (x : G0 ⧸ H3) = []) ∨
        ∃ a : C2, wordH3 (x : G0 ⧸ H3) = wordH2 (x : G0 ⧸ H2) ++ [.inl a])) ∨
    (bsDepth (.inr (x : G0 ⧸ H3)) + 1 = bsDepth (.inl (x : G0 ⧸ H2)) ∧
      ∃ b : C3, wordH2 (x : G0 ⧸ H2) = wordH3 (x : G0 ⧸ H3) ++ [.inr b]) := by
  simp only [bsDepth, wordH2_mk, wordH3_mk]
  rcases hrev : (toWord x).toList.reverse with _ | ⟨last, pRev⟩
  · have hnil : (toWord x).toList = [] := List.reverse_eq_nil_iff.mp hrev
    left
    refine ⟨by simp [hnil, stripEnd, wordDepth],
      Or.inl ⟨by simp [hnil, stripEnd], by simp [hnil, stripEnd]⟩⟩
  · have hlist : (toWord x).toList = pRev.reverse ++ [last] := by
      have := congrArg List.reverse hrev; simpa using this
    rw [hlist]
    cases last with
    | inl a =>
      left
      refine ⟨by simp [stripEnd_append_singleton, side, wordDepth_append_singleton_inl],
        Or.inr ⟨a, by simp [stripEnd_append_singleton, side]⟩⟩
    | inr b =>
      right
      refine ⟨by simp [stripEnd_append_singleton, side, wordDepth_append_singleton_inr],
        ⟨b, by simp [stripEnd_append_singleton, side]⟩⟩

/-- The bipartite Bass–Serre graph `bsGraph` of `C₂ ∗ C₃` is a tree. -/
theorem bsGraph_isTree : bsGraph.IsTree := by
  apply isTree_of_unique_smaller_neighbor bsGraph bsRoot bsDepth
    bsDepth_root bsDepth_pos_of_ne_root
  · intro u v hadj
    rcases hadj with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
    · rcases bsDepth_edge_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · rcases bsDepth_edge_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  · intro v hv
    cases v with
    | inl q =>
      induction q using QuotientGroup.induction_on with
      | H x =>
        have hne : wordH2 (x : G0 ⧸ H2) ≠ [] := by
          intro hnil
          apply hv
          simp only [bsRoot]
          congr 1
          exact wordH2_injective (hnil.trans wordH2_one.symm)
        set l := stripEnd false (toWord x).toList
        have hl_ne : l ≠ [] := hne
        have hl_sub : l = (toWord x).toList ∨ l = (toWord x).toList.dropLast := by
          unfold l stripEnd
          cases hgl : (toWord x).toList.getLast? with
          | none =>
            left
            exact (List.getLast?_eq_none_iff.mp hgl).symm
          | some c => by_cases hc : side c = false <;> simp [hc]
        rcases hrev : l.reverse with _ | ⟨last, pRev⟩
        · exact (hl_ne (List.reverse_eq_nil_iff.mp hrev)).elim
        have hl_eq : l = pRev.reverse ++ [last] := by
          have := congrArg List.reverse hrev; simpa using this
        have hlast_inr : ∃ b : C3, last = .inr b := by
          cases last with
          | inr b => exact ⟨b, rfl⟩
          | inl a =>
            exfalso
            rcases hrevx : (toWord x).toList.reverse with _ | ⟨lx, pxRev⟩
            · have hnil : (toWord x).toList = [] := List.reverse_eq_nil_iff.mp hrevx
              have : l = [] := by simp [l, hnil, stripEnd]
              exact hl_ne this
            · have hx_eq : (toWord x).toList = pxRev.reverse ++ [lx] := by
                have := congrArg List.reverse hrevx; simpa using this
              have hl_alt :
                  l = if side lx = false then pxRev.reverse else pxRev.reverse ++ [lx] := by
                simp [l, hx_eq, stripEnd_append_singleton]
              cases lx with
              | inr b =>
                simp only [side, Bool.true_eq_false, ↓reduceIte] at hl_alt
                have : (pRev.reverse ++ [Sum.inl a]).getLast? =
                    (pxRev.reverse ++ [Sum.inr b]).getLast? := by
                  rw [← hl_eq, hl_alt]
                simp at this
              | inl a₀ =>
                simp only [side, ↓reduceIte] at hl_alt
                have hchain := hx_eq ▸ (toWord x).alt
                have hgl : pxRev.reverse.getLast? = some (.inl a) := by
                  rw [← hl_alt, hl_eq]; simp
                have hrel := isChain_rel_append hchain hgl rfl
                simp [side] at hrel
        obtain ⟨b, rfl⟩ := hlast_inr
        have hl_nt : ∀ c ∈ l, isNonTriv c := by
          intro c hc
          rcases hl_sub with h | h
          · exact (toWord x).nontriv c (h ▸ hc)
          · exact (toWord x).nontriv c (List.dropLast_subset _ (h ▸ hc))
        have hl_chain : l.IsChain (fun u v ↦ side u ≠ side v) := by
          rcases hl_sub with h | h
          · rw [h]; exact (toWord x).alt
          · obtain ⟨t, ht⟩ := List.dropLast_prefix (toWord x).toList
            have hchain :
                ((toWord x).toList.dropLast ++ t).IsChain (fun u v ↦ side u ≠ side v) := by
              rw [ht]; exact (toWord x).alt
            rw [h]
            exact isChain_left_of_append hchain
        let wl : ReducedWord C2 C3 := ⟨l, hl_nt, hl_chain⟩
        set x₀ : G0 := ofWord wl
        have hx₀_eq : (x₀ : G0 ⧸ H2) = (x : G0 ⧸ H2) := by
          apply wordH2_injective
          rw [wordH2_mk, wordH2_mk]
          change stripEnd false (toWord (ofWord wl)).toList = l
          rw [toWord_ofWord]
          change stripEnd false l = l
          rw [hl_eq, stripEnd_append_singleton]; simp [side]
        refine ⟨.inr (x₀ : G0 ⧸ H3), ⟨?_, ?_⟩, ?_⟩
        · exact Or.inl ⟨x₀, congrArg Sum.inl hx₀_eq.symm, rfl⟩
        · rw [← hx₀_eq]
          rcases bsDepth_edge_cases x₀ with ⟨_, hor⟩ | ⟨h, _⟩
          · exfalso
            have htw : (toWord x₀).toList = pRev.reverse ++ [.inr b] := by
              rw [show x₀ = ofWord wl from rfl, toWord_ofWord]; exact hl_eq
            rcases hor with ⟨h0, _⟩ | ⟨a, h1⟩
            · rw [wordH2_mk, htw, stripEnd_append_singleton] at h0
              simp [side] at h0
            · rw [wordH2_mk, wordH3_mk, htw, stripEnd_append_singleton,
                stripEnd_append_singleton] at h1
              simp only [side, ↓reduceIte, Bool.true_eq_false] at h1
              have hlen := congrArg List.length h1
              simp at hlen
          · omega
        · intro u ⟨hadj, hlt⟩
          rcases hadj with ⟨y, hy1, rfl⟩ | ⟨y, hy1, _⟩
          · have hy_q : (y : G0 ⧸ H2) = (x : G0 ⧸ H2) := (Sum.inl.inj hy1).symm
            rcases bsDepth_edge_cases y with ⟨hgt, _⟩ | ⟨_, ⟨b', hb'⟩⟩
            · rw [hy_q] at hgt; omega
            · congr 1
              apply wordH3_injective
              have hwy2 : wordH2 (y : G0 ⧸ H2) = pRev.reverse ++ [.inr b] := by
                rw [hy_q, wordH2_mk]; exact hl_eq
              have heq_app : wordH3 (y : G0 ⧸ H3) ++ [.inr b'] = pRev.reverse ++ [.inr b] :=
                hb'.symm.trans hwy2
              have hwy3 : wordH3 (y : G0 ⧸ H3) = pRev.reverse := List.append_inj_left' heq_app rfl
              have hwx03 : wordH3 (x₀ : G0 ⧸ H3) = pRev.reverse := by
                rw [wordH3_mk]
                change stripEnd true (toWord (ofWord wl)).toList = pRev.reverse
                rw [toWord_ofWord]
                change stripEnd true l = pRev.reverse
                rw [hl_eq, stripEnd_append_singleton]; simp [side]
              exact hwy3.trans hwx03.symm
          · simp at hy1
    | inr q =>
      induction q using QuotientGroup.induction_on with
      | H x =>
        set l := stripEnd true (toWord x).toList
        have hl_sub : l = (toWord x).toList ∨ l = (toWord x).toList.dropLast := by
          unfold l stripEnd
          cases hgl : (toWord x).toList.getLast? with
          | none =>
            left
            exact (List.getLast?_eq_none_iff.mp hgl).symm
          | some c => by_cases hc : side c = true <;> simp [hc]
        have hl_nt : ∀ c ∈ l, isNonTriv c := by
          intro c hc
          rcases hl_sub with h | h
          · exact (toWord x).nontriv c (h ▸ hc)
          · exact (toWord x).nontriv c (List.dropLast_subset _ (h ▸ hc))
        have hl_chain : l.IsChain (fun u v ↦ side u ≠ side v) := by
          rcases hl_sub with h | h
          · rw [h]; exact (toWord x).alt
          · obtain ⟨t, ht⟩ := List.dropLast_prefix (toWord x).toList
            have hchain :
                ((toWord x).toList.dropLast ++ t).IsChain (fun u v ↦ side u ≠ side v) := by
              rw [ht]; exact (toWord x).alt
            rw [h]
            exact isChain_left_of_append hchain
        let wl : ReducedWord C2 C3 := ⟨l, hl_nt, hl_chain⟩
        set x₀ : G0 := ofWord wl
        rcases hrev : l.reverse with _ | ⟨last, pRev⟩
        · have hnil : l = [] := List.reverse_eq_nil_iff.mp hrev
          have hx₀_1 : x₀ = 1 := by
            have : wl = emptyWord := ReducedWord.ext hnil
            rw [show x₀ = ofWord wl from rfl, this]; rfl
          have hx₀_eq : (x₀ : G0 ⧸ H3) = (x : G0 ⧸ H3) := by
            apply wordH3_injective
            rw [wordH3_mk, wordH3_mk]
            change stripEnd true (toWord (ofWord wl)).toList = l
            rw [toWord_ofWord]
            change stripEnd true l = l
            rw [hnil]; rfl
          refine ⟨bsRoot, ⟨?_, ?_⟩, ?_⟩
          · exact Or.inr ⟨1, by rw [← hx₀_eq, hx₀_1], rfl⟩
          · rw [bsDepth_root]
            exact bsDepth_pos_of_ne_root _ (by simp [bsRoot])
          · intro u ⟨hadj, hlt⟩
            rcases hadj with ⟨y, hy1, _⟩ | ⟨y, hy1, rfl⟩
            · simp at hy1
            have hy_q : (y : G0 ⧸ H3) = (x : G0 ⧸ H3) := (Sum.inr.inj hy1).symm
            rcases bsDepth_edge_cases y with ⟨_, hor⟩ | ⟨hgt, _⟩
            · rcases hor with ⟨h0, _⟩ | ⟨a, h1⟩
              · simp only [bsRoot]
                congr 1
                exact wordH2_injective (h0.trans wordH2_one.symm)
              · rw [hy_q] at h1
                have : l = wordH2 (y : G0 ⧸ H2) ++ [.inl a] := h1
                rw [hnil] at this
                have hlen := congrArg List.length this
                simp at hlen
            · rw [hy_q] at hgt; omega
        · have hl_eq : l = pRev.reverse ++ [last] := by
            have := congrArg List.reverse hrev; simpa using this
          have hlast_inl : ∃ a : C2, last = .inl a := by
            cases last with
            | inl a => exact ⟨a, rfl⟩
            | inr b =>
              exfalso
              rcases hrevx : (toWord x).toList.reverse with _ | ⟨lx, pxRev⟩
              · have hnil : (toWord x).toList = [] := List.reverse_eq_nil_iff.mp hrevx
                have : l = [] := by simp [l, hnil, stripEnd]
                rw [hl_eq] at this; simp at this
              · have hx_eq : (toWord x).toList = pxRev.reverse ++ [lx] := by
                  have := congrArg List.reverse hrevx; simpa using this
                have hl_alt :
                    l = if side lx = true then pxRev.reverse else pxRev.reverse ++ [lx] := by
                  simp [l, hx_eq, stripEnd_append_singleton]
                cases lx with
                | inl a =>
                  simp only [side, Bool.false_eq_true, ↓reduceIte] at hl_alt
                  have : (pRev.reverse ++ [Sum.inr b]).getLast? =
                      (pxRev.reverse ++ [Sum.inl a]).getLast? := by
                    rw [← hl_eq, hl_alt]
                  simp at this
                | inr b₀ =>
                  simp only [side, ↓reduceIte] at hl_alt
                  have hchain := hx_eq ▸ (toWord x).alt
                  have hgl : pxRev.reverse.getLast? = some (.inr b) := by
                    rw [← hl_alt, hl_eq]; simp
                  have hrel := isChain_rel_append hchain hgl rfl
                  simp [side] at hrel
          obtain ⟨a, rfl⟩ := hlast_inl
          have hx₀_eq : (x₀ : G0 ⧸ H3) = (x : G0 ⧸ H3) := by
            apply wordH3_injective
            rw [wordH3_mk, wordH3_mk]
            change stripEnd true (toWord (ofWord wl)).toList = l
            rw [toWord_ofWord]
            change stripEnd true l = l
            rw [hl_eq, stripEnd_append_singleton]; simp [side]
          refine ⟨.inl (x₀ : G0 ⧸ H2), ⟨?_, ?_⟩, ?_⟩
          · exact Or.inr ⟨x₀, congrArg Sum.inr hx₀_eq.symm, rfl⟩
          · rw [← hx₀_eq]
            rcases bsDepth_edge_cases x₀ with ⟨h, _⟩ | ⟨_, ⟨b, hb⟩⟩
            · omega
            · exfalso
              have htw : (toWord x₀).toList = pRev.reverse ++ [.inl a] := by
                rw [show x₀ = ofWord wl from rfl, toWord_ofWord]; exact hl_eq
              rw [wordH2_mk, wordH3_mk, htw, stripEnd_append_singleton,
                stripEnd_append_singleton] at hb
              simp only [side, ↓reduceIte, Bool.false_eq_true] at hb
              have hlen := congrArg List.length hb
              simp at hlen
          · intro u ⟨hadj, hlt⟩
            rcases hadj with ⟨y, hy1, _⟩ | ⟨y, hy1, rfl⟩
            · simp at hy1
            have hy_q : (y : G0 ⧸ H3) = (x : G0 ⧸ H3) := (Sum.inr.inj hy1).symm
            rcases bsDepth_edge_cases y with ⟨_, hor⟩ | ⟨hgt, _⟩
            · rcases hor with ⟨_, h0⟩ | ⟨a', ha'⟩
              · rw [hy_q] at h0
                have : l = [] := h0
                rw [hl_eq] at this; simp at this
              · congr 1
                apply wordH2_injective
                have hwy3 : wordH3 (y : G0 ⧸ H3) = pRev.reverse ++ [.inl a] := by
                  rw [hy_q, wordH3_mk]; exact hl_eq
                have heq_app : wordH2 (y : G0 ⧸ H2) ++ [.inl a'] = pRev.reverse ++ [.inl a] :=
                  ha'.symm.trans hwy3
                have hwy2 : wordH2 (y : G0 ⧸ H2) = pRev.reverse := List.append_inj_left' heq_app rfl
                have hwx02 : wordH2 (x₀ : G0 ⧸ H2) = pRev.reverse := by
                  rw [wordH2_mk]
                  change stripEnd false (toWord (ofWord wl)).toList = pRev.reverse
                  rw [toWord_ofWord]
                  change stripEnd false l = pRev.reverse
                  rw [hl_eq, stripEnd_append_singleton]; simp [side]
                exact hwy2.trans hwx02.symm
            · rw [hy_q] at hgt; omega

/-- `PGLModel` acts on `bsGraph` without edge inversions (since the action preserves the
bipartition `inl / inr`). -/
lemma pglModel_treeAction : IsTreeActionWithoutInversions (G := PGLModel) bsGraph := by
  refine ⟨bsGraph_isTree, ?_, ?_⟩
  · intro m u v hadj
    cases m with | mk g b =>
    rcases hadj with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
    · left
      refine ⟨g * (if b then sigmaG0 x else x), ?_, ?_⟩
      · cases b <;> rfl
      · cases b <;> rfl
    · right
      refine ⟨g * (if b then sigmaG0 x else x), ?_, ?_⟩
      · cases b <;> rfl
      · cases b <;> rfl
  · intro m u v hadj ⟨h1, _⟩
    rcases hadj with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ <;> simp at h1

/-! ### Stabilizer cardinalities in `PGLModel` -/

lemma natCard_H2 : Nat.card H2 = 2 := by
  have he : C2 ≃ H2 := Equiv.ofBijective (fun a ↦ ⟨Monoid.Coprod.inl a, ⟨a, rfl⟩⟩)
    ⟨fun a b h ↦ Monoid.Coprod.inl_injective (congrArg Subtype.val h),
     fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩
  rw [Nat.card_congr he.symm, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

lemma natCard_H3 : Nat.card H3 = 3 := by
  have he : C3 ≃ H3 := Equiv.ofBijective (fun b ↦ ⟨Monoid.Coprod.inr b, ⟨b, rfl⟩⟩)
    ⟨fun a b h ↦ Monoid.Coprod.inr_injective (congrArg Subtype.val h),
     fun ⟨_, b, hb⟩ ↦ ⟨b, Subtype.ext hb⟩⟩
  rw [Nat.card_congr he.symm, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

lemma pglModel_stab_root :
    Nat.card (MulAction.stabilizer PGLModel bsRoot) = 4 ∧
    Finite (MulAction.stabilizer PGLModel bsRoot) := by
  have hmem : ∀ m : PGLModel, m ∈ MulAction.stabilizer PGLModel bsRoot ↔ m.g ∈ H2 := by
    intro m
    change (m • bsRoot = bsRoot) ↔ m.g ∈ H2
    have h1 : sigmaH2 ((1 : G0) : G0 ⧸ H2) = ((1 : G0) : G0 ⧸ H2) := by
      rw [sigmaH2_mk, map_one]
    cases m with | mk g b =>
    cases b <;>
      simp [bsRoot, h1, show g • ((1 : G0) : G0 ⧸ H2) = (g : G0 ⧸ H2) from by
        change ((g * 1 : G0) : G0 ⧸ H2) = (g : G0 ⧸ H2); rw [mul_one],
        mk_eq_mk_one_iff]
  have he : MulAction.stabilizer PGLModel bsRoot ≃ H2 × Bool :=
    { toFun := fun m ↦ (⟨m.1.g, (hmem m.1).mp m.2⟩, m.1.flip)
      invFun := fun p ↦ ⟨⟨p.1.1, p.2⟩, (hmem ⟨p.1.1, p.2⟩).mpr p.1.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hfinH2 : Finite H2 := Nat.finite_of_card_ne_zero (by rw [natCard_H2]; omega)
  have hfin : Finite (MulAction.stabilizer PGLModel bsRoot) := Finite.of_equiv _ he.symm
  refine ⟨?_, hfin⟩
  rw [Nat.card_congr he, Nat.card_prod, natCard_H2, Nat.card_eq_fintype_card, Fintype.card_bool]

lemma pglModel_stab_baseR :
    Nat.card (MulAction.stabilizer PGLModel bsBaseR) = 6 ∧
    Finite (MulAction.stabilizer PGLModel bsBaseR) := by
  have hmem : ∀ m : PGLModel, m ∈ MulAction.stabilizer PGLModel bsBaseR ↔ m.g ∈ H3 := by
    intro m
    change (m • bsBaseR = bsBaseR) ↔ m.g ∈ H3
    have h1 : sigmaH3 ((1 : G0) : G0 ⧸ H3) = ((1 : G0) : G0 ⧸ H3) := by
      rw [sigmaH3_mk, map_one]
    cases m with | mk g b =>
    cases b <;>
      simp [bsBaseR, h1, show g • ((1 : G0) : G0 ⧸ H3) = (g : G0 ⧸ H3) from by
        change ((g * 1 : G0) : G0 ⧸ H3) = (g : G0 ⧸ H3); rw [mul_one],
        mk_eq_mk_one_iff]
  have he : MulAction.stabilizer PGLModel bsBaseR ≃ H3 × Bool :=
    { toFun := fun m ↦ (⟨m.1.g, (hmem m.1).mp m.2⟩, m.1.flip)
      invFun := fun p ↦ ⟨⟨p.1.1, p.2⟩, (hmem ⟨p.1.1, p.2⟩).mpr p.1.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hfinH3 : Finite H3 := Nat.finite_of_card_ne_zero (by rw [natCard_H3]; omega)
  have hfin : Finite (MulAction.stabilizer PGLModel bsBaseR) := Finite.of_equiv _ he.symm
  refine ⟨?_, hfin⟩
  rw [Nat.card_congr he, Nat.card_prod, natCard_H3, Nat.card_eq_fintype_card, Fintype.card_bool]

end BassSerreTree

end KappaGeom.Proved
