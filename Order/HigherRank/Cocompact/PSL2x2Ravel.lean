module

public import Order.HigherRank.Cocompact.Statement
public import Order.HigherRank.Cocompact.PSL2x2RavelData
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Explicit ravel and non-diffuseness of `PSL2x2Lattice`

Translates the kernel-checked integer certificate `RavelData.ravelTree_valid` into the headline
theorems `psl2x2Lattice_exists_ravel` and `psl2x2Lattice_not_diffuse`.
-/

@[expose] public section

namespace Collision.Cocompact.Proof

open Collision.Cocompact.RavelData

/-- Interpret a `RavelNode` as an element of `QuatOrder`. -/
private def nodeToQuat (q : RavelNode) : QuatOrder :=
  ⟨⟨q.a0, q.b0⟩, ⟨q.a1, q.b1⟩, ⟨q.a2, q.b2⟩, ⟨q.a3, q.b3⟩⟩

private lemma star_mul_self_eq_self_mul_star (x : QuatOrder) :
    star x * x = x * star x := by
  apply QuaternionAlgebra.ext <;> simp <;> ring

private lemma nodeToQuat_norm_eq_one {q : RavelNode} (h : rawNormIsOne q = true) :
    nodeToQuat q * star (nodeToQuat q) = 1 := by
  simp only [rawNormIsOne, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hre, him⟩ := h
  apply QuaternionAlgebra.ext
  · apply QuadraticAlgebra.ext
    · simp only [nodeToQuat, QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star,
        QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star,
        QuaternionAlgebra.re_one, QuadraticAlgebra.re_add, QuadraticAlgebra.re_sub,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.re_zero,
        QuadraticAlgebra.re_one, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_add,
        QuadraticAlgebra.im_mul, QuadraticAlgebra.im_neg,
        QuadraticAlgebra.im_zero, QuadraticAlgebra.im_ofNat]
      linarith
    · simp only [nodeToQuat, QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star,
        QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star,
        QuaternionAlgebra.re_one, QuadraticAlgebra.re_add,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.re_zero,
        QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_add,
        QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_neg,
        QuadraticAlgebra.im_zero, QuadraticAlgebra.im_one, QuadraticAlgebra.im_ofNat]
      linarith
  · simp only [QuaternionAlgebra.imI_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
      QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, QuaternionAlgebra.imI_one]
    ring
  · simp only [QuaternionAlgebra.imJ_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
      QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, QuaternionAlgebra.imJ_one]
    ring
  · simp only [QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
      QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, QuaternionAlgebra.imK_one]
    ring

private lemma rawMul_spec (x y : QuatOrder) :
    rawMul x.re.re x.re.im x.imI.re x.imI.im x.imJ.re x.imJ.im x.imK.re x.imK.im
      y.re.re y.re.im y.imI.re y.imI.im y.imJ.re y.imJ.im y.imK.re y.imK.im =
    ((x * y).re.re, (x * y).re.im, (x * y).imI.re, (x * y).imI.im,
     (x * y).imJ.re, (x * y).imJ.im, (x * y).imK.re, (x * y).imK.im) := by
  simp only [rawMul, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
    QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
    QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
    QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero,
    QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat,
    Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

private lemma nodeToQuat_midpoint {a b c : RavelNode} {neg : Bool}
    (h : rawMidpointOk a b c neg = true) :
    nodeToQuat a ≠ nodeToQuat b ∧ nodeToQuat a ≠ -nodeToQuat b ∧
      nodeToQuat a * star (nodeToQuat b) * nodeToQuat a =
        if neg then -nodeToQuat c else nodeToQuat c := by
  unfold rawMidpointOk at h
  have hmul1 :
      rawMul a.a0 a.b0 a.a1 a.b1 a.a2 a.b2 a.a3 a.b3
        b.a0 b.b0 (-b.a1) (-b.b1) (-b.a2) (-b.b2) (-b.a3) (-b.b3) =
      ((nodeToQuat a * star (nodeToQuat b)).re.re,
       (nodeToQuat a * star (nodeToQuat b)).re.im,
       (nodeToQuat a * star (nodeToQuat b)).imI.re,
       (nodeToQuat a * star (nodeToQuat b)).imI.im,
       (nodeToQuat a * star (nodeToQuat b)).imJ.re,
       (nodeToQuat a * star (nodeToQuat b)).imJ.im,
       (nodeToQuat a * star (nodeToQuat b)).imK.re,
       (nodeToQuat a * star (nodeToQuat b)).imK.im) := by
    simpa [nodeToQuat] using rawMul_spec (nodeToQuat a) (star (nodeToQuat b))
  have hmul2 :
      rawMul (nodeToQuat a * star (nodeToQuat b)).re.re
        (nodeToQuat a * star (nodeToQuat b)).re.im
        (nodeToQuat a * star (nodeToQuat b)).imI.re
        (nodeToQuat a * star (nodeToQuat b)).imI.im
        (nodeToQuat a * star (nodeToQuat b)).imJ.re
        (nodeToQuat a * star (nodeToQuat b)).imJ.im
        (nodeToQuat a * star (nodeToQuat b)).imK.re
        (nodeToQuat a * star (nodeToQuat b)).imK.im
        a.a0 a.b0 a.a1 a.b1 a.a2 a.b2 a.a3 a.b3 =
      ((nodeToQuat a * star (nodeToQuat b) * nodeToQuat a).re.re,
       (nodeToQuat a * star (nodeToQuat b) * nodeToQuat a).re.im,
       (nodeToQuat a * star (nodeToQuat b) * nodeToQuat a).imI.re,
       (nodeToQuat a * star (nodeToQuat b) * nodeToQuat a).imI.im,
       (nodeToQuat a * star (nodeToQuat b) * nodeToQuat a).imJ.re,
       (nodeToQuat a * star (nodeToQuat b) * nodeToQuat a).imJ.im,
       (nodeToQuat a * star (nodeToQuat b) * nodeToQuat a).imK.re,
       (nodeToQuat a * star (nodeToQuat b) * nodeToQuat a).imK.im) :=
    rawMul_spec (nodeToQuat a * star (nodeToQuat b)) (nodeToQuat a)
  simp only [hmul1, hmul2, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hnePos, hneNeg⟩, h0a⟩, h0b⟩, h1a⟩, h1b⟩, h2a⟩, h2b⟩, h3a⟩, h3b⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have : a.a0 = b.a0 ∧ a.b0 = b.b0 ∧ a.a1 = b.a1 ∧ a.b1 = b.b1 ∧
        a.a2 = b.a2 ∧ a.b2 = b.b2 ∧ a.a3 = b.a3 ∧ a.b3 = b.b3 := by
      simp only [nodeToQuat, QuaternionAlgebra.mk.injEq, QuadraticAlgebra.mk.injEq] at heq
      tauto
    tauto
  · intro heq
    have : a.a0 = -b.a0 ∧ a.b0 = -b.b0 ∧ a.a1 = -b.a1 ∧ a.b1 = -b.b1 ∧
        a.a2 = -b.a2 ∧ a.b2 = -b.b2 ∧ a.a3 = -b.a3 ∧ a.b3 = -b.b3 := by
      simp only [nodeToQuat, QuaternionAlgebra.neg_mk, QuadraticAlgebra.neg_mk,
        QuaternionAlgebra.mk.injEq, QuadraticAlgebra.mk.injEq] at heq
      tauto
    tauto
  · cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at h0a h0b h1a h1b h2a h2b h3a h3b ⊢
      ext <;> assumption
    · simp only [↓reduceIte, neg_one_mul] at h0a h0b h1a h1b h2a h2b h3a h3b ⊢
      apply QuaternionAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
        simp only [QuaternionAlgebra.re_neg, QuaternionAlgebra.imI_neg,
          QuaternionAlgebra.imJ_neg, QuaternionAlgebra.imK_neg,
          QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg] <;>
        assumption

/-- Lift a norm-one `RavelNode` into `QuatNormOne`. -/
private def nodeToNormOne (q : RavelNode) (h : rawNormIsOne q = true) : QuatNormOne :=
  let h1 : nodeToQuat q * star (nodeToQuat q) = 1 := nodeToQuat_norm_eq_one h
  ⟨⟨nodeToQuat q, star (nodeToQuat q), h1, (star_mul_self_eq_self_mul_star _).trans h1⟩, h1⟩

/-- Lift a norm-one `RavelNode` into `PSL2x2Lattice = QuatNormOne ⧸ centralSign`. -/
private def nodeToLattice (q : RavelNode) (h : rawNormIsOne q = true) : PSL2x2Lattice :=
  QuotientGroup.mk (nodeToNormOne q h)

private lemma ravelTree_toList_length (t : RavelTree) : t.toList.length = t.size := by
  induction t with
  | empty => rfl
  | node v l r ihl ihr =>
    simp [RavelTree.toList, RavelTree.size, ihl, ihr]
    omega

private lemma ravelTree_get?_mem_toList :
    ∀ (t : RavelTree) (n : ℕ) (v : RavelNode), t.get? n = some v → v ∈ t.toList
  | .empty, _, _, h => by simp [RavelTree.get?] at h
  | .node w l r, n, v, h => by
    unfold RavelTree.get? at h
    split_ifs at h with h0 h1
    · injection h with hEq
      subst hEq
      simp [RavelTree.toList]
    · have hl := ravelTree_get?_mem_toList l (n / 2) v h
      simp [RavelTree.toList, hl]
    · have hr := ravelTree_get?_mem_toList r ((n - 1) / 2) v h
      simp [RavelTree.toList, hr]

private lemma checkSubtree_mem {t s : RavelTree} (hs : checkSubtree t s = true) :
    ∀ e ∈ s.toList, checkEntry t e = true := by
  induction s with
  | empty => intro e he; simp [RavelTree.toList] at he
  | node v l r ihl ihr =>
    simp only [checkSubtree, Bool.and_eq_true] at hs
    intro e he
    simp only [RavelTree.toList, List.mem_cons, List.mem_append] at he
    rcases he with rfl | hl | hr
    · exact hs.1.1
    · exact ihl hs.1.2 e hl
    · exact ihr hs.2 e hr

private lemma mem_centralSign_eq_pm {x : QuatNormOne} (hx : x ∈ centralSign) :
    x.1.1 = 1 ∨ x.1.1 = -1 := by
  rw [centralSign, Subgroup.mem_closure_singleton] at hx
  obtain ⟨k, hk⟩ := hx
  have hsq : negOneNormOne ^ (2 : ℤ) = 1 := by
    rw [zpow_two]
    apply Subtype.ext; apply Units.ext
    change (-1 : QuatOrder) * (-1 : QuatOrder) = 1
    simp
  have hmod : negOneNormOne ^ k = negOneNormOne ^ (k % 2) := by
    conv_lhs => rw [← Int.mul_ediv_add_emod k 2]
    rw [zpow_add, zpow_mul, hsq, one_zpow, one_mul]
  rw [hmod] at hk
  have hlt : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hlt with h | h
  · left
    rw [h, zpow_zero] at hk
    rw [← hk]
    rfl
  · right
    rw [h, zpow_one] at hk
    rw [← hk]
    rfl

private lemma nodeToLattice_ne {a b : RavelNode} (ha : rawNormIsOne a = true)
    (hb : rawNormIsOne b = true) (hne1 : nodeToQuat a ≠ nodeToQuat b)
    (hne2 : nodeToQuat a ≠ -nodeToQuat b) :
    nodeToLattice b hb * (nodeToLattice a ha)⁻¹ ≠ 1 := by
  intro h1
  have hmem : nodeToNormOne b hb * (nodeToNormOne a ha)⁻¹ ∈ centralSign := by
    rw [← QuotientGroup.eq_one_iff]
    simpa [nodeToLattice] using h1
  have hinv : ((nodeToNormOne a ha)⁻¹).1.1 * (nodeToNormOne a ha).1.1 = 1 :=
    (nodeToNormOne a ha).1.inv_mul
  rcases mem_centralSign_eq_pm hmem with heq | heq
  · have : (nodeToNormOne b hb).1.1 = (nodeToNormOne a ha).1.1 := by
      have hmul := congrArg (· * (nodeToNormOne a ha).1.1) heq
      change (nodeToNormOne b hb).1.1 * ((nodeToNormOne a ha)⁻¹).1.1 *
        (nodeToNormOne a ha).1.1 = 1 * (nodeToNormOne a ha).1.1 at hmul
      rw [mul_assoc, hinv, mul_one, one_mul] at hmul
      exact hmul
    exact hne1 this.symm
  · have : (nodeToNormOne b hb).1.1 = -(nodeToNormOne a ha).1.1 := by
      have hmul := congrArg (· * (nodeToNormOne a ha).1.1) heq
      change (nodeToNormOne b hb).1.1 * ((nodeToNormOne a ha)⁻¹).1.1 *
        (nodeToNormOne a ha).1.1 = (-1 : QuatOrder) * (nodeToNormOne a ha).1.1 at hmul
      rw [mul_assoc, hinv, mul_one, neg_one_mul] at hmul
      exact hmul
    exact hne2 (by rw [show nodeToQuat b = (nodeToNormOne b hb).1.1 from rfl, this, neg_neg]; rfl)

private lemma nodeToLattice_midpoint_eq {a b c : RavelNode} {neg : Bool}
    (ha : rawNormIsOne a = true) (hb : rawNormIsOne b = true) (hc : rawNormIsOne c = true)
    (heq : nodeToQuat a * star (nodeToQuat b) * nodeToQuat a =
      if neg then -nodeToQuat c else nodeToQuat c) :
    (nodeToLattice b hb * (nodeToLattice a ha)⁻¹)⁻¹ * nodeToLattice a ha = nodeToLattice c hc := by
  have hlhs : (nodeToLattice b hb * (nodeToLattice a ha)⁻¹)⁻¹ * nodeToLattice a ha =
      QuotientGroup.mk (nodeToNormOne a ha * (nodeToNormOne b hb)⁻¹ * nodeToNormOne a ha) := by
    simp [nodeToLattice, mul_assoc]
  rw [hlhs, nodeToLattice]
  have hstar : ((nodeToNormOne b hb)⁻¹).1.1 = star (nodeToQuat b) :=
    Units.inv_eq_of_mul_eq_one_right (nodeToNormOne b hb).2
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte] at heq
    congr 1
    apply Subtype.ext; apply Units.ext
    change nodeToQuat a * ((nodeToNormOne b hb)⁻¹).1.1 * nodeToQuat a = nodeToQuat c
    rw [hstar, heq]
  · simp only [↓reduceIte] at heq
    have hprod : nodeToNormOne a ha * (nodeToNormOne b hb)⁻¹ * nodeToNormOne a ha =
        negOneNormOne * nodeToNormOne c hc := by
      apply Subtype.ext; apply Units.ext
      change nodeToQuat a * ((nodeToNormOne b hb)⁻¹).1.1 * nodeToQuat a =
        (-1 : QuatOrder) * nodeToQuat c
      rw [hstar, heq, neg_one_mul]
    rw [hprod, QuotientGroup.mk_mul]
    have hneg1 : (QuotientGroup.mk negOneNormOne : PSL2x2Lattice) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure rfl)
    rw [hneg1, one_mul]

/-- Breaking both barriers: the torsion-free, projectively net, zero-unipotent, zero-Klein-bottle
cocompact arithmetic lattice `PSL2x2Lattice ≤ PSL₂(ℝ) × PSL₂(ℝ)` contains an explicit ravel of
cardinality at most `1253`. -/
theorem psl2x2Lattice_exists_ravel :
    ∃ A : Finset PSL2x2Lattice, Collision.IsRavel A ∧ A.card ≤ 1253 := by
  classical
  obtain ⟨hne, hsz, hchk⟩ := ravelTree_valid
  have hall : ∀ e ∈ ravelTree.toList, checkEntry ravelTree e = true :=
    checkSubtree_mem hchk
  have hnorm : ∀ e ∈ ravelTree.toList, rawNormIsOne e = true := by
    intro e he
    have h := hall e he
    simp only [checkEntry, Bool.and_eq_true] at h
    exact h.1
  let L : List PSL2x2Lattice :=
    ravelTree.toList.pmap (fun e (he : rawNormIsOne e = true) => nodeToLattice e he) hnorm
  let A : Finset PSL2x2Lattice := L.toFinset
  have hcard : A.card ≤ 1253 := by
    calc A.card ≤ L.length := List.toFinset_card_le L
      _ = ravelTree.toList.length := List.length_pmap
      _ = ravelTree.size := ravelTree_toList_length ravelTree
      _ ≤ 1253 := hsz
  have hAne : A.Nonempty := by
    cases htree : ravelTree with
    | empty => exact (hne htree).elim
    | node v l r =>
      have hv : v ∈ ravelTree.toList := by rw [htree]; simp [RavelTree.toList]
      exact ⟨nodeToLattice v (hnorm v hv),
        List.mem_toFinset.mpr (List.mem_pmap.mpr ⟨v, hv, rfl⟩)⟩
  refine ⟨A, ⟨hAne, ?_⟩, hcard⟩
  intro x hx
  obtain ⟨e, he_mem, rfl⟩ := List.mem_pmap.mp (List.mem_toFinset.mp hx)
  have hce := hall e he_mem
  unfold checkEntry at hce
  simp only [Bool.and_eq_true] at hce
  obtain ⟨_, hmatch⟩ := hce
  cases hj : ravelTree.get? e.j with
  | none => simp [hj] at hmatch
  | some b =>
    cases hk : ravelTree.get? e.k with
    | none => simp [hj, hk] at hmatch
    | some c =>
      simp only [hj, hk] at hmatch
      have hb_mem : b ∈ ravelTree.toList := ravelTree_get?_mem_toList ravelTree e.j b hj
      have hc_mem : c ∈ ravelTree.toList := ravelTree_get?_mem_toList ravelTree e.k c hk
      have hnb := hnorm b hb_mem
      have hnc := hnorm c hc_mem
      have hne_mid := nodeToQuat_midpoint hmatch
      refine ⟨nodeToLattice b hnb * (nodeToLattice e (hnorm e he_mem))⁻¹,
        nodeToLattice_ne (hnorm e he_mem) hnb hne_mid.1 hne_mid.2.1, ?_, ?_⟩
      · rw [inv_mul_cancel_right]
        exact List.mem_toFinset.mpr (List.mem_pmap.mpr ⟨b, hb_mem, rfl⟩)
      · rw [nodeToLattice_midpoint_eq (hnorm e he_mem) hnb hnc hne_mid.2.2]
        exact List.mem_toFinset.mpr (List.mem_pmap.mpr ⟨c, hc_mem, rfl⟩)

/-- Consequently, `PSL2x2Lattice` is not diffuse. -/
theorem psl2x2Lattice_not_diffuse : ¬ Collision.Diffuse PSL2x2Lattice := by
  intro hdiff
  obtain ⟨A, hA, -⟩ := psl2x2Lattice_exists_ravel
  exact (Collision.diffuse_iff_forall_not_isRavel.mp hdiff) A hA

end Collision.Cocompact.Proof
