module

public import Order.Flagship2.TwoGlide
public import Order.UnitGen.AffineModel
public import Order.UnitGen.MultiGlide
public import Order.UnitGen.TreeWidth

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Theorem C: non-solvable linear unit-collision separation (`ℤ²`-by-`C₂ * C₂ * C₂`)

Proves `UnitGen.Proofs.NonSolvable.separation`: the affine subgroup
`UnitGen.NonSolvable.G ≤ Equiv.Perm (Fin 2 → ℤ)` is torsion-free and non-solvable, has collision
capacity `2` (so it fails `UniqueProds` and has `mUnit G ≠ ⊤`), and has only trivial units over
every commutative integral domain `R`. A ping-pong argument on three open cones in `ℝ²` identifies
the linear quotient with `UniversalCoxeter (Fin 3)`, yielding trivial units from the tree-width
criterion with `λ = 7` and `M = 15/7`, failure of `UniqueProds` from two glides, and `κ(G) ≤ 2`
from the index-2 diffuse even-length subgroup.
-/

@[expose] public section

namespace UnitGen.Proofs.NonSolvable

open Finset Flagship2.TwoGlide Matrix UnitGen UnitGen.MultiGlide UnitGen.NonSolvable

universe v

/-! ### Ping-pong on `ℝ²` cones: `⟨mat 0, mat 1, mat 2⟩ ≃* UniversalCoxeter (Fin 3)` -/

private theorem mat_mod2 (i : Fin 3) : (mat i).map (Int.castRingHom (ZMod 2)) = 1 := by
  fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;> decide

private def applyMat (M : Matrix (Fin 2) (Fin 2) ℤ) (v : ℝ × ℝ) : ℝ × ℝ :=
  ((M 0 0 : ℝ) * v.1 + (M 0 1 : ℝ) * v.2, (M 1 0 : ℝ) * v.1 + (M 1 1 : ℝ) * v.2)

private theorem applyMat_mul (M N : Matrix (Fin 2) (Fin 2) ℤ) (v : ℝ × ℝ) :
    applyMat (M * N) v = applyMat M (applyMat N v) := by
  rcases v with ⟨x, y⟩; ext <;> simp [applyMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem applyMat_one (v : ℝ × ℝ) : applyMat 1 v = v := by
  rcases v with ⟨x, y⟩; ext <;> simp [applyMat]

private def inCone : Fin 3 → ℝ × ℝ → Prop
  | 0, (x, y) => 0 < (3 * y - x) * (2 * x - 3 * y)
  | 1, (x, y) => 0 < (3 * y + 4 * x) * (-x - 2 * y)
  | 2, (x, y) => 0 < (2 * y - 3 * x) * (3 * x - y)

private theorem applyMat_cone {i j : Fin 3} (hij : i ≠ j) {v : ℝ × ℝ} (hv : inCone j v) :
    inCone i (applyMat (mat i) v) := by
  rcases v with ⟨x, y⟩
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  all_goals
    simp only [inCone, applyMat, mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_ofNat, Int.cast_neg] at hv ⊢
    rcases mul_pos_iff.mp hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first | exact mul_pos (by linarith) (by linarith) | exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

private def evalMat : UniversalCoxeter (Fin 3) →* Matrix (Fin 2) (Fin 2) ℤ :=
  universalCoxeterLift mat mat_sq

private theorem evalMat_injective : Function.Injective evalMat := by
  have hping : ∀ (l : List (Fin 3)) (hl : l.IsChain (· ≠ ·)) (i : Fin 3) (t : List (Fin 3)),
      l = i :: t → inCone i (applyMat (evalMat (evalRed ⟨l, hl⟩)) (1, 0)) := by
    intro l
    induction l with
    | nil => intro _ _ _ h; cases h
    | cons a s ih =>
      intro hl i t heq; obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      cases s with
      | nil =>
        rw [show evalMat (evalRed ⟨[a], hl⟩) = mat a by simp [evalRed, evalMat]]
        fin_cases a <;> simp [inCone, applyMat, mat] <;> norm_num
      | cons j t' =>
        have hs : (j :: t').IsChain (· ≠ ·) := (List.isChain_cons.mp hl).2
        rw [show evalMat (evalRed ⟨a :: j :: t', hl⟩) = mat a * evalMat (evalRed ⟨j :: t', hs⟩) by
          simp [evalRed, map_mul, evalMat], applyMat_mul]
        exact applyMat_cone (List.isChain_cons_cons.mp hl).1 (ih hs j t' rfl)
  intro x y hxy
  have h1 : evalMat (x⁻¹ * y) = 1 := by
    rw [map_mul, ← hxy, ← map_mul, inv_mul_cancel, map_one]
  by_contra hne
  have hne' : x⁻¹ * y ≠ 1 := fun h ↦ hne (inv_mul_eq_one.mp h)
  cases hl : wordList (x⁻¹ * y) with
  | nil => exact hne' (wordList_injective (by rw [hl, wordList_one]))
  | cons i t =>
    have hcone := hping (wordList (x⁻¹ * y)) (wordList_isChain _) i t hl
    rw [show evalRed ⟨wordList (x⁻¹ * y), wordList_isChain _⟩ = x⁻¹ * y from evalRed_redWordEquiv _,
      h1, applyMat_one] at hcone
    fin_cases i <;> (simp [inCone] at hcone; norm_num at hcone)

/-! ### Projection `proj : NonSolvable.G →* UniversalCoxeter (Fin 3)` and kernel `2ℤ²` -/

private theorem G_le_pullback : NonSolvable.G ≤ affinePullbackSubgroup evalMat := by
  rw [NonSolvable.G, Subgroup.closure_le]
  rintro x (⟨i, rfl⟩ | ⟨v, rfl⟩)
  · exact ⟨affineGlide_mem_congr2Affine (mat_sq i) (mat_axisVec i) (mat_mod2 i), universalGen i, by
      rw [evalMat, universalCoxeterLift_gen]
      exact (permLinPart_eq_of_affine (M := mat i) (t := axisVec i) fun _ ↦ rfl).symm⟩
  · exact ⟨evenTrans_mem_congr2Affine v, 1, by
      rw [map_one]
      exact (permLinPart_eq_of_affine (M := 1) (t := (2 : ℤ) • v) fun y ↦ by
        change y + (2 : ℤ) • v = 1 *ᵥ y + (2 : ℤ) • v; simp).symm⟩

private def genG (i : Fin 3) : NonSolvable.G := ⟨gen i, Subgroup.subset_closure (.inl ⟨i, rfl⟩)⟩
private def transG (v : Fin 2 → ℤ) : NonSolvable.G := ⟨evenTrans v, Subgroup.subset_closure (.inr ⟨v, rfl⟩)⟩

private noncomputable def proj : NonSolvable.G →* UniversalCoxeter (Fin 3) :=
  factorLinProj evalMat evalMat_injective G_le_pullback

private theorem proj_genG (i : Fin 3) : proj (genG i) = universalGen i :=
  evalMat_injective <| by
    rw [proj, evalMat_factorLinProj, evalMat, universalCoxeterLift_gen]
    exact permLinPart_eq_of_affine (M := mat i) (t := axisVec i) fun _ ↦ rfl

private theorem proj_transG (v : Fin 2 → ℤ) : proj (transG v) = 1 :=
  evalMat_injective <| by
    rw [proj, evalMat_factorLinProj, map_one]
    exact permLinPart_eq_of_affine (M := 1) (t := (2 : ℤ) • v) fun y ↦ by
      change y + (2 : ℤ) • v = 1 *ᵥ y + (2 : ℤ) • v; simp

private theorem proj_surjective : Function.Surjective proj := fun w ↦ by
  induction w using universalCoxeter_induction with
  | one => exact ⟨1, map_one proj⟩
  | gen i => exact ⟨genG i, proj_genG i⟩
  | mul x y ihx ihy => obtain ⟨a, rfl⟩ := ihx; obtain ⟨b, rfl⟩ := ihy; exact ⟨a * b, map_mul proj a b⟩

private def mod2Coxeter : UniversalCoxeter (Fin 3) →* Multiplicative (Fin 2 → ZMod 2) :=
  universalCoxeterLift (fun i ↦ Multiplicative.ofAdd fun k ↦ (axisVec i k : ZMod 2)) fun i ↦
    Multiplicative.toAdd.injective (funext fun k ↦ by
      have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
      simp [toAdd_mul, h2])

private theorem mod2Trans_eq_mod2Coxeter (g : NonSolvable.G) :
    mod2TransHom 2 ⟨g.1, (G_le_pullback g.2).1⟩ = mod2Coxeter (proj g) := by
  let toAff : NonSolvable.G →* congr2AffineSubgroup 2 :=
    { toFun := fun x ↦ ⟨x.1, (G_le_pullback x.2).1⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  let eqSub := MonoidHom.eqLocus ((mod2TransHom 2).comp toAff) (mod2Coxeter.comp proj)
  have hle : NonSolvable.G ≤ eqSub.map NonSolvable.G.subtype := by
    change Subgroup.closure (Set.range gen ∪ Set.range (evenTrans (n := 2))) ≤ _
    rw [Subgroup.closure_le]
    rintro y (⟨i, rfl⟩ | ⟨v, rfl⟩)
    · refine ⟨genG i, ?_, rfl⟩
      change mod2TransHom 2 (toAff (genG i)) = mod2Coxeter (proj (genG i))
      rw [proj_genG, mod2Coxeter, universalCoxeterLift_gen]
      exact Multiplicative.toAdd.injective (funext fun k ↦ by
        change ((mat i *ᵥ 0 + axisVec i) k : ZMod 2) = (axisVec i k : ZMod 2); simp)
    · refine ⟨transG v, ?_, rfl⟩
      change mod2TransHom 2 (toAff (transG v)) = mod2Coxeter (proj (transG v))
      rw [proj_transG, map_one]
      exact Multiplicative.toAdd.injective (funext fun k ↦ by
        change ((0 + (2 : ℤ) • v) k : ZMod 2) = 0
        have h20 : (2 : ZMod 2) = 0 := by decide
        simp [h20])
  obtain ⟨y, hy, hyx⟩ := hle g.2
  exact Subtype.ext hyx ▸ hy

private theorem ker_surj (g : proj.ker) : ∃ v : Fin 2 → ℤ, g.1.1 = evenTrans v :=
  eq_evenTrans_of_lin_eq_one ⟨g.1.1, (G_le_pullback g.1.2).1⟩
    (by rw [← evalMat_factorLinProj evalMat evalMat_injective G_le_pullback g.1,
      show factorLinProj evalMat evalMat_injective G_le_pullback g.1 = 1 from g.2, map_one])
    (by rw [mod2Trans_eq_mod2Coxeter g.1, g.2, map_one])

private noncomputable def kerEquiv : proj.ker ≃* Multiplicative (Fin 2 → ℤ) :=
  kerEquivEvenTrans proj (fun v ↦ (transG v).2) proj_transG ker_surj

private theorem conjAddEquiv_genG (i : Fin 3) (v : Fin 2 → ℤ) :
    conjAddEquiv proj kerEquiv (genG i) v = mat i *ᵥ v :=
  conjAddEquiv_kerEquivEvenTrans_glide proj _ proj_transG ker_surj (mat_sq i) (mat_axisVec i) (genG i).2 v

private theorem squareVec_genG (i : Fin 3) :
    squareVec proj kerEquiv (genG i) (by rw [map_pow, proj_genG i, universalGen_sq]) = axisVec i :=
  squareVec_kerEquivEvenTrans_glide proj _ proj_transG ker_surj (mat_sq i) (mat_axisVec i) (genG i).2 _

/-! ### Explicit direction forms and tree-width certificate -/

private def dirVec : Fin 3 → Fin 2 → ℤ
  | 0 => ![3, -5]
  | 1 => ![2, 3]
  | 2 => ![-5, 2]

private def dirForm (i : Fin 3) : (Fin 2 → ℤ) →+ ℝ where
  toFun v := ((dirVec i 0 * v 0 + dirVec i 1 * v 1 : ℤ) : ℝ)
  map_zero' := by simp
  map_add' u v := by simp only [Pi.add_apply, ← Int.cast_add]; congr 1; ring

private theorem dirForm_inv (i : Fin 3) (v : Fin 2 → ℤ) :
    dirForm i (conjAddEquiv proj kerEquiv (genG i) v) = dirForm i v := by
  rw [conjAddEquiv_genG]
  fin_cases i <;>
    simp only [dirForm, dirVec, mat, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;>
    push_cast <;> ring

private theorem dirForm_par (i : Fin 3) (v : Fin 2 → ℤ) :
    dirForm i (squareVec proj kerEquiv (genG i) (by rw [map_pow, proj_genG i, universalGen_sq])) ≠
      2 * dirForm i v := by
  rw [squareVec_genG, show dirForm i (axisVec i) = 1 by fin_cases i <;> simp [dirForm, dirVec, axisVec] <;> norm_num]
  intro heq
  have h1 : (1 : ℤ) = 2 * (dirVec i 0 * v 0 + dirVec i 1 * v 1) := by
    exact_mod_cast (by simpa [dirForm] using heq : (1 : ℝ) = ((2 * (dirVec i 0 * v 0 + dirVec i 1 * v 1) : ℤ) : ℝ))
  omega

private def transCoeff (i j : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then -8 else 7

private theorem dirForm_trans (i j : Fin 3) (hij : i ≠ j) :
    ∃ c : ℝ, (7 : ℝ) ≤ |c| ∧
      ∀ v, dirForm i v + dirForm i (conjAddEquiv proj kerEquiv (genG j) v) = 2 * c * dirForm j v := by
  refine ⟨transCoeff i j, ?_, fun v ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [transCoeff] <;> norm_num
  · rw [conjAddEquiv_genG]
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    all_goals
      simp only [dirForm, dirVec, mat, transCoeff, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num; ring

private noncomputable def distAlpha (i j : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then -7 / 8 else -8 / 7

private theorem dirForm_dist (i j l : Fin 3) (hij : i ≠ j) (hli : l ≠ i) (hlj : l ≠ j) :
    ∃ α β : ℝ, |α| + |β| ≤ (15 / 7 : ℝ) ∧
      ∀ v, 2 * dirForm l v =
        α * (dirForm i v + dirForm i (conjAddEquiv proj kerEquiv (genG j) v)) +
        β * (dirForm i v - dirForm i (conjAddEquiv proj kerEquiv (genG j) v)) := by
  refine ⟨distAlpha i j, -1, ?_, fun v ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [distAlpha] <;> norm_num
  · rw [conjAddEquiv_genG]
    fin_cases i <;> fin_cases j <;> fin_cases l <;> try contradiction
    all_goals
      simp only [dirForm, dirVec, mat, distAlpha, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num; ring

/-! ### Failure of `UniqueProds` via `Flagship2.TwoGlide` -/

private def nsChart : LatticeChart (Fin 2 → ℤ) NonSolvable.G where
  f := transG
  map_add u v := Subtype.ext (evenTrans_add u v)

private def flipVec : Fin 2 → Fin 2 → ℤ
  | 0 => ![5, 3]
  | 1 => ![3, -2]

private def mkGlide (idx : Fin 2) (M : ℕ) : Glide nsChart where
  b := genG idx.castSucc
  w := axisVec idx.castSucc
  u := (M : ℤ) • flipVec idx
  s := { toFun := fun v ↦ mat idx.castSucc *ᵥ v, map_zero' := mulVec_zero _, map_add' := mulVec_add _ }
  act v := eq_mul_of_mul_inv_eq (Subtype.ext (affineGlide_conj_evenTrans (mat_sq _) (mat_axisVec _) v))
  sq := Subtype.ext (by
    change gen idx.castSucc * gen idx.castSucc = evenTrans (axisVec idx.castSucc)
    simpa [gen, sq] using affineGlide_sq (mat_sq idx.castSucc) (mat_axisVec idx.castSucc))
  fix := mat_axisVec idx.castSucc
  flip := by
    change mat idx.castSucc *ᵥ ((M : ℤ) • flipVec idx) = -((M : ℤ) • flipVec idx)
    rw [mulVec_smul, ← smul_neg]; congr 1
    fin_cases idx <;> ext k <;> fin_cases k <;>
      simp [mat, flipVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

set_option linter.unusedDecidableInType false in
private theorem not_uniqueProds_nonSolvable_aux
    [DecidableEq (Fin 2 → ℤ)] [DecidableEq NonSolvable.G] :
    ¬ UniqueProds NonSolvable.G := by
  let c : Fin 2 → ℤ := axisVec 0 + axisVec 1
  let α : (Fin 2 → ℤ) → ℤ := fun z ↦ 2 * (z 0 - c 0) + 3 * (z 1 - c 1)
  let β : (Fin 2 → ℤ) → ℤ := fun z ↦ 3 * (z 0 - c 0) - 5 * (z 1 - c 1)
  let Y0 : Finset (Fin 2 → ℤ) := (mkGlide 1 0).nextCore (mkGlide 0 0).core
  obtain ⟨M, hM_gt⟩ : ∃ M : ℕ, Y0.sup (fun z ↦ (α z).natAbs + (β z).natAbs) < M := ⟨_, Nat.lt_succ_self _⟩
  have hsep0 : (mkGlide 0 M).Sep {1} := by
    intro i j a ha b hb heq; rw [mem_singleton] at ha hb; subst ha; subst hb
    have hπ := congrArg proj heq
    simp only [nsChart, mkGlide, map_mul, proj_transG, proj_genG, one_mul, mul_one] at hπ
    have := congrArg wordLen hπ; simp at this
  have hsep1 : (mkGlide 1 M).Sep ((mkGlide 0 M).leftSet {0}) := by
    intro i j a ha b hb heq
    have hproj_mem : ∀ x ∈ (mkGlide 0 M).leftSet {0}, proj x = 1 ∨ proj x = universalGen 0 := fun x hx ↦ by
      obtain ⟨t, _, hx'⟩ := mem_biUnion.mp hx
      rcases mem_union.mp hx' with h | h <;> obtain ⟨d, _, rfl⟩ := mem_image.mp h
      · exact .inl (proj_transG _)
      · exact .inr (by change proj (transG _ * genG 0) = _; rw [map_mul, proj_transG, proj_genG, one_mul])
    have hπ := congrArg proj heq
    simp only [nsChart, mkGlide, map_mul, proj_transG, proj_genG, one_mul] at hπ
    have h1 : (Fin.castSucc (1 : Fin 2) : Fin 3) = 1 := rfl
    rw [h1] at hπ
    have hlen10 : wordLen (universalGen (1 : Fin 3) * universalGen 0) = 2 := by
      rw [wordLen, wordList_gen_mul_of_head_ne (by simp), wordList_gen]; rfl
    rcases hproj_mem a ha with ha' | ha' <;> rcases hproj_mem b hb with hb' | hb'
    · rw [ha', hb', mul_one] at hπ; have := congrArg wordLen hπ; simp at this
    · rw [ha', hb'] at hπ; have := congrArg wordLen hπ; rw [wordLen_one, hlen10] at this; omega
    · rw [ha', hb', mul_one] at hπ; have := congrArg wordList hπ; simp at this
    · rw [ha', hb'] at hπ; have := congrArg wordLen hπ; rw [wordLen_gen, hlen10] at this; omega
  apply (mkGlide 0 M).not_uniqueProds_of_two_glides (mkGlide 1 M) hsep0 hsep1
  intro z hz
  have hcore_eq : (mkGlide 1 M).nextCore (mkGlide 0 M).core = Y0 :=
    nextCore_congr rfl rfl (core_congr rfl rfl)
  have hz0 : z ∈ Y0 := hcore_eq ▸ hz
  have hle_sup := Finset.le_sup (f := fun z ↦ (α z).natAbs + (β z).natAbs) hz0
  let K : ℤ := 38 * (M : ℤ)
  obtain ⟨p, hp⟩ : ∃ p : ℕ, (p : ℤ) = K + α z := ⟨(K + α z).toNat, by dsimp [K]; omega⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = K - α z := ⟨(K - α z).toNat, by dsimp [K]; omega⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = K + β z := ⟨(K + β z).toNat, by dsimp [K]; omega⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ, (s : ℤ) = K - β z := ⟨(K - β z).toNat, by dsimp [K]; omega⟩
  refine ⟨p * r, p * s, q * r, q * s, by
    rw [show p * r + p * s + q * r + q * s = (p + q) * (r + s) by ring]
    exact Nat.mul_pos (by dsimp [K] at *; omega) (by dsimp [K] at *; omega), ?_⟩
  funext idx
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply]
  simp only [nsmul_eq_mul, Nat.cast_mul, hp, hq, hr, hs]
  fin_cases idx <;> simp [mkGlide, axisVec, flipVec, c, α, β, K] <;> ring

private theorem not_uniqueProds_nonSolvable : ¬ UniqueProds NonSolvable.G :=
  @not_uniqueProds_nonSolvable_aux (Classical.decEq _) (Classical.decEq _)

/-! ### Index-2 diffuse subgroup ceiling and the proof of Theorem C -/

private theorem collisionCapacity_le_two : Collision.collisionCapacity NonSolvable.G ≤ 2 := by
  let H : Subgroup NonSolvable.G := (evenSubgroup (Fin 3)).comap proj
  have hidx : H.index = 2 := by rw [Subgroup.index_comap_of_surjective _ proj_surjective]; exact evenSubgroup_index
  have : H.FiniteIndex := ⟨by omega⟩
  let q : H →* evenSubgroup (Fin 3) :=
    { toFun := fun x ↦ ⟨proj x.1, x.2⟩, map_one' := Subtype.ext (map_one proj),
      map_mul' := fun x y ↦ Subtype.ext (map_mul proj x.1 y.1) }
  let kerToL : q.ker →* Multiplicative (Fin 2 → ℤ) :=
    { toFun := fun x ↦ kerEquiv ⟨x.1.1, congrArg Subtype.val x.2⟩
      map_one' := by rw [← map_one kerEquiv]; congr 1
      map_mul' := fun _ _ ↦ by rw [← map_mul kerEquiv]; congr 1 }
  have hkerInj : Function.Injective kerToL := fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : proj.ker ↦ z.1) (kerEquiv.injective h)))
  have : Collision.Diffuse q.ker :=
    (Collision.IsLeftOrderable.of_injective kerToL hkerInj (isLeftOrderable_multiplicative_fin_int 2)).diffuse
  have : Collision.Diffuse (evenSubgroup (Fin 3)) := diffuse_evenSubgroup
  have : Collision.Diffuse H := diffuse_of_hom q
  have hle := Collision.collisionCapacity_le_index_of_diffuse H
  rwa [hidx] at hle

/-- **Non-Solvable Unit-Collision Separation.** -/
theorem separation :
    IsMulTorsionFree NonSolvable.G ∧
      ¬ Group.IsSolvable NonSolvable.G ∧
      Collision.collisionCapacity NonSolvable.G = 2 ∧
      ¬ UniqueProds NonSolvable.G ∧
      Collision.mUnit NonSolvable.G ≠ ⊤ ∧
      ∀ (R : Type v) [CommRing R] [IsDomain R], Collision.HasTrivialUnits R NonSolvable.G := by
  have hnonUP : ¬ UniqueProds NonSolvable.G := not_uniqueProds_nonSolvable
  exact ⟨isMulTorsionFree_of_parity proj kerEquiv genG proj_genG dirForm dirForm_inv dirForm_par,
    fun h ↦ not_isSolvable_universalCoxeter_fin3 (Group.isSolvable_of_surjective proj_surjective),
    le_antisymm collisionCapacity_le_two (Collision.two_le_collisionCapacity_of_not_uniqueProds hnonUP),
    hnonUP,
    fun htop ↦ hnonUP (Collision.uniqueProds_iff_mUnit_eq_top.mpr htop),
    hasTrivialUnits_of_treeWidth (ι := Fin 3) (by decide) proj kerEquiv genG proj_genG dirForm
      7 (15 / 7) (by norm_num) (by norm_num) dirForm_inv dirForm_par dirForm_trans dirForm_dist⟩

end UnitGen.Proofs.NonSolvable
