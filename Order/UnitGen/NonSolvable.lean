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

This file proves `UnitGen.Proofs.NonSolvable.separation`: the explicit affine subgroup
`UnitGen.NonSolvable.G ≤ Equiv.Perm (Fin 2 → ℤ)` is torsion-free, non-solvable, has exact
collision capacity `κ(G) = 2` (hence fails `UniqueProds` and has `mUnit G ≠ ⊤`), yet `R[G]` has
only trivial units over every commutative integral domain `R`.
-/

@[expose] public section

namespace UnitGen.Proofs.NonSolvable

open Finset Flagship2.TwoGlide Matrix UnitGen UnitGen.MultiGlide UnitGen.NonSolvable

universe v

/-! ### Subgroup membership and mod-2 affine structure -/

private theorem mat_mod2 (i : Fin 3) :
    (mat i).map (Int.castRingHom (ZMod 2)) = 1 := by
  fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;> decide

private theorem G_le_congr2Affine : NonSolvable.G ≤ congr2AffineSubgroup 2 := by
  rw [NonSolvable.G, Subgroup.closure_le]
  rintro g (⟨i, rfl⟩ | ⟨v, rfl⟩)
  · exact affineGlide_mem_congr2Affine (mat_sq i) (mat_axisVec i) (mat_mod2 i)
  · exact evenTrans_mem_congr2Affine v

/-- Embed `NonSolvable.G` into `congr2AffineSubgroup 2`. -/
private def toAff (g : NonSolvable.G) : congr2AffineSubgroup 2 :=
  ⟨g.1, G_le_congr2Affine g.2⟩

private def toAffHom : NonSolvable.G →* congr2AffineSubgroup 2 where
  toFun := toAff
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The three reflection generators as elements of `NonSolvable.G`. -/
private def genG (i : Fin 3) : NonSolvable.G :=
  ⟨gen i, Subgroup.subset_closure (.inl ⟨i, rfl⟩)⟩

/-- Even lattice translations as elements of `NonSolvable.G`. -/
private def transG (v : Fin 2 → ℤ) : NonSolvable.G :=
  ⟨evenTrans v, Subgroup.subset_closure (.inr ⟨v, rfl⟩)⟩

/-! ### Ping-pong on `ℝ²` cones: `⟨mat 0, mat 1, mat 2⟩ ≃* UniversalCoxeter (Fin 3)` -/

private def matAct (i : Fin 3) (v : ℝ × ℝ) : ℝ × ℝ :=
  ((mat i 0 0 : ℝ) * v.1 + (mat i 0 1 : ℝ) * v.2,
   (mat i 1 0 : ℝ) * v.1 + (mat i 1 1 : ℝ) * v.2)

private def inCone : Fin 3 → ℝ × ℝ → Prop
  | 0, (x, y) => 0 < (3 * y - x) * (2 * x - 3 * y)
  | 1, (x, y) => 0 < (3 * y + 4 * x) * (-x - 2 * y)
  | 2, (x, y) => 0 < (2 * y - 3 * x) * (3 * x - y)

private theorem matAct_base (i : Fin 3) : inCone i (matAct i (1, 0)) := by
  fin_cases i <;> simp [inCone, matAct, mat] <;> norm_num

private theorem not_inCone_base (i : Fin 3) : ¬ inCone i (1, 0) := by
  fin_cases i <;> simp [inCone]

private theorem matAct_cone {i j : Fin 3} (hij : i ≠ j) {v : ℝ × ℝ} (hv : inCone j v) :
    inCone i (matAct i v) := by
  rcases v with ⟨x, y⟩
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  all_goals
    simp only [inCone, matAct, mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_ofNat, Int.cast_neg] at hv ⊢
    rcases mul_pos_iff.mp hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first
      | exact mul_pos (by linarith) (by linarith)
      | exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

/-- Matrix representation `UniversalCoxeter (Fin 3) →* Matrix (Fin 2) (Fin 2) ℤ` sending
`universalGen i ↦ mat i`. -/
private def evalMat : UniversalCoxeter (Fin 3) →* Matrix (Fin 2) (Fin 2) ℤ :=
  Monoid.CoprodI.lift fun i ↦
    { toFun := fun g ↦ if Multiplicative.toAdd g = 0 then 1 else mat i
      map_one' := by simp
      map_mul' := fun a b ↦ by
        have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        rcases hz (Multiplicative.toAdd a) with ha | ha <;>
          rcases hz (Multiplicative.toAdd b) with hb | hb
        · simp [ha, hb, toAdd_mul]
        · simp [ha, hb, toAdd_mul, h10]
        · simp [ha, hb, toAdd_mul, h10]
        · simp [ha, hb, toAdd_mul, h11, h10, mat_sq] }

private theorem evalMat_gen (i : Fin 3) : evalMat (universalGen i) = mat i := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [evalMat, universalGen, h10]

private def applyMat (M : Matrix (Fin 2) (Fin 2) ℤ) (v : ℝ × ℝ) : ℝ × ℝ :=
  ((M 0 0 : ℝ) * v.1 + (M 0 1 : ℝ) * v.2,
   (M 1 0 : ℝ) * v.1 + (M 1 1 : ℝ) * v.2)

private theorem applyMat_mul (M N : Matrix (Fin 2) (Fin 2) ℤ) (v : ℝ × ℝ) :
    applyMat (M * N) v = applyMat M (applyMat N v) := by
  rcases v with ⟨x, y⟩
  ext <;> simp [applyMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem applyMat_one (v : ℝ × ℝ) : applyMat 1 v = v := by
  rcases v with ⟨x, y⟩
  ext <;> simp [applyMat]

/-- Ping-pong injectivity: `evalMat : UniversalCoxeter (Fin 3) →* Matrix (Fin 2) (Fin 2) ℤ` is
injective. -/
private theorem evalMat_injective : Function.Injective evalMat := by
  have hping : ∀ (l : List (Fin 3)) (hl : l.IsChain (· ≠ ·)) (i : Fin 3) (t : List (Fin 3)),
      l = i :: t → inCone i (applyMat (evalMat (evalRed ⟨l, hl⟩)) (1, 0)) := by
    intro l
    induction l with
    | nil => intro _ _ _ h; cases h
    | cons a s ih =>
      intro hl i t heq
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      cases s with
      | nil =>
        have heval : evalMat (evalRed ⟨[a], hl⟩) = mat a := by
          simp [evalRed, evalMat_gen]
        rw [heval]
        exact matAct_base a
      | cons j t' =>
        have hs : (j :: t').IsChain (· ≠ ·) := (List.isChain_cons.mp hl).2
        have hij : a ≠ j := (List.isChain_cons_cons.mp hl).1
        have hih := ih hs j t' rfl
        have hmul : evalMat (evalRed ⟨a :: j :: t', hl⟩) =
            mat a * evalMat (evalRed ⟨j :: t', hs⟩) := by
          simp [evalRed, map_mul, evalMat_gen]
        rw [hmul, applyMat_mul]
        exact matAct_cone hij hih
  intro x y hxy
  have h1 : evalMat (x⁻¹ * y) = 1 := by
    have hmul := map_mul evalMat x⁻¹ y
    have hinv : evalMat x⁻¹ * evalMat x = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    rw [hmul, ← hxy, hinv]
  by_contra hne
  have hne' : x⁻¹ * y ≠ 1 := fun h ↦ hne (inv_mul_eq_one.mp h)
  cases hl : wordList (x⁻¹ * y) with
  | nil => exact hne' (wordList_injective (by rw [hl, wordList_one]))
  | cons i t =>
    have hcone := hping (wordList (x⁻¹ * y)) (wordList_isChain _) i t hl
    rw [show evalRed ⟨wordList (x⁻¹ * y), wordList_isChain _⟩ = x⁻¹ * y from
      evalRed_redWordEquiv _, h1, applyMat_one] at hcone
    exact not_inCone_base i hcone

/-! ### Projection `π : NonSolvable.G →* UniversalCoxeter (Fin 3)` and kernel `2ℤ²` -/

private theorem lin_mem_range_evalMat (g : NonSolvable.G) :
    ∃ w : UniversalCoxeter (Fin 3), evalMat w = linHom 2 (toAff g) := by
  have hle : NonSolvable.G ≤
      { x : Equiv.Perm (Fin 2 → ℤ) | ∃ h : x ∈ congr2AffineSubgroup 2,
          ∃ w : UniversalCoxeter (Fin 3), evalMat w = linHom 2 ⟨x, h⟩ } := by
    let S : Subgroup (Equiv.Perm (Fin 2 → ℤ)) :=
      { carrier := { x | ∃ h : x ∈ congr2AffineSubgroup 2,
            ∃ w : UniversalCoxeter (Fin 3), evalMat w = linHom 2 ⟨x, h⟩ }
        one_mem' := ⟨(congr2AffineSubgroup 2).one_mem, 1, by
          rw [map_one]; exact ((linHom 2).map_one).symm⟩
        mul_mem' := by
          rintro a b ⟨ha, wa, hwa⟩ ⟨hb, wb, hwb⟩
          refine ⟨(congr2AffineSubgroup 2).mul_mem ha hb, wa * wb, ?_⟩
          rw [map_mul, hwa, hwb]
          exact (linHom 2).map_mul ⟨a, ha⟩ ⟨b, hb⟩ |>.symm
        inv_mem' := by
          rintro a ⟨ha, wa, hwa⟩
          refine ⟨(congr2AffineSubgroup 2).inv_mem ha, wa⁻¹, ?_⟩
          have h1 : evalMat wa⁻¹ * evalMat wa = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
          have h2 : linHom 2 ⟨a, ha⟩ * linHom 2 ⟨a⁻¹, (congr2AffineSubgroup 2).inv_mem ha⟩ = 1 := by
            rw [← map_mul]
            exact (congrArg (linHom 2) (Subtype.ext (mul_inv_cancel a))).trans (linHom 2).map_one
          calc evalMat wa⁻¹ = evalMat wa⁻¹ * 1 := (mul_one _).symm
            _ = evalMat wa⁻¹ * (linHom 2 ⟨a, ha⟩ *
                  linHom 2 ⟨a⁻¹, (congr2AffineSubgroup 2).inv_mem ha⟩) := by rw [h2]
            _ = (evalMat wa⁻¹ * evalMat wa) *
                  linHom 2 ⟨a⁻¹, (congr2AffineSubgroup 2).inv_mem ha⟩ := by rw [hwa, mul_assoc]
            _ = linHom 2 ⟨a⁻¹, (congr2AffineSubgroup 2).inv_mem ha⟩ := by rw [h1, one_mul] }
    change NonSolvable.G ≤ S
    rw [NonSolvable.G, Subgroup.closure_le]
    rintro x (⟨i, rfl⟩ | ⟨v, rfl⟩)
    · refine ⟨affineGlide_mem_congr2Affine (mat_sq i) (mat_axisVec i) (mat_mod2 i),
        universalGen i, ?_⟩
      rw [evalMat_gen]
      exact (permLinPart_eq_of_affine (M := mat i) (t := axisVec i) fun _ ↦ rfl).symm
    · refine ⟨evenTrans_mem_congr2Affine v, 1, ?_⟩
      rw [map_one]
      exact (permLinPart_eq_of_affine (M := 1) (t := (2 : ℤ) • v) fun y ↦ by
        change y + (2 : ℤ) • v = 1 *ᵥ y + (2 : ℤ) • v; simp).symm
  obtain ⟨_, w, hw⟩ := hle g.2
  exact ⟨w, hw⟩

/-- Canonical quotient homomorphism `π : NonSolvable.G →* UniversalCoxeter (Fin 3)`. -/
private noncomputable def proj : NonSolvable.G →* UniversalCoxeter (Fin 3) where
  toFun g := Classical.choose (lin_mem_range_evalMat g)
  map_one' := evalMat_injective <| by
    rw [Classical.choose_spec (lin_mem_range_evalMat 1), map_one]
    exact (linHom 2).map_one
  map_mul' a b := evalMat_injective <| by
    rw [Classical.choose_spec (lin_mem_range_evalMat (a * b)), map_mul,
      Classical.choose_spec (lin_mem_range_evalMat a),
      Classical.choose_spec (lin_mem_range_evalMat b)]
    exact (linHom 2).map_mul (toAff a) (toAff b)

private theorem evalMat_proj (g : NonSolvable.G) : evalMat (proj g) = linHom 2 (toAff g) :=
  Classical.choose_spec (lin_mem_range_evalMat g)

private theorem proj_genG (i : Fin 3) : proj (genG i) = universalGen i :=
  evalMat_injective <| by
    rw [evalMat_proj, evalMat_gen]
    exact permLinPart_eq_of_affine (M := mat i) (t := axisVec i) fun _ ↦ rfl

private theorem proj_transG (v : Fin 2 → ℤ) : proj (transG v) = 1 :=
  evalMat_injective <| by
    rw [evalMat_proj, map_one]
    exact permLinPart_eq_of_affine (M := 1) (t := (2 : ℤ) • v) fun y ↦ by
      change y + (2 : ℤ) • v = 1 *ᵥ y + (2 : ℤ) • v; simp

private theorem proj_surjective : Function.Surjective proj := by
  intro w
  induction w using Monoid.CoprodI.induction_on with
  | one => exact ⟨1, map_one proj⟩
  | of i g =>
    have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hz (Multiplicative.toAdd g) with h0 | h1
    · have hg : g = 1 := Multiplicative.toAdd.injective (h0.trans (toAdd_one (α := ZMod 2)).symm)
      subst hg; exact ⟨1, by simp⟩
    · have hg : g = Multiplicative.ofAdd (1 : ZMod 2) := Multiplicative.toAdd.injective h1
      subst hg; exact ⟨genG i, proj_genG i⟩
  | mul x y ihx ihy =>
    obtain ⟨a, rfl⟩ := ihx
    obtain ⟨b, rfl⟩ := ihy
    exact ⟨a * b, map_mul proj a b⟩

/-- Mod-2 translation homomorphism factored through `UniversalCoxeter (Fin 3)`. -/
private def mod2Coxeter : UniversalCoxeter (Fin 3) →* Multiplicative (Fin 2 → ZMod 2) :=
  Monoid.CoprodI.lift fun i ↦
    { toFun := fun g ↦
        if Multiplicative.toAdd g = 0 then 1
        else Multiplicative.ofAdd fun k ↦ (axisVec i k : ZMod 2)
      map_one' := by simp
      map_mul' := fun a b ↦ by
        have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        rcases hz (Multiplicative.toAdd a) with ha | ha <;>
          rcases hz (Multiplicative.toAdd b) with hb | hb
        · simp [ha, hb, toAdd_mul]
        · simp [ha, hb, toAdd_mul, h10]
        · simp [ha, hb, toAdd_mul, h10]
        · simp only [ha, hb, toAdd_mul, h11, h10, ↓reduceIte]
          apply Multiplicative.toAdd.injective
          funext k
          simp only [toAdd_one, toAdd_mul, toAdd_ofAdd, Pi.zero_apply, Pi.add_apply]
          have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
          exact (h2 _).symm }

private theorem mod2Trans_eq_mod2Coxeter (g : NonSolvable.G) :
    mod2TransHom 2 (toAff g) = mod2Coxeter (proj g) := by
  have heq : (mod2TransHom 2).comp toAffHom = mod2Coxeter.comp proj := by
    let eqSub : Subgroup NonSolvable.G :=
      MonoidHom.eqLocus ((mod2TransHom 2).comp toAffHom) (mod2Coxeter.comp proj)
    have htop : eqSub = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hmem : x.1 ∈ (eqSub.map NonSolvable.G.subtype) → x ∈ eqSub := by
        rintro ⟨y, hy, hyx⟩
        exact Subtype.ext hyx ▸ hy
      apply hmem
      have hle : NonSolvable.G ≤ eqSub.map NonSolvable.G.subtype := by
        change Subgroup.closure _ ≤ _
        rw [Subgroup.closure_le]
        rintro y (⟨i, rfl⟩ | ⟨v, rfl⟩)
        · refine ⟨genG i, ?_, rfl⟩
          change mod2TransHom 2 (toAff (genG i)) = mod2Coxeter (proj (genG i))
          rw [proj_genG]
          have h10 : (1 : ZMod 2) ≠ 0 := by decide
          simp only [mod2Coxeter, universalGen, Monoid.CoprodI.lift_of, MonoidHom.coe_mk,
            OneHom.coe_mk, toAdd_ofAdd, h10, ↓reduceIte]
          apply Multiplicative.toAdd.injective
          funext k
          change ((mat i *ᵥ 0 + axisVec i) k : ZMod 2) = (axisVec i k : ZMod 2)
          simp
        · refine ⟨transG v, ?_, rfl⟩
          change mod2TransHom 2 (toAff (transG v)) = mod2Coxeter (proj (transG v))
          rw [proj_transG, map_one]
          apply Multiplicative.toAdd.injective
          funext k
          change ((0 + (2 : ℤ) • v) k : ZMod 2) = 0
          have h20 : (2 : ZMod 2) = 0 := by decide
          simp [h20]
      exact hle x.2
    apply MonoidHom.ext
    intro x
    exact show x ∈ eqSub from htop ▸ Subgroup.mem_top x
  exact congrArg (fun f : NonSolvable.G →* _ ↦ f g) heq

/-- Identification of `proj.ker` with `Multiplicative (Fin 2 → ℤ)`. -/
private noncomputable def kerEquiv : proj.ker ≃* Multiplicative (Fin 2 → ℤ) := by
  have hsurj : ∀ g : proj.ker, ∃ v : Fin 2 → ℤ, g.1 = transG v := fun g ↦ by
    have hlin : linHom 2 (toAff g.1) = 1 := by rw [← evalMat_proj, g.2, map_one]
    have hmod2 : mod2TransHom 2 (toAff g.1) = 1 := by
      rw [mod2Trans_eq_mod2Coxeter, g.2, map_one]
    obtain ⟨v, hv⟩ := eq_evenTrans_of_lin_eq_one (toAff g.1) hlin hmod2
    exact ⟨v, Subtype.ext hv⟩
  let toKer : Multiplicative (Fin 2 → ℤ) →* proj.ker :=
    { toFun := fun v ↦ ⟨transG (Multiplicative.toAdd v), proj_transG _⟩
      map_one' := Subtype.ext (Subtype.ext (by ext x i; change x i + 2 * 0 = x i; ring))
      map_mul' := fun u v ↦ Subtype.ext (Subtype.ext (by
        change evenTrans (Multiplicative.toAdd (u * v)) =
          evenTrans (Multiplicative.toAdd u) * evenTrans (Multiplicative.toAdd v)
        rw [toAdd_mul, evenTrans_add])) }
  have hbij : Function.Bijective toKer := by
    constructor
    · intro u v huv
      apply Multiplicative.toAdd.injective
      exact evenTrans_injective 2 (congrArg (fun x : proj.ker ↦ x.1.1) huv)
    · intro g
      obtain ⟨v, hv⟩ := hsurj g
      exact ⟨Multiplicative.ofAdd v, Subtype.ext hv.symm⟩
  exact (MulEquiv.ofBijective toKer hbij).symm

private theorem conjAddEquiv_genG (i : Fin 3) (v : Fin 2 → ℤ) :
    conjAddEquiv proj kerEquiv (genG i) v = mat i *ᵥ v := by
  have hsymm : ∀ u : Fin 2 → ℤ,
      (kerEquiv.symm (Multiplicative.ofAdd u) : NonSolvable.G) = transG u := fun u ↦ rfl
  have hconj : genG i * transG v * (genG i)⁻¹ = transG (mat i *ᵥ v) :=
    Subtype.ext (affineGlide_conj_evenTrans (mat_sq i) (mat_axisVec i) v)
  unfold conjAddEquiv
  simp only [AddEquiv.coe_mk, Equiv.coe_fn_mk, hsymm]
  have hmem : (⟨genG i * transG v * (genG i)⁻¹, by
      have hv : proj (transG v) = 1 := proj_transG v; simp [hv]⟩ : proj.ker) =
    kerEquiv.symm (Multiplicative.ofAdd (mat i *ᵥ v)) := Subtype.ext hconj
  rw [hmem, MulEquiv.apply_symm_apply, toAdd_ofAdd]

private theorem squareVec_genG (i : Fin 3) :
    squareVec proj kerEquiv (genG i) (by rw [map_pow, proj_genG i, universalGen_sq]) =
      axisVec i := by
  unfold squareVec
  have hsq : (⟨genG i ^ 2, by
      change proj (genG i ^ 2) = 1; rw [map_pow, proj_genG i, universalGen_sq]⟩ : proj.ker) =
      kerEquiv.symm (Multiplicative.ofAdd (axisVec i)) :=
    Subtype.ext (Subtype.ext (affineGlide_sq (mat_sq i) (mat_axisVec i)))
  rw [hsq, MulEquiv.apply_symm_apply, toAdd_ofAdd]

/-! ### Explicit direction forms and tree-width certificate -/

private def dirVec : Fin 3 → Fin 2 → ℤ
  | 0 => ![3, -5]
  | 1 => ![2, 3]
  | 2 => ![-5, 2]

private def dirForm (i : Fin 3) : (Fin 2 → ℤ) →+ ℝ where
  toFun v := ((dirVec i 0 * v 0 + dirVec i 1 * v 1 : ℤ) : ℝ)
  map_zero' := by simp
  map_add' u v := by
    simp only [Pi.add_apply, ← Int.cast_add]
    congr 1
    ring

private theorem dirForm_inv (i : Fin 3) (v : Fin 2 → ℤ) :
    dirForm i (conjAddEquiv proj kerEquiv (genG i) v) = dirForm i v := by
  rw [conjAddEquiv_genG]
  fin_cases i <;>
    simp only [dirForm, dirVec, mat, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    push_cast <;> ring

private theorem dirForm_par (i : Fin 3) (v : Fin 2 → ℤ) :
    dirForm i (squareVec proj kerEquiv (genG i) (by rw [map_pow, proj_genG i, universalGen_sq])) ≠
      2 * dirForm i v := by
  rw [squareVec_genG]
  have hval : dirForm i (axisVec i) = 1 := by
    fin_cases i <;> simp [dirForm, dirVec, axisVec] <;> norm_num
  rw [hval]
  intro heq
  have hint : (1 : ℝ) = ((2 * (dirVec i 0 * v 0 + dirVec i 1 * v 1) : ℤ) : ℝ) := by
    simpa [dirForm] using heq
  have h1 : (1 : ℤ) = 2 * (dirVec i 0 * v 0 + dirVec i 1 * v 1) := by exact_mod_cast hint
  omega

private theorem dirForm_trans (i j : Fin 3) (hij : i ≠ j) :
    ∃ c : ℝ, (7 : ℝ) ≤ |c| ∧
      ∀ v, dirForm i v + dirForm i (conjAddEquiv proj kerEquiv (genG j) v) =
        2 * c * dirForm j v := by
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · refine ⟨-8, by norm_num, fun v ↦ ?_⟩
    rw [conjAddEquiv_genG]
    simp only [dirForm, dirVec, mat, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast; ring
  · refine ⟨7, by norm_num, fun v ↦ ?_⟩
    rw [conjAddEquiv_genG]
    simp only [dirForm, dirVec, mat, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast; ring
  · refine ⟨7, by norm_num, fun v ↦ ?_⟩
    rw [conjAddEquiv_genG]
    simp only [dirForm, dirVec, mat, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast; ring
  · exact (hij rfl).elim
  · refine ⟨-8, by norm_num, fun v ↦ ?_⟩
    rw [conjAddEquiv_genG]
    simp only [dirForm, dirVec, mat, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast; ring
  · refine ⟨-8, by norm_num, fun v ↦ ?_⟩
    rw [conjAddEquiv_genG]
    simp only [dirForm, dirVec, mat, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast; ring
  · refine ⟨7, by norm_num, fun v ↦ ?_⟩
    rw [conjAddEquiv_genG]
    simp only [dirForm, dirVec, mat, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast; ring
  · exact (hij rfl).elim

private theorem dirForm_dist (i j l : Fin 3) (hij : i ≠ j) (hli : l ≠ i) (hlj : l ≠ j) :
    ∃ α β : ℝ, |α| + |β| ≤ (15 / 7 : ℝ) ∧
      ∀ v, 2 * dirForm l v =
        α * (dirForm i v + dirForm i (conjAddEquiv proj kerEquiv (genG j) v)) +
        β * (dirForm i v - dirForm i (conjAddEquiv proj kerEquiv (genG j) v)) := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> try contradiction
  · refine ⟨-7 / 8, -1, by norm_num, fun v ↦ ?_⟩
    rw [conjAddEquiv_genG]
    simp only [dirForm, dirVec, mat, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast; ring
  · refine ⟨-8 / 7, -1, by norm_num, fun v ↦ ?_⟩
    rw [conjAddEquiv_genG]
    simp only [dirForm, dirVec, mat, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast; ring
  · refine ⟨-8 / 7, -1, by norm_num, fun v ↦ ?_⟩
    rw [conjAddEquiv_genG]
    simp only [dirForm, dirVec, mat, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast; ring
  · refine ⟨-7 / 8, -1, by norm_num, fun v ↦ ?_⟩
    rw [conjAddEquiv_genG]
    simp only [dirForm, dirVec, mat, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast; ring
  · refine ⟨-7 / 8, -1, by norm_num, fun v ↦ ?_⟩
    rw [conjAddEquiv_genG]
    simp only [dirForm, dirVec, mat, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast; ring
  · refine ⟨-8 / 7, -1, by norm_num, fun v ↦ ?_⟩
    rw [conjAddEquiv_genG]
    simp only [dirForm, dirVec, mat, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast; ring

/-! ### Failure of `UniqueProds` via `Flagship2.TwoGlide` -/

private def nsChart : LatticeChart (Fin 2 → ℤ) NonSolvable.G where
  f := transG
  map_add u v := Subtype.ext (evenTrans_add u v)

private def flip0 : Fin 2 → ℤ := ![5, 3]
private def flip1 : Fin 2 → ℤ := ![3, -2]

private def glide0 (M : ℕ) : Glide nsChart where
  b := genG 0
  w := axisVec 0
  u := (M : ℤ) • flip0
  s := { toFun := fun v ↦ mat 0 *ᵥ v
         map_zero' := mulVec_zero _
         map_add' := mulVec_add _ }
  act v := by
    have h := affineGlide_conj_evenTrans (mat_sq 0) (mat_axisVec 0) v
    have h' : genG 0 * transG v * (genG 0)⁻¹ = transG (mat 0 *ᵥ v) := Subtype.ext h
    exact eq_mul_of_mul_inv_eq h'
  sq := Subtype.ext (by
    change gen 0 * gen 0 = evenTrans (axisVec 0)
    simpa [gen, sq] using affineGlide_sq (mat_sq 0) (mat_axisVec 0))
  fix := mat_axisVec 0
  flip := by
    change mat 0 *ᵥ ((M : ℤ) • flip0) = -((M : ℤ) • flip0)
    rw [mulVec_smul, ← smul_neg]
    congr 1
    ext k; fin_cases k <;> simp [mat, flip0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private def glide1 (M : ℕ) : Glide nsChart where
  b := genG 1
  w := axisVec 1
  u := (M : ℤ) • flip1
  s := { toFun := fun v ↦ mat 1 *ᵥ v
         map_zero' := mulVec_zero _
         map_add' := mulVec_add _ }
  act v := by
    have h := affineGlide_conj_evenTrans (mat_sq 1) (mat_axisVec 1) v
    have h' : genG 1 * transG v * (genG 1)⁻¹ = transG (mat 1 *ᵥ v) := Subtype.ext h
    exact eq_mul_of_mul_inv_eq h'
  sq := Subtype.ext (by
    change gen 1 * gen 1 = evenTrans (axisVec 1)
    simpa [gen, sq] using affineGlide_sq (mat_sq 1) (mat_axisVec 1))
  fix := mat_axisVec 1
  flip := by
    change mat 1 *ᵥ ((M : ℤ) • flip1) = -((M : ℤ) • flip1)
    rw [mulVec_smul, ← smul_neg]
    congr 1
    ext k; fin_cases k <;> simp [mat, flip1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

-- Parameterize over opaque `DecidableEq` instances so `whnf` never reduces finite glide cores.
set_option linter.unusedDecidableInType false in
private theorem not_uniqueProds_nonSolvable_aux
    [DecidableEq (Fin 2 → ℤ)] [DecidableEq NonSolvable.G] :
    ¬ UniqueProds NonSolvable.G := by
  -- `det(flip0, flip1) = -19`, so `19 * v = (2 v0 + 3 v1) flip0 + (3 v0 - 5 v1) flip1`.
  let c : Fin 2 → ℤ := axisVec 0 + axisVec 1
  let α : (Fin 2 → ℤ) → ℤ := fun z ↦ 2 * (z 0 - c 0) + 3 * (z 1 - c 1)
  let β : (Fin 2 → ℤ) → ℤ := fun z ↦ 3 * (z 0 - c 0) - 5 * (z 1 - c 1)
  let Y0 : Finset (Fin 2 → ℤ) := (glide1 0).nextCore (glide0 0).core
  obtain ⟨M, hM_gt⟩ : ∃ M : ℕ, Y0.sup (fun z ↦ (α z).natAbs + (β z).natAbs) < M :=
    ⟨_, Nat.lt_succ_self _⟩
  have hsep0 : (glide0 M).Sep {1} := by
    intro i j a ha b hb heq
    rw [mem_singleton] at ha hb; subst ha; subst hb
    have hπ := congrArg proj heq
    simp only [nsChart, glide0, map_mul, proj_transG, proj_genG, one_mul, mul_one] at hπ
    have := congrArg wordLen hπ; simp at this
  have hsep1 : (glide1 M).Sep ((glide0 M).leftSet {0}) := by
    intro i j a ha b hb heq
    have hproj_mem : ∀ x ∈ (glide0 M).leftSet {0}, proj x = 1 ∨ proj x = universalGen 0 := by
      intro x hx
      obtain ⟨t, _, hx'⟩ := mem_biUnion.mp hx
      rcases mem_union.mp hx' with h | h <;> obtain ⟨d, _, rfl⟩ := mem_image.mp h
      · exact .inl (proj_transG _)
      · exact .inr (by
          change proj (transG _ * genG 0) = _
          rw [map_mul, proj_transG, proj_genG, one_mul])
    have hπ := congrArg proj heq
    simp only [nsChart, glide1, map_mul, proj_transG, proj_genG, one_mul] at hπ
    rcases hproj_mem a ha with ha' | ha' <;> rcases hproj_mem b hb with hb' | hb'
    · rw [ha', hb', mul_one] at hπ
      have := congrArg wordLen hπ; simp at this
    · rw [ha', hb'] at hπ
      have hlen : wordLen (universalGen (1 : Fin 3) * universalGen 0) = 2 := by
        rw [wordLen, wordList_gen_mul_of_head_ne (by simp), wordList_gen]; rfl
      have := congrArg wordLen hπ; rw [wordLen_one, hlen] at this; omega
    · rw [ha', hb', mul_one] at hπ
      have := congrArg wordList hπ; simp at this
    · rw [ha', hb'] at hπ
      have hlen : wordLen (universalGen (1 : Fin 3) * universalGen 0) = 2 := by
        rw [wordLen, wordList_gen_mul_of_head_ne (by simp), wordList_gen]; rfl
      have := congrArg wordLen hπ; rw [wordLen_gen, hlen] at this; omega
  apply (glide0 M).not_uniqueProds_of_two_glides (glide1 M) hsep0 hsep1
  intro z hz
  have hcore_eq : (glide1 M).nextCore (glide0 M).core = Y0 :=
    nextCore_congr rfl rfl (core_congr rfl rfl)
  have hz0 : z ∈ Y0 := hcore_eq ▸ hz
  have hle_sup : (α z).natAbs + (β z).natAbs ≤ Y0.sup (fun z ↦ (α z).natAbs + (β z).natAbs) :=
    Finset.le_sup (f := fun z ↦ (α z).natAbs + (β z).natAbs) hz0
  let K : ℤ := 38 * (M : ℤ)
  have hK_pos : 0 < K := by dsimp [K]; omega
  have hα_bd : -K ≤ α z ∧ α z ≤ K := by dsimp [K]; omega
  have hβ_bd : -K ≤ β z ∧ β z ≤ K := by dsimp [K]; omega
  obtain ⟨p, hp⟩ : ∃ p : ℕ, (p : ℤ) = K + α z := ⟨(K + α z).toNat, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = K - α z := ⟨(K - α z).toNat, by omega⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = K + β z := ⟨(K + β z).toNat, by omega⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ, (s : ℤ) = K - β z := ⟨(K - β z).toNat, by omega⟩
  refine ⟨p * r, p * s, q * r, q * s, ?_, ?_⟩
  · have hsum : p * r + p * s + q * r + q * s = (p + q) * (r + s) := by ring
    rw [hsum]
    exact Nat.mul_pos (by omega) (by omega)
  · funext idx
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply]
    simp only [nsmul_eq_mul, Nat.cast_mul, hp, hq, hr, hs]
    fin_cases idx <;>
      simp [glide0, glide1, axisVec, flip0, flip1, c, α, β, K] <;>
      ring

private theorem not_uniqueProds_nonSolvable : ¬ UniqueProds NonSolvable.G :=
  @not_uniqueProds_nonSolvable_aux (Classical.decEq _) (Classical.decEq _)

/-! ### Index-2 diffuse subgroup ceiling and the proof of Theorem C -/

private theorem collisionCapacity_le_two : Collision.collisionCapacity NonSolvable.G ≤ 2 := by
  let H : Subgroup NonSolvable.G := (evenSubgroup (Fin 3)).comap proj
  have hidx : H.index = 2 := by
    rw [Subgroup.index_comap_of_surjective _ proj_surjective]
    exact evenSubgroup_index
  have : H.FiniteIndex := ⟨by omega⟩
  -- Restrict `proj` to `q : H →* evenSubgroup (Fin 3)` with kernel `≃* Multiplicative (Fin 2 → ℤ)`.
  let q : H →* evenSubgroup (Fin 3) :=
    { toFun := fun x ↦ ⟨proj x.1, x.2⟩
      map_one' := Subtype.ext (map_one proj)
      map_mul' := fun x y ↦ Subtype.ext (map_mul proj x.1 y.1) }
  let kerToL : q.ker →* Multiplicative (Fin 2 → ℤ) :=
    { toFun := fun x ↦ kerEquiv ⟨x.1.1, congrArg Subtype.val x.2⟩
      map_one' := by rw [← map_one kerEquiv]; congr 1
      map_mul' := fun _ _ ↦ by rw [← map_mul kerEquiv]; congr 1 }
  have hkerInj : Function.Injective kerToL := fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : proj.ker ↦ z.1) (kerEquiv.injective h)))
  have hker_lo : Collision.IsLeftOrderable q.ker :=
    Collision.IsLeftOrderable.of_injective kerToL hkerInj (isLeftOrderable_multiplicative_fin_int 2)
  have : Collision.Diffuse q.ker := hker_lo.diffuse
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
  have htf : IsMulTorsionFree NonSolvable.G :=
    isMulTorsionFree_of_parity proj kerEquiv genG proj_genG dirForm dirForm_inv dirForm_par
  have hnsolv : ¬ Group.IsSolvable NonSolvable.G := fun h ↦
    not_isSolvable_universalCoxeter_fin3 (Group.isSolvable_of_surjective proj_surjective)
  have hnonUP : ¬ UniqueProds NonSolvable.G := not_uniqueProds_nonSolvable
  have hge2 : (2 : ℕ∞) ≤ Collision.collisionCapacity NonSolvable.G :=
    Collision.two_le_collisionCapacity_of_not_uniqueProds hnonUP
  have hcap : Collision.collisionCapacity NonSolvable.G = 2 :=
    le_antisymm collisionCapacity_le_two hge2
  have hmUnit : Collision.mUnit NonSolvable.G ≠ ⊤ := fun htop ↦
    hnonUP (Collision.uniqueProds_iff_mUnit_eq_top.mpr htop)
  have htriv : ∀ (R : Type v) [CommRing R] [IsDomain R],
      Collision.HasTrivialUnits R NonSolvable.G :=
    hasTrivialUnits_of_treeWidth (ι := Fin 3) (by decide) proj kerEquiv genG proj_genG dirForm
      7 (15 / 7) (by norm_num) (by norm_num) dirForm_inv dirForm_par dirForm_trans dirForm_dist
  exact ⟨htf, hnsolv, hcap, hnonUP, hmUnit, htriv⟩

end UnitGen.Proofs.NonSolvable
