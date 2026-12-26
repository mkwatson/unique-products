module

public import Order.Amen.Statement
public import Order.Amen.DelayedClosure
public import Order.Amen.SolvableLinear
public import Order.Polycyclic.Equivalences
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Abstract finite-rank nilpotent-by-nilpotent obstruction via delayed subgroup closure

This file proves `not_uniqueProds_of_nilpotent_by_nilpotent`: let `G` be a nontrivial finitely
generated torsion-free group with finite abelianization, and let `N ≤ H` be normal subgroups of
`G` with `H` of finite index such that `N` and `H / N` are nilpotent, `Abelianization N` has
finite torsion-free rank, and `N` admits no nonzero `J`-invariant homomorphism into `ℝ` for any
normal finite-index `J ≤ H`. Then `¬ UniqueProds G`, with no finite-generation assumption on `N`.

The proof works in three stages:
1. Build the rationalized horizontal grid `RatGrid N (Fin r)` on `ℚ ⊗[ℤ] Additive (Abelianization N)`
   using a basis of pure tensors `1 ⊗ₜ of (g i)` (`g : Fin r → N`), together with the induced real
   conjugation action `act : G → (Euclid (Fin r) →L[ℝ] Euclid (Fin r))`, rounding, and similarity
   blocks via `AmenUP.SolvableLinear.exists_plane_solvable`.
2. Run Stage 1 (`Poly.base_returns`) on the finitely generated nilpotent quotient `H / N`, and then
   Stage 2 (`install_vLayers` / `from_vBlocks`) on `Euclid (Fin r)` to obtain a finite set `T ⊆ G`
   providing a full winning menu on `I × Metric.sphere 0 1`.
3. **Delayed finitely generated subgroup closure**: compactness extracts a finite set `A_fin ⊆ N`
   of winning increments. Let `N₀ = Subgroup.closure A_fin`. Any proper `ℚ`-subspace yields a unit
   covector contradicting `UniqueProds G`, so `abelianizationRatMap N₀.subtype` is surjective,
   hence bijective by `nilpotent_subgroup_abelianizationRatMap_bijective`. Pulling back the menu
   along the induced real linear isomorphism `Euclid (Fin r) ≃L[ℝ] Euclid P₀` feeds directly into
   `Poly.nil_tracking N₀` and `Poly.trapped`.
-/

@[expose] public section
noncomputable section

namespace AmenUP.Obstruction

open scoped TensorProduct Pointwise RealInnerProductSpace commutatorElement
open Set Filter Topology Subgroup Poly AmenUP.DelayedClosure AmenUP.SolvableLinear

/-! ### Part 1: Rationalized horizontal grid for a non-FG finite-rank nilpotent kernel -/

/-- A rational horizontal coordinate grid on a normal subgroup `N ◁ G`, built from a `ℚ`-basis of
`ℚ ⊗[ℤ] Additive (Abelianization N)` consisting of pure tensors `1 ⊗ₜ of (g i)`. -/
structure RatGrid {G : Type} [Group G] (N : Subgroup G) [N.Normal] (r : ℕ) where
  /-- Chosen `ℚ`-basis of `ℚ ⊗[ℤ] Additive (Abelianization N)`. -/
  b : Module.Basis (Fin r) ℚ (ℚ ⊗[ℤ] Additive (Abelianization N))
  /-- Lifts in `N` whose pure tensors give the basis `b`. -/
  gen : Fin r → N
  b_eq : ∀ i : Fin r, b i = (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of (gen i))

/-- Construct a `RatGrid N r` with `0 < r` from any nontrivial torsion-free nilpotent `N` of
finite abelianization rank. -/
lemma ratGrid_exists {G : Type} [Group G] (N : Subgroup G) [N.Normal]
    [IsMulTorsionFree N] [Group.IsNilpotent N] [Nontrivial N]
    (hr : HasFiniteTorsionFreeRank (Abelianization N)) :
    ∃ (r : ℕ), 0 < r ∧ Nonempty (RatGrid N r) := by
  let VQ := ℚ ⊗[ℤ] Additive (Abelianization N)
  haveI : Module.Finite ℚ VQ := hr
  haveI : Nontrivial VQ := nontrivial_abelianizationRat_of_nontrivial_torsionFree_nilpotent
  let r : ℕ := Module.finrank ℚ VQ
  have hr_pos : 0 < r := Module.finrank_pos
  let b₀ : Module.Basis (Fin r) ℚ VQ := Module.finBasis ℚ VQ
  have hpure : ∀ i : Fin r, ∃ (d : ℕ) (g : N), 0 < d ∧
      b₀ i = ((1 : ℚ) / (d : ℚ)) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of g) := by
    intro i
    obtain ⟨d, m, hd, hm⟩ := rat_tensor_exists_pure (b₀ i)
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (Additive.toMul m)
    refine ⟨d, g, hd, ?_⟩
    rw [hm]; congr 1
    exact Additive.toMul.injective (show Additive.toMul m = Abelianization.of g from hg.symm)
  choose d g hd hbg using hpure
  let u : Fin r → ℚˣ := fun i => Units.mk0 (d i : ℚ) (Nat.cast_ne_zero.mpr (hd i).ne')
  let b : Module.Basis (Fin r) ℚ VQ := b₀.unitsSMul u
  refine ⟨r, hr_pos, ⟨⟨b, g, fun i => ?_⟩⟩⟩
  rw [show b i = (d i : ℚ) • b₀ i from by
    simp [b, Module.Basis.unitsSMul_apply, u, Units.smul_def],
    hbg i, TensorProduct.smul_tmul', smul_eq_mul,
    mul_one_div_cancel (Nat.cast_ne_zero (R := ℚ).mpr (hd i).ne')]

namespace RatGrid

variable {G : Type} [Group G] {N : Subgroup G} [N.Normal] {r : ℕ} (D : RatGrid N r)

/-- Rational coordinates `N → Fin r → ℚ`. -/
def q (x : N) : Fin r → ℚ :=
  D.b.repr ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of x))

/-- Real coordinates `N → Euclid (Fin r)`. -/
def v (x : N) : Euclid (Fin r) :=
  WithLp.toLp 2 (fun i => (D.q x i : ℝ))

lemma q_mul (x y : N) : D.q (x * y) = D.q x + D.q y := by
  ext i
  simp only [q, map_mul, ofMul_mul, TensorProduct.tmul_add, map_add, Finsupp.coe_add, Pi.add_apply]

lemma q_one : D.q 1 = 0 := by
  ext i; simp [q]

lemma q_inv (x : N) : D.q x⁻¹ = -D.q x :=
  eq_neg_of_add_eq_zero_left (by rw [← D.q_mul, inv_mul_cancel, D.q_one])

lemma q_gen (i : Fin r) : D.q (D.gen i) = Pi.single i 1 := by
  ext j
  simp only [q, ← D.b_eq i, Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]

lemma plus (x y : N) : D.v (x * y) = D.v x + D.v y := by
  ext i; simp [v, D.q_mul]

lemma zero : D.v 1 = 0 := by
  ext i; simp [v, D.q_one]

lemma neg (x : N) : D.v x⁻¹ = -D.v x := by
  ext i; simp [v, D.q_inv]

lemma v_zpow (x : N) (k : ℤ) : D.v (x ^ k) = (k : ℝ) • D.v x := by
  have hnat : ∀ n : ℕ, D.v (x ^ n) = (n : ℝ) • D.v x := by
    intro n
    induction n with
    | zero => simp [D.zero]
    | succ n ih => rw [pow_succ, D.plus, ih, Nat.cast_succ, add_smul, one_smul]
  cases k with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc, D.neg, hnat (n + 1), Int.cast_negSucc, neg_smul]

lemma v_gen (i : Fin r) : D.v (D.gen i) = EuclideanSpace.single i 1 := by
  ext j
  by_cases h : j = i
  · subst h; simp [v, D.q_gen]
  · simp [v, D.q_gen, h]

/-- Conjugation by `x : G` induces a `ℚ`-linear endomorphism of `ℚ ⊗[ℤ] Additive (Abelianization N)`. -/
def conjQ (N : Subgroup G) [N.Normal] (x : G) :
    (ℚ ⊗[ℤ] Additive (Abelianization N)) →ₗ[ℚ] (ℚ ⊗[ℤ] Additive (Abelianization N)) :=
  abelianizationRatMap (MulAut.conjNormal x).toMonoidHom

lemma conjQ_tmul (N : Subgroup G) [N.Normal] (x : G) (a : N) :
    conjQ N x ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of a)) =
      (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of (rotate N x a)) := by
  change (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul
    (Abelianization.map (MulAut.conjNormal x).toMonoidHom (Abelianization.of a)) = _
  rw [Abelianization.map_of]
  rfl

lemma conjQ_one (N : Subgroup G) [N.Normal] : conjQ N 1 = LinearMap.id := by
  ext a
  obtain ⟨n, hn⟩ := QuotientGroup.mk_surjective (Additive.toMul a)
  have ha : a = Additive.ofMul (Abelianization.of n) :=
    Additive.toMul.injective (show Additive.toMul a = Abelianization.of n from hn.symm)
  change conjQ N 1 ((1 : ℚ) ⊗ₜ[ℤ] a) = (1 : ℚ) ⊗ₜ[ℤ] a
  rw [ha, conjQ_tmul, rotate_one]

lemma conjQ_mul (N : Subgroup G) [N.Normal] (x y : G) :
    conjQ N (x * y) = (conjQ N x).comp (conjQ N y) := by
  ext a
  obtain ⟨n, hn⟩ := QuotientGroup.mk_surjective (Additive.toMul a)
  have ha : a = Additive.ofMul (Abelianization.of n) :=
    Additive.toMul.injective (show Additive.toMul a = Abelianization.of n from hn.symm)
  change conjQ N (x * y) ((1 : ℚ) ⊗ₜ[ℤ] a) = conjQ N x (conjQ N y ((1 : ℚ) ⊗ₜ[ℤ] a))
  rw [ha, conjQ_tmul, conjQ_tmul, conjQ_tmul, rotate_mul]

/-- The matrix of `conjQ N x` in basis `D.b`, cast to `ℝ`. -/
def matR (x : G) : Matrix (Fin r) (Fin r) ℝ :=
  (LinearMap.toMatrix D.b D.b (conjQ N x)).map (Rat.castHom ℝ)

/-- Existence of a real continuous linear map representing conjugation by `x` on `Euclid (Fin r)`. -/
lemma act_exists (x : G) :
    ∃ A : Euclid (Fin r) →L[ℝ] Euclid (Fin r), ∀ a : N, A (D.v a) = D.v (rotate N x a) := by
  let A : Euclid (Fin r) →L[ℝ] Euclid (Fin r) :=
    ((WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm.toLinearMap.comp
      ((Matrix.toLin' (D.matR x)).comp
        (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).toLinearMap)).toContinuousLinearMap
  refine ⟨A, fun a => ?_⟩
  ext j
  have hmat := LinearMap.toMatrix_mulVec_repr D.b D.b (conjQ N x)
    ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of a))
  have hq : D.q (rotate N x a) j =
      ((LinearMap.toMatrix D.b D.b (conjQ N x)).mulVec (D.q a)) j := by
    have h1 := congrFun hmat.symm j
    simpa only [q, conjQ_tmul] using h1
  change ∑ k : Fin r, (LinearMap.toMatrix D.b D.b (conjQ N x) j k : ℝ) * (D.q a k : ℝ) =
    (D.q (rotate N x a) j : ℝ)
  rw [hq]
  simp only [Matrix.mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul]

/-- Real linear conjugation action `G → (Euclid (Fin r) →L[ℝ] Euclid (Fin r))`, kept opaque to
the kernel via `Classical.choose` just like `Poly.Grid.act`. -/
def act (x : G) : Euclid (Fin r) →L[ℝ] Euclid (Fin r) :=
  (D.act_exists x).choose

lemma act_v (x : G) (a : N) : D.act x (D.v a) = D.v (rotate N x a) :=
  (D.act_exists x).choose_spec a

lemma determine (f g : Euclid (Fin r) →L[ℝ] Euclid (Fin r))
    (h : ∀ a : N, f (D.v a) = g (D.v a)) (w : Euclid (Fin r)) : f w = g w := by
  suffices f.toLinearMap = g.toLinearMap from LinearMap.congr_fun this w
  apply (PiLp.basisFun 2 ℝ (Fin r)).ext
  intro i
  have he : (PiLp.basisFun 2 ℝ (Fin r)) i = D.v (D.gen i) := by
    ext j; by_cases hj : j = i <;> simp [D.v_gen, hj]
  rw [he]
  exact h (D.gen i)

lemma act_one (w : Euclid (Fin r)) : D.act 1 w = w := by
  apply D.determine (D.act 1) (ContinuousLinearMap.id ℝ _) _ w
  intro a; rw [D.act_v, rotate_one]; rfl

lemma act_mul (x y : G) (w : Euclid (Fin r)) : D.act (x * y) w = D.act x (D.act y w) := by
  apply D.determine (D.act (x * y)) ((D.act x).comp (D.act y)) _ w
  intro a; rw [ContinuousLinearMap.comp_apply, D.act_v, D.act_v, D.act_v, rotate_mul]

lemma inner_trivial (x : G) (hx : x ∈ N) (a : N) : D.v (rotate N x a) = D.v a := by
  have e : rotate N x a = (⟨x, hx⟩ : N) * a * (⟨x, hx⟩ : N)⁻¹ := rfl
  rw [e, D.plus, D.plus, D.neg]; abel

lemma act_trivial_N (x : G) (hx : x ∈ N) (w : Euclid (Fin r)) : D.act x w = w := by
  suffices (D.act x).toLinearMap = LinearMap.id from LinearMap.congr_fun this w
  apply (PiLp.basisFun 2 ℝ (Fin r)).ext
  intro i
  have he : (PiLp.basisFun 2 ℝ (Fin r)) i = D.v (D.gen i) := by
    ext j; by_cases h : j = i <;> simp [D.v_gen, h]
  rw [he]
  change D.act x (D.v (D.gen i)) = D.v (D.gen i)
  rw [D.act_v, D.inner_trivial x hx]

/-- Rounding: approximate `n • w` within `√r` by a word in `D.gen`. -/
lemma round (w : Euclid (Fin r)) :
    ∃ (a : ℕ → N) (C : ℝ), ∀ n : ℕ, ‖D.v (a n) - (n : ℝ) • w‖ ≤ C := by
  let mkWord (z : Fin r → ℤ) : N :=
    (List.finRange r).foldr (fun i acc => D.gen i ^ z i * acc) 1
  have hv_fold : ∀ (L : List (Fin r)) (z : Fin r → ℤ),
      D.v (L.foldr (fun i acc => D.gen i ^ z i * acc) 1) =
        (L.map fun i => (z i : ℝ) • D.v (D.gen i)).sum := by
    intro L z
    induction L with
    | nil => simp [D.zero]
    | cons i L ih => rw [List.foldr_cons, D.plus, D.v_zpow, ih, List.map_cons, List.sum_cons]
  have hv_mk (z : Fin r → ℤ) : D.v (mkWord z) = WithLp.toLp 2 (fun i => (z i : ℝ)) := by
    rw [hv_fold]
    have hsum : ((List.finRange r).map fun i => (z i : ℝ) • D.v (D.gen i)).sum =
        ∑ i : Fin r, (z i : ℝ) • EuclideanSpace.single i 1 := by
      have h1 : ∀ i : Fin r, (z i : ℝ) • D.v (D.gen i) = (z i : ℝ) • EuclideanSpace.single i 1 :=
        fun i => by rw [D.v_gen]
      simp_rw [h1]
      exact (Fin.sum_univ_def _).symm
    rw [hsum]
    ext j
    simp [EuclideanSpace.single, Pi.single_apply]
  refine ⟨fun n => mkWord (fun i => ⌊(n : ℝ) * w i⌋), Real.sqrt r, fun n => ?_⟩
  rw [hv_mk, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  calc ∑ i : Fin r, ‖(⌊(n : ℝ) * w i⌋ : ℝ) - (n : ℝ) * w i‖ ^ 2
      ≤ ∑ _i : Fin r, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith [Int.floor_le ((n : ℝ) * w i), Int.lt_floor_add_one ((n : ℝ) * w i)]
    _ = r := by simp

/-- Avoiding any finite subset `J ⊆ G` along a ray `n • w`. -/
lemma approx (w : Euclid (Fin r)) (hw : w ≠ 0) :
    ∃ (a : ℕ → N) (C : ℝ),
      (∀ n : ℕ, ‖D.v (a n) - (n : ℝ) • w‖ ≤ C) ∧
      ∀ J : Set G, J.Finite → ∀ᶠ n in atTop, (a n : G) ∉ J := by
  obtain ⟨a, C, ha⟩ := D.round w
  refine ⟨a, C, ha, fun J fj => ?_⟩
  have fin : (N.subtype ⁻¹' J).Finite := fj.preimage N.subtype_injective.injOn
  obtain ⟨B, hB⟩ := (fin.image fun z => ‖D.v z‖).exists_le
  obtain ⟨k, hk⟩ := exists_nat_gt ((B + C) / ‖w‖)
  filter_upwards [eventually_ge_atTop k] with n hn mem
  have small : ‖D.v (a n)‖ ≤ B := hB _ ⟨a n, mem, rfl⟩
  have big := (div_lt_iff₀ (norm_pos_iff.mpr hw)).mp
    (hk.trans_le (by exact_mod_cast hn : (k : ℝ) ≤ n))
  have le := norm_sub_le (D.v (a n)) (D.v (a n) - (n : ℝ) • w)
  rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg (by positivity)] at le
  linarith [ha n]

/-! ### Part 2: Invariant subspaces, no fixed vectors, and similarity blocks -/

/-- `B` is invariant under the conjugation action of `G`. -/
def Stable (B : Submodule ℝ (Euclid (Fin r))) : Prop :=
  ∀ g : G, ∀ w ∈ B, D.act g w ∈ B

/-- `B` is invariant under `K ≤ G`. -/
def Invariant (B : Submodule ℝ (Euclid (Fin r))) (K : Subgroup G) : Prop :=
  ∀ k ∈ K, ∀ w ∈ B, D.act k w ∈ B

/-- `K` acts trivially modulo `B`. -/
def TrivialOn (B : Submodule ℝ (Euclid (Fin r))) (K : Subgroup G) : Prop :=
  ∀ k ∈ K, ∀ w, D.act k w - w ∈ B

lemma moves {H : Subgroup G}
    (hnoinv : ∀ (J : Subgroup G) [J.Normal] [J.FiniteIndex], J ≤ H →
      ∀ f : N →* Multiplicative ℝ,
        (∀ (j : J) (n : N),
          f ⟨j.1 * n.1 * j.1⁻¹, Subgroup.Normal.conj_mem inferInstance n.1 n.2 j.1⟩ = f n) →
        f = 1)
    {K : Subgroup G} [K.Normal] [K.FiniteIndex] (hKH : K ≤ H)
    (B : Submodule ℝ (Euclid (Fin r))) (pr : B ≠ ⊤) :
    ¬ D.TrivialOn B K := by
  intro ht
  have nt : Nontrivial (Euclid (Fin r) ⧸ B) := by
    by_contra! ss
    exact pr (Submodule.eq_top_iff'.mpr fun w =>
      (Submodule.Quotient.mk_eq_zero B).mp (Subsingleton.elim _ _))
  haveI : FiniteDimensional ℝ (Euclid (Fin r) ⧸ B) := inferInstance
  let bQ := Module.finBasis ℝ (Euclid (Fin r) ⧸ B)
  have hpos : 0 < Module.finrank ℝ (Euclid (Fin r) ⧸ B) := Module.finrank_pos
  let i₀ : Fin (Module.finrank ℝ (Euclid (Fin r) ⧸ B)) := ⟨0, hpos⟩
  let ℓ : (Euclid (Fin r) ⧸ B) →ₗ[ℝ] ℝ := bQ.coord i₀
  let f : N →* Multiplicative ℝ :=
    MonoidHom.mk' (fun a => Multiplicative.ofAdd (ℓ (B.mkQ (D.v a))))
      (fun a b => by simp [D.plus, ← ofAdd_add])
  have hfinv : ∀ (j : K) (a : N),
      f ⟨j.1 * a.1 * j.1⁻¹, Subgroup.Normal.conj_mem inferInstance a.1 a.2 j.1⟩ = f a := by
    intro j a
    apply Multiplicative.toAdd.injective
    change ℓ (B.mkQ (D.v (rotate N j.1 a))) = ℓ (B.mkQ (D.v a))
    rw [← D.act_v]
    congr 1
    exact (Submodule.Quotient.eq B).mpr (ht j.1 j.2 (D.v a))
  have hf1 : f = 1 := hnoinv K hKH f hfinv
  have hzero : ℓ.comp B.mkQ = 0 := by
    apply (PiLp.basisFun 2 ℝ (Fin r)).ext
    intro i
    have he : (PiLp.basisFun 2 ℝ (Fin r)) i = D.v (D.gen i) := by
      ext j; by_cases h : j = i <;> simp [D.v_gen, h]
    rw [he]
    have hfi := congrArg (fun g : N →* Multiplicative ℝ => Multiplicative.toAdd (g (D.gen i))) hf1
    simpa [f] using hfi
  have hℓ0 : ℓ (bQ i₀) = 0 := by
    obtain ⟨w, hw⟩ := B.mkQ_surjective (bQ i₀)
    rw [← hw]
    exact LinearMap.congr_fun hzero w
  have hℓ1 : ℓ (bQ i₀) = 1 := by simp [ℓ]
  linarith

lemma trivial_N (B : Submodule ℝ (Euclid (Fin r))) : D.TrivialOn B N := fun x hx w => by
  rw [D.act_trivial_N x hx, sub_self]; exact B.zero_mem

lemma central_element {H : Subgroup G}
    (hnoinv : ∀ (J : Subgroup G) [J.Normal] [J.FiniteIndex], J ≤ H →
      ∀ f : N →* Multiplicative ℝ,
        (∀ (j : J) (n : N),
          f ⟨j.1 * n.1 * j.1⁻¹, Subgroup.Normal.conj_mem inferInstance n.1 n.2 j.1⟩ = f n) →
        f = 1)
    {K : Subgroup G} [K.Normal] [K.FiniteIndex] (hKH : K ≤ H)
    (B : Submodule ℝ (Euclid (Fin r))) (pr : B ≠ ⊤)
    (stop : ∃ n, K.lowerCentralSeries n ≤ N) :
    ∃ x ∈ K, (∃ w, D.act x w - w ∉ B) ∧
      ∀ k ∈ K, ∀ w, D.act x (D.act k w) - D.act k (D.act x w) ∈ B := by
  classical
  have ex : ∃ n, D.TrivialOn B (K.lowerCentralSeries n) := by
    obtain ⟨n, h⟩ := stop
    exact ⟨n, fun g hg => D.trivial_N B g (h hg)⟩
  have h := Nat.find_spec ex
  have pos : Nat.find ex ≠ 0 := by
    intro e; rw [e] at h; exact D.moves hnoinv hKH B pr h
  obtain ⟨i, ei⟩ := Nat.exists_eq_succ_of_ne_zero pos
  have bad := Nat.find_min ex (show i < Nat.find ex by omega)
  unfold TrivialOn at bad; push_neg at bad
  obtain ⟨x, hx, w, hw⟩ := bad
  refine ⟨x, lowerCentralSeries_le_self _ _ hx, ⟨w, hw⟩, fun k hk z => ?_⟩
  rw [ei, lowerCentralSeries_succ] at h
  have c := h _ (commutator_mem_commutator hx hk) (D.act (k * x) z)
  rw [← D.act_mul, show ⁅x, k⁆ * (k * x) = x * k by rw [commutatorElement_def]; group,
    D.act_mul, D.act_mul] at c
  exact c

lemma no_fixed {H : Subgroup G}
    (hnoinv : ∀ (J : Subgroup G) [J.Normal] [J.FiniteIndex], J ≤ H →
      ∀ f : N →* Multiplicative ℝ,
        (∀ (j : J) (n : N),
          f ⟨j.1 * n.1 * j.1⁻¹, Subgroup.Normal.conj_mem inferInstance n.1 n.2 j.1⟩ = f n) →
        f = 1)
    {K : Subgroup G} [K.Normal] [K.FiniteIndex] (hKH : K ≤ H)
    (stop : ∃ n, K.lowerCentralSeries n ≤ N)
    (B : Submodule ℝ (Euclid (Fin r))) (st : D.Invariant B K)
    (w : Euclid (Fin r)) (fix : ∀ k ∈ K, D.act k w - w ∈ B) : w ∈ B := by
  induction B using (IsNoetherian.wf (inferInstance : IsNoetherian ℝ (Euclid (Fin r)))).induction
      generalizing w with
  | ind B ih =>
    by_contra out
    obtain ⟨x, hx, ⟨a, ha⟩, comm⟩ := D.central_element hnoinv hKH B
      (fun e => out (by simp [e])) stop
    let S := (D.act x).toLinearMap - LinearMap.id
    have e (z) : S z = D.act x z - z := rfl
    have eq (k) (hk : k ∈ K) (z) : S (D.act k z) - D.act k (S z) ∈ B := by
      rw [e, e, map_sub, sub_sub_sub_cancel_right]
      exact comm _ hk _
    let C := B.comap S
    have gt : B < C := lt_of_le_not_ge (fun z hz => B.sub_mem (st _ hx z hz) hz)
      (fun h => out (h (show w ∈ C from fix x hx)))
    have ci : D.Invariant C K := fun k hk z hz =>
      (B.sub_mem_iff_left (st _ hk _ hz)).mp (eq k hk z)
    let L := B ⊔ LinearMap.range S
    have left : B ≤ L := le_sup_left
    have right : LinearMap.range S ≤ L := le_sup_right
    have gl : B < L := lt_of_le_not_ge le_sup_left
      (fun h => ha (h (show S a ∈ L from right (LinearMap.mem_range_self S a))))
    have li : D.Invariant L K := by
      intro k hk z hz
      obtain ⟨b, hb, _, ⟨u, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hz
      rw [map_add]
      apply L.add_mem (left (st _ hk _ hb))
      have hu : S (D.act k u) ∈ L := right (LinearMap.mem_range_self _ _)
      exact (L.sub_mem_iff_right hu).mp (left (eq k hk u))
    have wl : w ∈ L := ih L gl li w (fun k hk => left (fix k hk))
    obtain ⟨b, hb, _, ⟨z, rfl⟩, hw⟩ := Submodule.mem_sup.mp wl
    subst w
    have fz (k) (hk : k ∈ K) : D.act k z - z ∈ C := by
      change S _ ∈ B
      rw [map_sub]
      have ft := fix k hk
      rw [map_add, add_sub_add_comm] at ft
      have hz := (B.add_mem_iff_right (B.sub_mem (st _ hk _ hb) hb)).mp ft
      simpa only [sub_add_sub_cancel] using B.add_mem (eq k hk z) hz
    exact out (B.add_mem hb (ih C gt ci z fz))

/-- Quotient representation of `G` on `Euclid (Fin r) ⧸ B`. -/
def onQuotient {B : Submodule ℝ (Euclid (Fin r))} (st : D.Stable B) :
    G →* Module.End ℝ (Euclid (Fin r) ⧸ B) where
  toFun g := B.mapQ B (D.act g).toLinearMap (fun _ h => st _ _ h)
  map_one' := by
    apply LinearMap.ext; intro z
    obtain ⟨w, rfl⟩ := B.mkQ_surjective z
    exact congrArg B.mkQ (D.act_one w)
  map_mul' g h := by
    apply LinearMap.ext; intro z
    obtain ⟨w, rfl⟩ := B.mkQ_surjective z
    exact congrArg B.mkQ (D.act_mul g h w)

lemma acts {B : Submodule ℝ (Euclid (Fin r))} (st : D.Stable B) (g : G) (z : Euclid (Fin r)) :
    D.onQuotient st g (B.mkQ z) = B.mkQ (D.act g z) := rfl

lemma plane {H : Subgroup G} [H.FiniteIndex] [Group.IsSolvable H]
    [Group.IsNilpotent (H ⧸ N.subgroupOf H)]
    (hnoinv : ∀ (J : Subgroup G) [J.Normal] [J.FiniteIndex], J ≤ H →
      ∀ f : N →* Multiplicative ℝ,
        (∀ (j : J) (n : N),
          f ⟨j.1 * n.1 * j.1⁻¹, Subgroup.Normal.conj_mem inferInstance n.1 n.2 j.1⟩ = f n) →
        f = 1)
    {B : Submodule ℝ (Euclid (Fin r))} (st : D.Stable B) (pr : B ≠ ⊤) :
    ∃ K : Subgroup G, K.Normal ∧ K.FiniteIndex ∧ ∃ f : ℂ →ₗ[ℝ] (Euclid (Fin r) ⧸ B), f ≠ 0 ∧
      ∃ c : K →* ℂ, c ≠ 1 ∧ ∀ k : K, ∀ z, D.onQuotient st k (f z) = f (c k * z) := by
  haveI : Nontrivial (Euclid (Fin r) ⧸ B) := by
    by_contra! ss
    exact pr (Submodule.eq_top_iff'.mpr fun w =>
      (Submodule.Quotient.mk_eq_zero B).mp (Subsingleton.elim _ _))
  obtain ⟨J, fj, f, nf, χ, hχ⟩ := exists_plane_solvable ((D.onQuotient st).comp H.subtype)
  haveI := fj
  haveI : (J.map H.subtype).FiniteIndex := finiteIndex_map_subtype H J
  let K : Subgroup G := (J.map H.subtype).normalCore
  have sub : K ≤ H := (normalCore_le _).trans (map_subtype_le J)
  let j : K →* J := (Subgroup.inclusion sub).codRestrict J (by
    intro k
    obtain ⟨a, ha, ea⟩ := (J.map H.subtype).normalCore_le k.property
    exact (show a = Subgroup.inclusion sub k from Subtype.ext ea) ▸ ha)
  let c := χ.comp j
  have eq (k : K) (z : ℂ) : D.onQuotient st k (f z) = f (c k * z) := hχ (j k) z
  refine ⟨K, inferInstance, inferInstance, f, nf, c, ?_, eq⟩
  intro one
  have hstop : ∃ n, K.lowerCentralSeries n ≤ N := by
    obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp
      (inferInstance : Group.IsNilpotent (H ⧸ N.subgroupOf H))
    refine ⟨n, ?_⟩
    have hmap : ((⊤ : Subgroup H).lowerCentralSeries n).map (QuotientGroup.mk' (N.subgroupOf H)) = ⊥ := by
      rw [Subgroup.map_lowerCentralSeries,
        Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _), hn]
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hmap
    have hHle : H.lowerCentralSeries n ≤ N := by
      have hsub := Subgroup.map_mono (f := H.subtype) hmap
      rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top, Subgroup.range_subtype] at hsub
      exact hsub.trans (by
        rintro _ ⟨x, hx, rfl⟩; exact hx)
    exact (Subgroup.lowerCentralSeries_mono n sub).trans hHle
  apply nf
  ext1 z
  obtain ⟨w, hw⟩ := B.mkQ_surjective (f z)
  change f z = 0
  rw [← hw]
  apply (Submodule.Quotient.mk_eq_zero B).mpr
  refine D.no_fixed hnoinv sub hstop B (fun k _ => st k) w ?_
  intro k hk
  apply (Submodule.Quotient.eq B).mp
  have e := eq ⟨k, hk⟩ z
  rw [one, MonoidHom.one_apply, one_mul, ← hw] at e
  exact e

end RatGrid

/-! ### Part 3: Similarity blocks and Stage 2 menu without a `Geometry` on `N` -/

/-- Similarity block for a `RatGrid N r` modulo a subspace `B`. -/
structure VBlock {G : Type} [Group G] {N : Subgroup G} [N.Normal] {r : ℕ}
    (D : RatGrid N r) (H : Subgroup G) (B : Submodule ℝ (Euclid (Fin r)))
    (J : Type) [Fintype J] where
  /-- Continuous linear embedding of the similarity block into `Euclid (Fin r)`. -/
  j : Euclid J →L[ℝ] Euclid (Fin r)
  /-- Positive scalar scaling character of `H` on the block. -/
  χ : H →* ℝ
  pos : ∀ h, 0 < χ h
  /-- Orthogonal rotation part of the `H`-action on the block. -/
  ρ : H →* (Euclid J ≃ₗᵢ[ℝ] Euclid J)
  free : ∀ z : Euclid J, z ≠ 0 → (∀ h, ρ h z = z) → χ ≠ 1
  action : ∀ (h : H) z, D.act h (j z) - χ h • j (ρ h z) ∈ B

/-- Existence of similarity blocks for every proper `G`-stable subspace `B`. -/
def HasVBlocks {G : Type} [Group G] {N : Subgroup G} [N.Normal] {r : ℕ} (D : RatGrid N r) : Prop :=
  ∀ B : Submodule ℝ (Euclid (Fin r)), D.Stable B → B ≠ ⊤ →
    ∃ H : Subgroup G, H.Normal ∧ H.FiniteIndex ∧
      ∃ (J : Type) (_ : Fintype J) (b : VBlock D H B J) (z : Euclid J), b.j z ∉ B

lemma RatGrid.hasVBlocks {G : Type} [Group G] {N H : Subgroup G} [N.Normal]
    [H.FiniteIndex] [Group.IsSolvable H] [Group.IsNilpotent (H ⧸ N.subgroupOf H)]
    (hnoinv : ∀ (J : Subgroup G) [J.Normal] [J.FiniteIndex], J ≤ H →
      ∀ f : N →* Multiplicative ℝ,
        (∀ (j : J) (n : N),
          f ⟨j.1 * n.1 * j.1⁻¹, Subgroup.Normal.conj_mem inferInstance n.1 n.2 j.1⟩ = f n) →
        f = 1)
    {r : ℕ} (D : RatGrid N r) : HasVBlocks D := by
  intro B st pr
  obtain ⟨K, nk, fk, f, nf, c, nc, eq⟩ := D.plane hnoinv st pr
  obtain ⟨s, hs⟩ := B.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr B.mkQ_surjective)
  let j := (s.comp (f.comp Plane.coord.toLinearEquiv.toLinearMap)).toContinuousLinearMap
  have val (z : Plane.R2) : B.mkQ (j z) = f (Plane.coord z) :=
    LinearMap.congr_fun hs (f (Plane.coord z))
  have action (k : K) (z : Plane.R2) :
      D.act k (j z) - Plane.rate c k • j (Plane.turns c k z) ∈ B := by
    apply (Submodule.Quotient.eq B).mp
    change B.mkQ _ = B.mkQ _
    rw [← D.acts st, val, eq, Plane.polar, map_smul, map_smul, val]
  let b : VBlock D K B (Fin 2) :=
    ⟨j, Plane.rate c, Plane.positive c, Plane.turns c, Plane.free c nc, action⟩
  have ex : ∃ z : ℂ, f z ≠ 0 := by by_contra! zero; exact nf (LinearMap.ext zero)
  obtain ⟨z, hz⟩ := ex
  refine ⟨K, nk, fk, Fin 2, inferInstance, b, Plane.coord.symm z, fun h => hz ?_⟩
  have e : B.mkQ (j (Plane.coord.symm z)) = 0 := (Submodule.Quotient.mk_eq_zero B).mpr h
  rwa [val, LinearIsometryEquiv.apply_symm_apply] at e

namespace VBlock

variable {G : Type} [Group G] {N H : Subgroup G} [N.Normal] {r : ℕ}
  {D : RatGrid N r} {B : Submodule ℝ (Euclid (Fin r))} {J : Type} [Fintype J]
  (b : VBlock D H B J)

/-- Translate a similarity block by the `G`-action of `x : G`. -/
def shift [H.Normal] (stable : D.Stable B) (x : G) : VBlock D H B J where
  j := (D.act x).comp b.j
  χ := b.χ.comp (MulAut.conjNormal x⁻¹).toMonoidHom
  pos := fun _ => b.pos _
  ρ := b.ρ.comp (MulAut.conjNormal x⁻¹).toMonoidHom
  free := by
    intro z nz hz bad
    apply b.free z nz
    · intro h
      obtain ⟨k, rfl⟩ := (MulAut.conjNormal (H := H) x⁻¹).surjective h
      exact hz k
    · ext h
      obtain ⟨k, rfl⟩ := (MulAut.conjNormal (H := H) x⁻¹).surjective h
      exact DFunLike.congr_fun bad k
  action := by
    intro h z
    let k : H := MulAut.conjNormal x⁻¹ h
    have e : x * k.val = h.val * x := by simp [k, mul_assoc]
    have hm := stable x _ (b.action k z)
    rw [map_sub, map_smul, ← D.act_mul, e, D.act_mul] at hm
    exact hm

lemma test (stable : D.Stable B) {u} (hu : u ∈ Ann B) (g : G) (h : H) (z : Euclid J) :
    ⟪u, D.act (g * h.val) (b.j z)⟫ = b.χ h * ⟪u, D.act g (b.j (b.ρ h z))⟫ := by
  have e := hu.2 _ (stable g _ (b.action h z))
  rwa [map_sub, map_smul, inner_sub_right, real_inner_smul_right, sub_eq_zero, ← D.act_mul] at e

lemma more [H.Normal] (stable : D.Stable B) (v : Euclid J) (outside : b.j v ∉ B) :
    ∃ C : Submodule ℝ (Euclid (Fin r)), B < C ∧ D.Stable C ∧
    ∀ u ∈ Ann B \ Ann C, ∀ i : G,
      ∃ (a : VBlock D H B J) (w : Euclid J), ⟪u, D.act i (a.j w)⟫ ≠ 0 := by
  let S := Set.range fun p : G × Euclid J => D.act p.1 (b.j p.2)
  let C := Submodule.span ℝ ((B : Set (Euclid (Fin r))) ∪ S)
  have sub : B ≤ C := fun _ hx => Submodule.subset_span (.inl hx)
  have inc (x : G) (w : Euclid J) : D.act x (b.j w) ∈ C :=
    Submodule.subset_span (.inr ⟨(x, w), rfl⟩)
  refine ⟨C, lt_of_le_not_ge sub (fun le => outside (le (by simpa [D.act_one] using inc 1 v))), ?_, ?_⟩
  · intro g
    change C ≤ C.comap (D.act g).toLinearMap
    apply Submodule.span_le.mpr
    rintro _ (h | ⟨⟨x, w⟩, rfl⟩)
    · exact sub (stable _ _ h)
    exact show D.act g (D.act x (b.j w)) ∈ C by rw [← D.act_mul]; exact inc _ _
  · intro u hu i
    by_contra! no
    apply hu.2
    have ker : C ≤ LinearMap.ker (innerSL ℝ u).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ (h | ⟨⟨x, w⟩, rfl⟩)
      · exact hu.1.2 _ h
      have e := no (b.shift stable (i⁻¹ * x)) w
      change ⟪u, D.act i (D.act (i⁻¹ * x) (b.j w))⟫ = 0 at e
      rw [← D.act_mul, mul_inv_cancel_left] at e
      exact e
    exact ⟨hu.1.1, fun _ hv => ker hv⟩

lemma scale (stable : D.Stable B) (z : Euclid J) (fix : ∀ h, b.ρ h z = z)
    (t : H) (g : G) (n : ℕ) {u} (hu : u ∈ Ann B) :
    b.χ t ^ n * ⟪u, D.act g (b.j z)⟫ = ⟪u, D.act (g * t.val ^ n) (b.j z)⟫ := by
  rw [← Subgroup.coe_pow, b.test stable hu g (t ^ n), fix, map_pow]

lemma rectangle (i : G) {u : Euclid (Fin r)} {z : Euclid J}
    (pos : 0 < ⟪u, D.act i (b.j z)⟫) :
    ∃ O ∈ 𝓝 u, ∃ W ∈ 𝓝 z, ∀ v ∈ O, ∀ w ∈ W, 0 < ⟪v, D.act i (b.j w)⟫ := by
  have op : IsOpen {p : Euclid (Fin r) × Euclid J | 0 < ⟪p.1, D.act i (b.j p.2)⟫} :=
    isOpen_lt continuous_const (continuous_fst.inner
      ((D.act i).continuous.comp (b.j.continuous.comp continuous_snd)))
  obtain ⟨O, ho, W, hw, sub⟩ := mem_nhds_prod_iff.mp (op.mem_nhds (x := (u, z)) pos)
  exact ⟨O, ho, W, hw, fun v hv w hw' => sub (a := (v, w)) ⟨hv, hw'⟩⟩

end VBlock

section VMenu

variable {G : Type} [Group G] {N : Subgroup G} [N.Normal] {r : ℕ} (D : RatGrid N r)

/-- Winning move in `G` relative to `D.v : N → Euclid (Fin r)` and base lifts `I`. -/
def VWin (I : Set G) (i : G) (u : Euclid (Fin r)) (d : G) : Prop :=
  ∃ a : N, ∃ j ∈ I, i * d = a.1 * j ∧ 0 < ⟪u, D.v a⟫

lemma vWin_open (I : Set G) (i : G) {S : Set G} (fs : S.Finite) :
    IsOpen {u | Push S (VWin D I i u)} := by
  apply push_open fs
  intro d
  apply isOpen_iff_mem_nhds.mpr
  rintro u ⟨a, j, hj, eq, pos⟩
  have op : IsOpen {v | 0 < ⟪v, D.v a⟫} :=
    isOpen_lt continuous_const (continuous_id.inner continuous_const)
  exact (op.eventually_mem pos).mono fun _ hp => ⟨a, j, hj, eq, hp⟩

/-- Leading-direction data for a compact sector `K ⊆ S^{r-1}`. -/
def VDirections (i : G) (K : Set (Euclid (Fin r))) : Prop :=
  IsCompact K ∧ K ⊆ Metric.sphere (0 : Euclid (Fin r)) 1 ∧
  ∃ U : Set G, (∀ S : Set G, S.Finite → Colourable S U) ∧
    ∀ E : Set G, E.Finite → E ⊆ U →
    ∃ (p : G) (w : Euclid (Fin r)), w ≠ 0 ∧ ∀ h ∈ E, ∀ u ∈ K,
      0 < ⟪u, D.act (i * h) w⟫ ∧ 0 < ⟪u, D.act (i * h * p⁻¹) (-w)⟫

/-- Sector data (either a fixed turn or two separated positive characters). -/
def VSector (i : G) (K : Set (Euclid (Fin r))) : Prop :=
  IsCompact K ∧ K ⊆ Metric.sphere (0 : Euclid (Fin r)) 1 ∧ K.Nonempty ∧
  ∃ U : Set G, 1 ∈ U ∧ (∀ S : Set G, S.Finite → Colourable S U) ∧
  ((∃ (p : G) (w : Euclid (Fin r)), w ≠ 0 ∧ ∀ h ∈ U, ∀ u ∈ K,
      0 < ⟪u, D.act (i * h) w⟫ ∧ 0 < ⟪u, D.act (i * h * p⁻¹) (-w)⟫) ∨
   (∃ (x y : ℝ) (t p : G) (a b c : Euclid (Fin r)), 0 < y ∧ y < x ∧
    ∀ h ∈ U, ∀ u ∈ K, 0 < ⟪u, D.act (i * h) a⟫ ∧
      ∀ n : ℕ, let R := D.act (i * h * (t ^ n * p)⁻¹)
               x ^ n * ⟪u, R a⟫ = ⟪u, D.act (i * h) c⟫ ∧
               y ^ n * ⟪u, R b⟫ = ⟪u, D.act (i * h) a⟫))

lemma vSector_directions {i : G} {K : Set (Euclid (Fin r))} (d : VSector D i K) :
    VDirections D i K := by
  obtain ⟨ck, sk, nk, U, one, col, choice⟩ := d
  refine ⟨ck, sk, U, col, fun E fe sub => ?_⟩
  rcases choice with ⟨p, w, nw, pair⟩ | ⟨x, y, t, p, a, b, c, py, gt, scaled⟩
  · exact ⟨p, w, nw, fun h hh => pair h (sub hh)⟩
  let R := fun h => D.act (i * h)
  have good (z : Euclid (Fin r)) : ∀ᶠ n : ℕ in atTop, ∀ h ∈ insert 1 E, ∀ u ∈ K,
      0 < ⟪u, R h a⟫ - (y / x) ^ n * ⟪u, R h z⟫ := by
    apply (fe.insert 1).eventually_all.mpr
    intro h hh
    have hu := (Set.insert_subset one sub) hh
    exact small_error py gt ck sk nk _ _ fun u um => (scaled h hu u um).1
  obtain ⟨n, gb, gc⟩ := ((good b).and (good c)).exists
  let w := a - (y / x) ^ n • b
  have gain (h : G) (hh : h ∈ insert 1 E) (u : Euclid (Fin r)) (hu : u ∈ K) :
      0 < ⟪u, R h w⟫ := by
    unfold w; rw [map_sub, map_smul, inner_sub_right, real_inner_smul_right]
    exact gb h hh u hu
  refine ⟨t ^ (2 * n) * p, w, ?_, fun h hh u hu => ⟨gain _ (Set.mem_insert_of_mem _ hh) _ hu, ?_⟩⟩
  · obtain ⟨u, hu⟩ := nk
    intro eq; have pos := gain 1 (Set.mem_insert _ _) _ hu; simp [eq] at pos
  · obtain ⟨ha, hb⟩ := (scaled h (sub hh) u hu).2 (2 * n)
    unfold w
    rw [map_neg, map_sub, map_smul, inner_neg_right, inner_sub_right, real_inner_smul_right]
    exact separate py gt n ha hb (gc h (Set.mem_insert_of_mem _ hh) u hu)

lemma vDirections_install {I : Set G} {back : G → (G ⧸ N) → Prop}
    (repr : ∀ i ∈ I, ∀ g, back i (QuotientGroup.mk' N g) → ∃ a : N, ∃ j ∈ I, i * g = a.1 * j)
    {i : G} (hi : i ∈ I) {K : Set (Euclid (Fin r))} (data : VDirections D i K)
    {S : Set G} (am : Retreat.Fol G) (up : UniqueProds G) (fs : S.Finite) (os : 1 ∈ S)
    (ret : Returned (QuotientGroup.mk' N) back i S) :
    ∃ T, Extends S T ∧ ∀ u ∈ K, Push T (VWin D I i u) := by
  classical
  let β := QuotientGroup.mk' N
  obtain ⟨ck, sk, U, col, pick⟩ := data
  obtain ⟨E, J, fe, eu, fj, add⟩ := prepare am up fs os (col S fs)
  obtain ⟨p, w, nw, gain⟩ := pick E fe eu
  obtain ⟨a, C, ap, avoid⟩ := D.approx w nw
  let k : ℕ → G := fun n => (a n).1 * p
  have k_avoid : ∀ J' : Set G, J'.Finite → ∀ᶠ n in atTop, k n ∉ J' := fun J' fj' => by
    filter_upwards [avoid _ (fj'.image (· * p⁻¹))] with n outside
    exact fun ht => outside ⟨(a n).1 * p, ht, mul_inv_cancel_right _ _⟩
  have ray_ev : ∀ (x g : G) (d : ℕ → G) (a' : ℕ → N) (w' : Euclid (Fin r)),
      (∀ n, ‖D.v (a' n) - (n : ℝ) • w'‖ ≤ C) →
      (∀ n, i * d n = x * (a' n).1 * x⁻¹ * (i * g)) →
      (∀ u ∈ K, 0 < ⟪u, D.act x w'⟫) →
      back i (β g) →
      ∀ᶠ n in atTop, ∀ u ∈ K, VWin D I i u (d n) := by
    intro x g d a' w' close step pos done
    obtain ⟨a₀, j, hj, eq⟩ := repr i hi g done
    rcases K.eq_empty_or_nonempty with rfl | ne
    · simp
    let B : ℝ := ‖D.act x‖ * C + ‖D.v a₀‖
    have co : Continuous (fun u : Euclid (Fin r) => ⟪u, D.act x w'⟫) :=
      continuous_id.inner continuous_const
    obtain ⟨u₀, hu₀, lo⟩ := ck.exists_isMinOn ne co.continuousOn
    obtain ⟨M, hM⟩ := exists_nat_gt (B / ⟪u₀, D.act x w'⟫)
    filter_upwards [eventually_ge_atTop M] with n nbig
    intro u hu
    let b := rotate N x (a' n)
    refine ⟨b * a₀, j, hj, ?_, ?_⟩
    · rw [step, eq]; simp [b, rotate, mul_assoc]
    · have bd : ‖D.v (b * a₀) - (n : ℝ) • D.act x w'‖ ≤ B := by
        rw [D.plus, show D.v b = D.act x (D.v (a' n)) from (D.act_v x (a' n)).symm,
          add_sub_right_comm, ← map_smul, ← map_sub]
        exact (norm_add_le _ _).trans (add_le_add
          (((D.act x).le_opNorm _).trans (mul_le_mul_of_nonneg_left (close n) (norm_nonneg _)))
          le_rfl)
      have unit : ‖u‖ = 1 := by simpa using sk hu
      have small := (neg_le_abs _).trans
        (abs_real_inner_le_norm u (D.v (b * a₀) - (n : ℝ) • D.act x w'))
      rw [unit, one_mul, inner_sub_right, real_inner_smul_right] at small
      have big : B < (n : ℝ) * ⟪u, D.act x w'⟫ :=
        ((div_lt_iff₀ (pos u₀ hu₀)).mp hM).trans_le
          (mul_le_mul (by exact_mod_cast nbig) (lo hu) (pos u₀ hu₀).le (by positivity))
      linarith
  choose Z fz rest using fun q => (ret q).bound fs
  have plus : ∀ᶠ n in atTop, ∀ h ∈ E, ∀ z ∈ Z (β h * β p), back i (β h * β p * β z) →
      ∀ u ∈ K, VWin D I i u (h * k n * z) := by
    apply fe.eventually_all.mpr; intro h hh
    apply (fz _).eventually_all.mpr; intro z _
    by_cases b : back i (β h * β p * β z)
    · refine (ray_ev (i * h) (h * p * z) (fun n => h * k n * z) a w ap ?_
        (fun u hu => (gain h hh u hu).1) (by simpa only [map_mul] using b)).mono fun _ good _ => good
      intro n; simp only [k]; group
    · exact Eventually.of_forall fun _ bad => (b bad).elim
  have minus : ∀ᶠ n in atTop, ∀ h ∈ E, ∀ z ∈ Z (β h * (β p)⁻¹), back i (β h * (β p)⁻¹ * β z) →
      ∀ u ∈ K, VWin D I i u (h * (k n)⁻¹ * z) := by
    apply fe.eventually_all.mpr; intro h hh
    apply (fz _).eventually_all.mpr; intro z _
    by_cases b : back i (β h * (β p)⁻¹ * β z)
    · refine (ray_ev (i * h * p⁻¹) (h * p⁻¹ * z) (fun n => h * (k n)⁻¹ * z)
        (fun n => (a n)⁻¹) (-w) ?_ ?_ (fun u hu => (gain h hh u hu).2)
        (by simpa only [map_mul, map_inv] using b)).mono fun _ good _ => good
      · intro n; rw [D.neg, smul_neg, neg_sub_neg, norm_sub_rev]; exact ap n
      · intro n; simp only [k, mul_inv_rev, Subgroup.coe_inv]; group
    · exact Eventually.of_forall fun _ bad => (b bad).elim
  obtain ⟨n, free, pEv, mEv⟩ := ((k_avoid J fj).and (plus.and minus)).exists
  obtain ⟨T, e, choice⟩ := add (k n) free
  refine ⟨T, e, fun u hu => choice.bind (e.finite fs) ?_⟩
  rintro _ ⟨h, hh, rfl | rfl⟩
  · exact ((rest (β h * β p)).keep e).mono fun z hz => pEv h hh z hz.1 hz.2 u hu
  · exact ((rest (β h * (β p)⁻¹)).keep e).mono fun z hz => mEv h hh z hz.1 hz.2 u hu

lemma install_vLayers {I : Set G} {back : G → (G ⧸ N) → Prop}
    (repr : ∀ i ∈ I, ∀ g, back i (QuotientGroup.mk' N g) → ∃ a : N, ∃ j ∈ I, i * g = a.1 * j)
    {i : G} (hi : i ∈ I) {A : Set (Euclid (Fin r))}
    (data : Layers (VSector D i) A)
    {S : Set G} (am : Retreat.Fol G) (up : UniqueProds G) (fs : S.Finite) (os : 1 ∈ S)
    (ret : Returned (QuotientGroup.mk' N) back i S) :
    ∃ T, Extends S T ∧ ∀ u ∈ A, Push T (VWin D I i u) := by
  induction data with
  | empty => exact ⟨S, .refl _, by simp⟩
  | @next B C _ cc cover ih =>
    obtain ⟨T, eT, earlier⟩ := ih
    let O := {u | Push T (VWin D I i u)}
    have op : IsOpen O := vWin_open D I i (eT.finite fs)
    have sub : C \ O ⊆ C \ B := fun u hu => ⟨hu.1, fun hb => hu.2 (earlier u hb)⟩
    obtain ⟨F, ff, covered, pieces⟩ := cover _ (cc.diff op) sub
    let R (K : Set (Euclid (Fin r))) (U : Set G) := ∀ u ∈ K, Push U (VWin D I i u)
    have keep : ∀ k, ∀ {U W}, Extends U W → R k U → R k W :=
      fun _ _ _ e p u hu => (p u hu).keep e
    obtain ⟨U, eU, done⟩ := extend_all (S := T) R ff keep fun K hk W ext =>
      vDirections_install D repr hi (vSector_directions D (pieces K hk)) am up
        ((eT.trans ext).finite fs) ((eT.trans ext).one os) (ret.keep (eT.trans ext))
    refine ⟨U, eT.trans eU, fun u hu => ?_⟩
    by_cases old : u ∈ O
    · exact Push.keep old eU
    obtain ⟨K, hk, h⟩ := Set.mem_sUnion.mp (covered ⟨hu, old⟩)
    exact done K hk u h

lemma from_vBlocks [Finite (Abelianization G)] (blocks : HasVBlocks D) (i : G) :
    Layers (VSector D i) (Metric.sphere (0 : Euclid (Fin r)) 1) := by
  have local_sector : ∀ {H : Subgroup G} [H.Normal] [H.FiniteIndex]
      {B : Submodule ℝ (Euclid (Fin r))} {J : Type} [Fintype J]
      (b : VBlock D H B J) (stable : D.Stable B) {u : Euclid (Fin r)} {w : Euclid J},
      ⟪u, D.act i (b.j w)⟫ ≠ 0 →
      ∃ O ∈ 𝓝 u, ∀ K : Set (Euclid (Fin r)), IsCompact K → K.Nonempty → K ⊆ Ann B →
        K ⊆ O → VSector D i K := by
    intro H _ _ B J _ b stable u w hit
    let f := (innerSL ℝ u).comp ((D.act i).comp b.j)
    let z := (InnerProductSpace.toDual ℝ (Euclid J)).symm f
    have val (v : Euclid J) : ⟪z, v⟫ = ⟪u, D.act i (b.j v)⟫ :=
      InnerProductSpace.toDual_symm_apply
    have nz : z ≠ 0 := by intro e; rw [← val, e, inner_zero_left] at hit; exact hit rfl
    by_cases fix : ∀ h, b.ρ h z = z
    · -- Scaling sector
      have pos : 0 < ⟪u, D.act i (b.j z)⟫ := by
        rw [← val, real_inner_self_eq_norm_sq]
        exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr nz)
      obtain ⟨t, p, gt⟩ := split_character b.χ b.pos (b.free z nz fix)
      let s := rotate H p⁻¹ t
      let φ := QuotientGroup.mk' H
      have op : IsOpen {v | 0 < ⟪v, D.act i (b.j z)⟫} :=
        isOpen_lt continuous_const (continuous_id.inner continuous_const)
      refine ⟨_, op.mem_nhds pos, fun K ck nk sk ok =>
        ⟨ck, fun _ h => (sk h).1, nk, {h | φ h = 1}, map_one φ, fun S _ => colour_kernel φ S,
          .inr ⟨b.χ t, b.χ s, t, p, b.j z, D.act p (b.j z), D.act p⁻¹ (b.j z), b.pos _, gt, ?_⟩⟩⟩
      intro h hh v hv
      have mem : h ∈ H := (QuotientGroup.eq_one_iff h).mp hh
      constructor
      · rw [show h = (⟨h, mem⟩ : H).val from rfl, b.test stable (sk hv), fix]
        exact mul_pos (b.pos _) (ok hv)
      intro n
      have e : s.val ^ n = p⁻¹ * t.val ^ n * p := by
        change (p⁻¹ * t.val * (p⁻¹)⁻¹) ^ n = _; rw [conj_pow, inv_inv]
      constructor
      · rw [b.scale stable z fix t _ n (sk hv), ← D.act_mul]
        congr 2; simp only [mul_inv_rev]; group
      · rw [← D.act_mul, b.scale stable z fix s _ n (sk hv), e]
        congr 2; simp only [mul_inv_rev]; group
    · -- Turning sector
      push_neg at fix
      obtain ⟨p, hp⟩ := fix
      obtain ⟨hplus, hminus⟩ := turn_positive b.ρ p z hp
      have plus : 0 < ⟪u, D.act i (b.j (z - b.ρ p z))⟫ := by rwa [← val]
      have minus : 0 < ⟪u, D.act i (b.j (b.ρ p⁻¹ (-(z - b.ρ p z))))⟫ := by rwa [← val]
      obtain ⟨O, ho, W, hw, gain⟩ := b.rectangle i plus
      obtain ⟨O', ho', W', hw', gain'⟩ := b.rectangle i minus
      obtain ⟨one, col⟩ := colour_turns b.ρ _ _ hw hw'
      refine ⟨_, inter_mem ho ho', fun K ck nk sk ok =>
        ⟨ck, fun _ h => (sk h).1, nk, _, one, col, .inl ⟨p, b.j (z - b.ρ p z), ?_, ?_⟩⟩⟩
      · intro e; simp [e] at plus
      rintro _ ⟨h, rfl, hx, hy⟩ v hv
      obtain ⟨vo, vo'⟩ := ok hv
      change 0 < ⟪v, D.act (i * h.val) (b.j (z - b.ρ p z))⟫ ∧
        0 < ⟪v, D.act (i * h.val * p.val⁻¹) (-(b.j (z - b.ρ p z)))⟫
      rw [b.test stable (sk hv), ← map_neg, ← Subgroup.coe_inv, b.test stable (sk hv),
        b.test stable (sk hv)]
      exact ⟨mul_pos (b.pos _) (gain _ vo _ hx),
        mul_pos (b.pos _) (mul_pos (b.pos _) (gain' _ vo' _ hy))⟩
  have aux (B : Submodule ℝ (Euclid (Fin r))) (stable : D.Stable B) :
      Layers (VSector D i) (Ann B) := by
    induction B using (IsNoetherian.wf (inferInstance : IsNoetherian ℝ (Euclid (Fin r)))).induction with
    | ind B ih =>
      by_cases top : B = ⊤
      · have empty : Ann B = ∅ := by
          apply eq_empty_of_forall_notMem
          intro u hu
          have val := hu.2 u (by simp [top])
          have unit : ‖u‖ = 1 := by simpa using hu.1
          simp [unit] at val
        rw [empty]; exact .empty
      obtain ⟨H, nh, fh, J, fj, b, v, out⟩ := blocks B stable top
      obtain ⟨C, gt, st, detect⟩ := b.more stable v out
      refine .next (ih C gt st) (ann_compact B) ?_
      intro K ck sk
      apply compact_pieces ck
      intro u hu
      obtain ⟨a, z, hit⟩ := detect u (sk hu) i
      obtain ⟨O, ho, test⟩ := local_sector a stable hit
      exact ⟨O, ho, fun W cw nw sw => test W cw nw (fun _ h => (sk (sw h)).1)⟩
  have bot : Ann (⊥ : Submodule ℝ (Euclid (Fin r))) = Metric.sphere (0 : Euclid (Fin r)) 1 := by
    ext; simp [Ann]
  rw [← bot]
  exact aux ⊥ (by intro g v hv; simp at hv; simp [hv])

end VMenu

/-! ### Part 4: Delayed finitely generated subgroup closure and main obstruction -/

/-- Rational-to-real linear isomorphism induced by a `ℚ`-linear bijection between `RatGrid` and
a `Poly.Grid` on `N₀ ≤ N`. -/
lemma delayed_closure_iso {G : Type} [Group G] {N : Subgroup G} [N.Normal] {r : ℕ}
    (D : RatGrid N r) (N₀ : Subgroup N)
    (hbij : Function.Bijective (abelianizationRatMap N₀.subtype))
    {P₀ : Type} [Fintype P₀] (D₀ : Grid N₀ P₀) :
    ∃ (E_inv : Euclid (Fin r) →L[ℝ] Euclid P₀) (E : Euclid P₀ →L[ℝ] Euclid (Fin r)),
      E.comp E_inv = ContinuousLinearMap.id ℝ _ ∧
      E_inv.comp E = ContinuousLinearMap.id ℝ _ ∧
      ∀ a : N₀, E_inv (D.v a.1) = D₀.v a := by
  classical
  let VQ₀ := ℚ ⊗[ℤ] Additive (Abelianization N₀)
  let VQ := ℚ ⊗[ℤ] Additive (Abelianization N)
  -- `D₀.z : N₀ → P₀ → ℤ` induces a `ℚ`-linear isomorphism `q₀ : VQ₀ →ₗ[ℚ] (P₀ → ℚ)`
  let zAb : Abelianization N₀ →* Multiplicative (P₀ → ℤ) :=
    Abelianization.lift (MonoidHom.mk' (fun a => Multiplicative.ofAdd (D₀.z a))
      (fun a b => congrArg Multiplicative.ofAdd (D₀.add a b)))
  let zAdd : Additive (Abelianization N₀) →+ (P₀ → ℚ) :=
    AddMonoidHom.mk' (fun x i => (Multiplicative.toAdd (zAb (Additive.toMul x)) i : ℚ))
      (fun x y => by
        ext i
        change (Multiplicative.toAdd (zAb (Additive.toMul (x + y))) i : ℚ) =
          (Multiplicative.toAdd (zAb (Additive.toMul x)) i : ℚ) +
          (Multiplicative.toAdd (zAb (Additive.toMul y)) i : ℚ)
        rw [toMul_add, map_mul, toAdd_mul, Pi.add_apply, Int.cast_add])
  let q₀ : VQ₀ →ₗ[ℚ] (P₀ → ℚ) :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun c => c • zAdd.toIntLinearMap
        map_add' := fun c₁ c₂ => by ext x i; simp [add_smul]
        map_smul' := fun s c => by ext x i; simp [mul_smul] }
  have hq₀_pure (a : N₀) : q₀ ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of a)) =
      fun i => (D₀.z a i : ℚ) := by
    ext i
    change ((1 : ℚ) • zAdd (Additive.ofMul (Abelianization.of a))) i = (D₀.z a i : ℚ)
    simp [zAdd, zAb]
  have hq₀_surj : Function.Surjective q₀ := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    have hspan : Submodule.span ℚ (Set.range (Pi.basisFun ℚ P₀)) = ⊤ :=
      (Pi.basisFun ℚ P₀).span_eq
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨a, ha⟩ := D₀.onto (Pi.single (M := fun _ => ℤ) i 1)
    refine ⟨(1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of a), ?_⟩
    rw [hq₀_pure]
    ext j; by_cases h : j = i <;> simp [ha, h]
  have hq₀_inj : Function.Injective q₀ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨d, m, hd, rfl⟩ := rat_tensor_exists_pure x
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (Additive.toMul m)
    have hm : m = Additive.ofMul (Abelianization.of a) :=
      Additive.toMul.injective (show Additive.toMul m = Abelianization.of a from ha.symm)
    rw [hm] at hx ⊢
    have hd' : (1 : ℚ) / (d : ℚ) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hd.ne')
    have h1 : ((1 : ℚ) / (d : ℚ)) • (fun i => (D₀.z a i : ℚ)) = 0 := by
      have hsm : ((1 : ℚ) / (d : ℚ)) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of a) =
          ((1 : ℚ) / (d : ℚ)) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of a)) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hsm, map_smul, hq₀_pure] at hx
      exact hx
    have hz : D₀.z a = 0 := by
      ext i
      have hi : (D₀.z a i : ℚ) = 0 := (mul_eq_zero.mp (congrFun h1 i)).resolve_left hd'
      exact Int.cast_eq_zero.mp hi
    obtain ⟨k, hk, hka⟩ := D₀.ker a hz
    have hnsmul : k • Additive.ofMul (Abelianization.of a) = 0 := by
      change Additive.ofMul (Abelianization.of a ^ k) = 0
      have h1 : Abelianization.of (a ^ k) = 1 := by
        rw [← MonoidHom.mem_ker, Abelianization.ker_of]; exact hka
      rw [← map_pow, h1]; rfl
    exact tmul_eq_zero_of_pos_nsmul_eq_zero _ (Nat.pos_of_ne_zero hk) hnsmul
  let eRat : (Fin r → ℚ) ≃ₗ[ℚ] (P₀ → ℚ) :=
    D.b.equivFun.symm.trans
      ((LinearEquiv.ofBijective _ hbij).symm.trans
        (LinearEquiv.ofBijective q₀ ⟨hq₀_inj, hq₀_surj⟩))
  have heRat_apply (a : N₀) : eRat (D.q a.1) = fun i => (D₀.z a i : ℚ) := by
    change q₀ ((LinearEquiv.ofBijective _ hbij).symm
      (D.b.equivFun.symm (D.b.repr ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of a.1))))) = _
    have h1 : D.b.equivFun.symm (D.b.repr ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of a.1))) =
        (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of a.1) := by
      change D.b.equivFun.symm (D.b.equivFun _) = _; exact D.b.equivFun.symm_apply_apply _
    rw [h1]
    have h2 : (LinearEquiv.ofBijective _ hbij).symm
        ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of a.1)) =
        (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of a) := by
      apply (LinearEquiv.ofBijective _ hbij).injective
      rw [LinearEquiv.apply_symm_apply]
      change (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul
        (Abelianization.map N₀.subtype (Abelianization.of a)) = _
      rw [Abelianization.map_of]; rfl
    rw [h2, hq₀_pure]
  let M : Matrix P₀ (Fin r) ℚ :=
    LinearMap.toMatrix (Pi.basisFun ℚ (Fin r)) (Pi.basisFun ℚ P₀) eRat.toLinearMap
  let Minv : Matrix (Fin r) P₀ ℚ :=
    LinearMap.toMatrix (Pi.basisFun ℚ P₀) (Pi.basisFun ℚ (Fin r)) eRat.symm.toLinearMap
  have hM_mul : M * Minv = 1 := by
    rw [← LinearMap.toMatrix_comp (Pi.basisFun ℚ P₀) (Pi.basisFun ℚ (Fin r)) (Pi.basisFun ℚ P₀)]
    have hcomp : eRat.toLinearMap.comp eRat.symm.toLinearMap = LinearMap.id := by ext x; simp
    rw [hcomp, LinearMap.toMatrix_id]
  have hMinv_mul : Minv * M = 1 := by
    rw [← LinearMap.toMatrix_comp (Pi.basisFun ℚ (Fin r)) (Pi.basisFun ℚ P₀) (Pi.basisFun ℚ (Fin r))]
    have hcomp : eRat.symm.toLinearMap.comp eRat.toLinearMap = LinearMap.id := by ext x; simp
    rw [hcomp, LinearMap.toMatrix_id]
  let MR : Matrix P₀ (Fin r) ℝ := M.map (Rat.castHom ℝ)
  let MinvR : Matrix (Fin r) P₀ ℝ := Minv.map (Rat.castHom ℝ)
  have hMR_mul : MR * MinvR = 1 := by
    rw [← Matrix.map_mul, hM_mul, Matrix.map_one (Rat.castHom ℝ) (map_zero _) (map_one _)]
  have hMinvR_mul : MinvR * MR = 1 := by
    rw [← Matrix.map_mul, hMinv_mul, Matrix.map_one (Rat.castHom ℝ) (map_zero _) (map_one _)]
  let E_inv : Euclid (Fin r) →L[ℝ] Euclid P₀ :=
    ((WithLp.linearEquiv 2 ℝ (P₀ → ℝ)).symm.toLinearMap.comp
      ((Matrix.toLin' MR).comp
        (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).toLinearMap)).toContinuousLinearMap
  let E : Euclid P₀ →L[ℝ] Euclid (Fin r) :=
    ((WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm.toLinearMap.comp
      ((Matrix.toLin' MinvR).comp
        (WithLp.linearEquiv 2 ℝ (P₀ → ℝ)).toLinearMap)).toContinuousLinearMap
  refine ⟨E_inv, E, ?_, ?_, ?_⟩
  · ext w i
    simp [E, E_inv, ← Matrix.toLin'_mul, hMinvR_mul]
  · ext w i
    simp [E, E_inv, ← Matrix.toLin'_mul, hMR_mul]
  · intro a; ext i
    have hvec : M.mulVec (D.q a.1) = eRat (D.q a.1) := by
      have h1 := LinearMap.toMatrix_mulVec_repr (Pi.basisFun ℚ (Fin r)) (Pi.basisFun ℚ P₀)
        eRat.toLinearMap (D.q a.1)
      have hr1 : ⇑((Pi.basisFun ℚ (Fin r)).repr (D.q a.1)) = D.q a.1 :=
        funext fun k => Pi.basisFun_repr _ _ _ _
      have hr2 : ⇑((Pi.basisFun ℚ P₀).repr (eRat.toLinearMap (D.q a.1))) = eRat (D.q a.1) :=
        funext fun k => Pi.basisFun_repr _ _ _ _
      rw [hr1, hr2] at h1
      exact h1
    have hi : (M.mulVec (D.q a.1)) i = (D₀.z a i : ℚ) := by
      rw [hvec, heRat_apply]
    change ∑ j : Fin r, (M i j : ℝ) * (D.q a.1 j : ℝ) = (D₀.z a i : ℝ)
    simp_rw [← Rat.cast_mul, ← Rat.cast_sum]
    have hhi : (∑ j : Fin r, M i j * D.q a.1 j) = (D₀.z a i : ℚ) := hi
    rw [hhi]; simp

/-- **Abstract finite-rank nilpotent-by-nilpotent obstruction.** -/
theorem not_uniqueProds_of_nilpotent_by_nilpotent
    {G : Type} [Group G] [Group.FG G] [IsMulTorsionFree G] [Nontrivial G]
    [Finite (Abelianization G)]
    (H N : Subgroup G) [H.Normal] [H.FiniteIndex] [N.Normal]
    (hNH : N ≤ H)
    [Group.IsNilpotent N]
    [Group.IsNilpotent (H ⧸ N.subgroupOf H)]
    (hr : HasFiniteTorsionFreeRank (Abelianization N))
    (hnoinv : ∀ (J : Subgroup G) [J.Normal] [J.FiniteIndex], J ≤ H →
      ∀ f : N →* Multiplicative ℝ,
        (∀ (j : J) (n : N),
          f ⟨j.1 * n.1 * j.1⁻¹, Subgroup.Normal.conj_mem inferInstance n.1 n.2 j.1⟩ = f n) →
        f = 1) :
    ¬ UniqueProds G := by
  classical
  haveI : Group.FG H := Subgroup.fg_of_index_ne_zero H
  haveI : Infinite G := tf_infinite G
  haveI : Infinite H := cover_infinite H
  -- `H` is solvable (nilpotent-by-nilpotent)
  haveI : Group.IsSolvable H := by
    let NH : Subgroup H := N.subgroupOf H
    haveI : NH.Normal := Subgroup.Normal.comap inferInstance _
    haveI : Group.IsSolvable NH := by
      let e : NH ≃* N :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun y => ⟨⟨y.1, hNH y.2⟩, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
      haveI : Group.IsSolvable N := inferInstance
      exact Group.isSolvable_of_ker_le_range (⊥ : Subgroup NH).subtype e.toMonoidHom
        (fun x hx => by
          rw [MonoidHom.mem_ker] at hx
          simp [e.injective (hx.trans (map_one e).symm)])
    exact Group.isSolvable_of_ker_le_range NH.subtype (QuotientGroup.mk' NH) (by simp)
  -- Case 1: `N` is trivial, so `H` is FG nilpotent and Stage 1 alone finishes.
  rcases subsingleton_or_nontrivial N with hsub | hntN
  · have hNbot : N = ⊥ := (Subgroup.eq_bot_iff_forall N).mpr fun a ha =>
      congrArg Subtype.val (Subsingleton.elim (⟨a, ha⟩ : N) 1)
    haveI : Group.IsNilpotent H := by
      have hker : N.subgroupOf H = ⊥ := by
        apply bot_unique; intro x hx; rw [Subgroup.mem_bot]; apply Subtype.ext
        have : x.1 ∈ N := hx; rwa [hNbot, Subgroup.mem_bot] at this
      let e : H ≃* (H ⧸ N.subgroupOf H) :=
        (QuotientGroup.quotientBot.symm).trans (QuotientGroup.quotientMulEquivOfEq hker.symm)
      exact Group.nilpotent_of_mulEquiv e.symm
    exact (tracked_model H (nil_tracking H)).fails
  -- Case 2: `N` is nontrivial.
  intro up
  have am : Retreat.Fol G := (solvable_cover H).fol
  -- Stage 1: build `Base (QuotientGroup.mk' N)` and extract quotient returns `S, D_base, I`.
  have hBase : Base (QuotientGroup.mk' N) := by
    let π := QuotientGroup.mk' N
    have onto := QuotientGroup.mk'_surjective N
    rcases finite_or_infinite (G ⧸ N) with small | big
    · exact .inl small
    let L := H.map π
    haveI : L.Normal := Normal.map inferInstance π onto
    haveI : L.FiniteIndex := FiniteIndex.map_of_surjective H onto
    haveI : Group.FG L := by
      unfold L
      rw [← H.range_subtype, π.map_range]
      exact Group.fg_of_surjective (f := (π.comp H.subtype).rangeRestrict)
        (π.comp H.subtype).rangeRestrict_surjective
    haveI : Finite (Abelianization (G ⧸ N)) := finite_ab_image π onto
    haveI : Infinite L := cover_infinite L
    haveI : Group.IsNilpotent L := by
      let φ : H →* L := (π.comp H.subtype).codRestrict L (fun x => ⟨x.1, x.2, rfl⟩)
      have hφ_surj : Function.Surjective φ := by
        rintro ⟨_, ⟨h, hh, rfl⟩⟩; exact ⟨⟨h, hh⟩, rfl⟩
      have hφ_ker : φ.ker = N.subgroupOf H := by
        ext h
        rw [MonoidHom.mem_ker, Subtype.ext_iff]
        exact QuotientGroup.eq_one_iff h.1
      let e : (H ⧸ N.subgroupOf H) ≃* L :=
        (QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)
      exact Group.nilpotent_of_mulEquiv e
    exact tracked_base L (nil_tracking L) onto
  obtain ⟨S, fs, os, D_base, fDb, nDb, go⟩ := base_returns hBase am up
  obtain ⟨I, fi, ni, repr⟩ := lifts N D_base fDb nDb
  let back : G → (G ⧸ N) → Prop := fun i q => QuotientGroup.mk' N i * q ∈ D_base
  have ret (i : G) : Returned (QuotientGroup.mk' N) back i S :=
    fun q => (go (QuotientGroup.mk' N i * q)).mono fun d hd => by simpa only [mul_assoc] using hd
  -- Stage 2: build `RatGrid N r` and install the full winning menu on `I × S^{r-1}`.
  haveI : IsMulTorsionFree N :=
    ⟨fun {n} hn {a b} hab hpow =>
      Subtype.ext (IsMulTorsionFree.eq_of_pow_eq_pow_of_commute hn (hab.map N.subtype)
        (by simpa using congrArg Subtype.val hpow))⟩
  obtain ⟨r, hr_pos, ⟨D⟩⟩ := ratGrid_exists N hr
  haveI : Nonempty (Fin r) := ⟨⟨0, hr_pos⟩⟩
  have blocks : HasVBlocks D := D.hasVBlocks hnoinv
  let Rmenu (i : G) (U : Set G) :=
    ∀ u ∈ Metric.sphere (0 : Euclid (Fin r)) 1, Push U (VWin D I i u)
  have keepMenu : ∀ i, ∀ {U W}, Extends U W → Rmenu i U → Rmenu i W :=
    fun _ _ _ e p u hu => (p u hu).keep e
  obtain ⟨T, eST, hmenu⟩ := extend_all (S := S) Rmenu fi keepMenu fun i hi W ext =>
    install_vLayers D repr hi (from_vBlocks D blocks i) am up
      (ext.finite fs) (ext.one os) ((ret i).keep ext)
  have fT : T.Finite := eST.finite fs
  have oT : 1 ∈ T := eST.one os
  -- Stage 3: Delayed finitely generated subgroup closure!
  -- Extract a single finite subset `A_fin : Finset N` of all increments needed on `I × S^{r-1}`.
  have hlocal : ∀ i ∈ I, ∀ u ∈ Metric.sphere (0 : Euclid (Fin r)) 1,
      ∃ A : Finset N, ∃ O : Set (Euclid (Fin r)), IsOpen O ∧ u ∈ O ∧
        ∀ w ∈ O, Push T (fun d => ∃ a ∈ A, ∃ j ∈ I, i * d = a.1 * j ∧ 0 < ⟪w, D.v a⟫) := by
    intro i hi u hu
    obtain ⟨B_d, fBd, pBd⟩ := (hmenu i hi u hu).bound fT
    let goodD := {d ∈ B_d | VWin D I i u d}
    have fgD : goodD.Finite := fBd.subset fun _ h => h.1
    choose a_of j_of hj_of heq_of hpos_of using fun d : goodD => d.2.2
    let A : Finset N := fgD.toFinset.attach.image fun d => a_of ⟨d.1, fgD.mem_toFinset.mp d.2⟩
    let O : Set (Euclid (Fin r)) :=
      {w | Push T (fun d => ∃ a ∈ A, ∃ j ∈ I, i * d = a.1 * j ∧ 0 < ⟪w, D.v a⟫)}
    have hOopen : IsOpen O := by
      apply push_open fT
      intro d
      apply isOpen_iff_mem_nhds.mpr
      rintro w ⟨a, ha, j, hj, eq, pos⟩
      have op : IsOpen {z | 0 < ⟪z, D.v a⟫} :=
        isOpen_lt continuous_const (continuous_id.inner continuous_const)
      exact (op.eventually_mem pos).mono fun _ hp => ⟨a, ha, j, hj, eq, hp⟩
    refine ⟨A, O, hOopen, ?_, fun w hw => hw⟩
    show Push T (fun d => ∃ a ∈ A, ∃ j ∈ I, i * d = a.1 * j ∧ 0 < ⟪u, D.v a⟫)
    refine pBd.mono fun d hd => ?_
    have hdg : d ∈ goodD := hd
    let d' : goodD := ⟨d, hdg⟩
    refine ⟨a_of d', ?_, j_of d', hj_of d', heq_of d', hpos_of d'⟩
    exact Finset.mem_image.mpr ⟨⟨d, fgD.mem_toFinset.mpr hdg⟩, Finset.mem_attach _ _, rfl⟩
  have hfinite_i : ∀ i : I, ∃ A : Finset N,
      ∀ u ∈ Metric.sphere (0 : Euclid (Fin r)) 1,
        Push T (fun d => ∃ a ∈ A, ∃ j ∈ I, i.1 * d = a.1 * j ∧ 0 < ⟪u, D.v a⟫) := by
    intro i
    choose A_u O_u hO_open hO_mem hO_win using fun u : Metric.sphere (0 : Euclid (Fin r)) 1 =>
      hlocal i.1 i.2 u.1 u.2
    have hcov : Metric.sphere (0 : Euclid (Fin r)) 1 ⊆
        ⋃ u : Metric.sphere (0 : Euclid (Fin r)) 1, O_u u :=
      fun u hu => Set.mem_iUnion.mpr ⟨⟨u, hu⟩, hO_mem ⟨u, hu⟩⟩
    obtain ⟨t, ht⟩ := (isCompact_sphere (0 : Euclid (Fin r)) 1).elim_finite_subcover O_u hO_open hcov
    refine ⟨t.biUnion A_u, fun u hu => ?_⟩
    obtain ⟨v, hv, huv⟩ := Set.mem_iUnion₂.mp (ht hu)
    exact (hO_win v u huv).mono fun d ⟨a, ha, j, hj, eq, pos⟩ =>
      ⟨a, Finset.mem_biUnion.mpr ⟨v, hv, ha⟩, j, hj, eq, pos⟩
  choose A_i hA_i using hfinite_i
  let A_fin : Finset N := fi.toFinset.attach.biUnion fun i => A_i ⟨i.1, fi.mem_toFinset.mp i.2⟩
  have hmenu_fin : ∀ i ∈ I, ∀ u ∈ Metric.sphere (0 : Euclid (Fin r)) 1,
      Push T (fun d => ∃ a ∈ A_fin, ∃ j ∈ I, i * d = a.1 * j ∧ 0 < ⟪u, D.v a⟫) := by
    intro i hi u hu
    exact (hA_i ⟨i, hi⟩ u hu).mono fun d ⟨a, ha, j, hj, eq, pos⟩ =>
      ⟨a, Finset.mem_biUnion.mpr ⟨⟨i, fi.mem_toFinset.mpr hi⟩, Finset.mem_attach _ _, ha⟩,
        j, hj, eq, pos⟩
  -- Form `N₀ = Subgroup.closure A_fin ≤ N`: FG, nilpotent, torsion-free.
  let N₀ : Subgroup N := Subgroup.closure (A_fin : Set N)
  haveI : Group.FG N₀ := Fibres.closure_fg A_fin.finite_toSet
  haveI : Group.IsNilpotent N₀ := nil_subgroup (le_top : N₀ ≤ ⊤)
  haveI : IsMulTorsionFree N₀ :=
    ⟨fun {n} hn {a b} hab hpow =>
      Subtype.ext (IsMulTorsionFree.eq_of_pow_eq_pow_of_commute hn (hab.map N₀.subtype)
        (by simpa using congrArg Subtype.val hpow))⟩
  -- Prove `abelianizationRatMap N₀.subtype` is surjective (otherwise a unit covector kills all moves!).
  have hsurj : Function.Surjective (abelianizationRatMap N₀.subtype) := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    let U := LinearMap.range (abelianizationRatMap N₀.subtype)
    haveI : Nontrivial ((ℚ ⊗[ℤ] Additive (Abelianization N)) ⧸ U) := by
      by_contra! ss
      exact hne (Submodule.eq_top_iff'.mpr fun x =>
        (Submodule.Quotient.mk_eq_zero U).mp (Subsingleton.elim _ _))
    haveI : Module.Finite ℚ (ℚ ⊗[ℤ] Additive (Abelianization N)) := hr
    haveI : Module.Finite ℚ ((ℚ ⊗[ℤ] Additive (Abelianization N)) ⧸ U) := inferInstance
    let bQ := Module.finBasis ℚ ((ℚ ⊗[ℤ] Additive (Abelianization N)) ⧸ U)
    have hposQ : 0 < Module.finrank ℚ ((ℚ ⊗[ℤ] Additive (Abelianization N)) ⧸ U) :=
      Module.finrank_pos
    let ℓ : (ℚ ⊗[ℤ] Additive (Abelianization N)) →ₗ[ℚ] ℚ :=
      (bQ.coord ⟨0, hposQ⟩).comp U.mkQ
    have hℓ_ne : ℓ ≠ 0 := by
      intro h0
      obtain ⟨x, hx⟩ := U.mkQ_surjective (bQ ⟨0, hposQ⟩)
      have h1 : ℓ x = 0 := by rw [h0]; rfl
      have h2 : ℓ x = 1 := by simp [ℓ, hx]
      linarith
    let w : Euclid (Fin r) := WithLp.toLp 2 (fun k => (ℓ (D.b k) : ℝ))
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hℓ_ne
      apply D.b.ext; intro k
      have hk : (ℓ (D.b k) : ℝ) = 0 := congrFun (congrArg WithLp.ofLp hw0) k
      exact_mod_cast hk
    let u : Euclid (Fin r) := ‖w‖⁻¹ • w
    have hu_sphere : u ∈ Metric.sphere (0 : Euclid (Fin r)) 1 := by
      simp [u, norm_smul, hw_ne]
    have hkill : ∀ a ∈ A_fin, ⟪u, D.v a⟫ = 0 := by
      intro a ha
      have ha₀ : a ∈ N₀ := Subgroup.subset_closure ha
      have hmemU : ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of a)) ∈ U := by
        refine ⟨(1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of (⟨a, ha₀⟩ : N₀)), ?_⟩
        change (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.map N₀.subtype (Abelianization.of ⟨a, ha₀⟩)) = _
        rw [Abelianization.map_of]; rfl
      have hℓa : ℓ ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of a)) = 0 := by
        simp [ℓ, (Submodule.Quotient.mk_eq_zero U).mpr hmemU]
      have hsum : ∑ k : Fin r, D.q a k * ℓ (D.b k) = 0 := by
        have hdecomp := (D.b.sum_repr ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of a))).symm
        have h1 := congrArg ℓ hdecomp
        rw [hℓa, map_sum] at h1
        simpa [RatGrid.q, smul_eq_mul] using h1.symm
      have hinner : ⟪w, D.v a⟫ = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        simp only [w, RatGrid.v, WithLp.ofLp_toLp, star_trivial, ← Rat.cast_mul, ← Rat.cast_sum]
        rw [hsum, Rat.cast_zero]
      simp [u, real_inner_smul_left, hinner]
    obtain ⟨i₀, hi₀⟩ := ni
    have hfalse : Push T (fun _ => False) :=
      (hmenu_fin i₀ hi₀ u hu_sphere).mono fun d ⟨a, ha, _, _, _, hpos⟩ => by
        rw [hkill a ha] at hpos; linarith
    exact trapped fT oT (finite_singleton 1) (singleton_nonempty 1)
      (fun _ _ => hfalse.mono fun _ h => False.elim h) up
  -- Apply delayed subgroup closure: `abelianizationRatMap N₀.subtype` is BIJECTIVE!
  have hbij : Function.Bijective (abelianizationRatMap N₀.subtype) :=
    AmenUP.DelayedClosure.nilpotent_subgroup_abelianizationRatMap_bijective N₀ hsurj
  -- Therefore `N₀` is nontrivial (hence infinite), so `Poly.nil_tracking N₀` applies!
  haveI : Nontrivial N₀ := by
    by_contra! hss
    haveI : Subsingleton (Abelianization N₀) :=
      ⟨fun x y => by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
        rw [Subsingleton.elim a b]⟩
    haveI : Subsingleton (ℚ ⊗[ℤ] Additive (Abelianization N₀)) :=
      ⟨fun x y => by
        obtain ⟨d₁, m₁, _, rfl⟩ := rat_tensor_exists_pure x
        obtain ⟨d₂, m₂, _, rfl⟩ := rat_tensor_exists_pure y
        rw [Subsingleton.elim m₁ 0, Subsingleton.elim m₂ 0]; simp⟩
    haveI : Subsingleton (ℚ ⊗[ℤ] Additive (Abelianization N)) :=
      hbij.2.subsingleton
    exact (D.b.ne_zero ⟨0, hr_pos⟩) (Subsingleton.elim _ _)
  haveI : Infinite N₀ := tf_infinite N₀
  obtain ⟨P₀, fp₀, np₀, D₀, d₀, sh₀⟩ := nil_tracking N₀
  obtain ⟨E_inv, E, hE_inv, hinv_E, hE_v⟩ := delayed_closure_iso D N₀ hbij D₀
  let H₀ := d₀.geometry D₀.v sh₀
  -- Transfer the finite menu from `D` to `H₀` via `E_inv.adjoint`!
  have hMenu₀ : H₀.Menu (MonoidHom.id G) (N.subtype.comp N₀.subtype) I T := by
    intro i hi u₀ hu₀
    let w : Euclid (Fin r) := E_inv.adjoint u₀
    have hw_ne : w ≠ 0 := by
      intro hw0
      have h1 : (E.adjoint.comp E_inv.adjoint) u₀ = 0 := by
        change E.adjoint w = 0
        rw [hw0, map_zero]
      rw [← ContinuousLinearMap.adjoint_comp, hinv_E, ContinuousLinearMap.adjoint_id] at h1
      have hu₀_ne : u₀ ≠ 0 := by intro h0; simp [h0] at hu₀
      exact hu₀_ne h1
    let u : Euclid (Fin r) := ‖w‖⁻¹ • w
    have hu_sphere : u ∈ Metric.sphere (0 : Euclid (Fin r)) 1 := by
      simp [u, norm_smul, hw_ne]
    exact (hmenu_fin i hi u hu_sphere).mono fun d ⟨a, ha, j, hj, eq, pos⟩ => by
      let a₀ : N₀ := ⟨a, Subgroup.subset_closure ha⟩
      refine ⟨a₀, j, hj, eq, ?_⟩
      have hinner : ⟪u₀, H₀.v a₀⟫ = ‖w‖ * ⟪u, D.v a⟫ := by
        change ⟪u₀, D₀.v a₀⟫ = _
        rw [← hE_v a₀, ← ContinuousLinearMap.adjoint_inner_left]
        change ⟪w, D.v a⟫ = _
        rw [show u = ‖w‖⁻¹ • w from rfl, real_inner_smul_left, ← mul_assoc,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw_ne), one_mul]
      rw [hinner]
      exact mul_pos (norm_pos_iff.mpr hw_ne) pos
  -- Run `H₀.returns` and conclude with `Poly.trapped`!
  obtain ⟨D_trap, fDt, nDt, subDt, actDt⟩ := H₀.returns fT fi ni hMenu₀
  exact trapped fT oT fDt nDt (fun q hq => actDt q (subDt hq)) up

end AmenUP.Obstruction
