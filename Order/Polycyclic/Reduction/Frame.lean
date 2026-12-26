module
public import Order.Polycyclic.Reduction.Horizontal

/-! Building the coordinate frame and the sections, independently of the
choice of sectors. All lifts are set-theoretic. -/
@[expose] public section
noncomputable section
namespace Poly
open Set Filter Topology
open scoped Pointwise RealInnerProductSpace

variable {G Q M P : Type} [Group G] [Group Q] [Group M]
variable {T : Subgroup M} [T.Normal]

def rotate (T : Subgroup M) [T.Normal] (x : M) (a : T) : T :=
  ⟨x * a.val * x⁻¹,(inferInstance : T.Normal).conj_mem a a.property x⟩

theorem rotate_mul (x y : M) (a : T) : rotate T (x*y) a = rotate T x (rotate T y a) := by
  apply Subtype.ext
  simp only [rotate]
  group

theorem rotate_one (a : T) : rotate T 1 a = a := by
  apply Subtype.ext
  simp [rotate]

theorem rotate_add (x : M) (a b : T) : rotate T x (a*b) = rotate T x a * rotate T x b := by
  apply Subtype.ext
  simp only [rotate,Subgroup.coe_mul]
  group

variable [Fintype P] (D : Grid T P)

theorem Grid.rotation (x : M) : ∃ A : Euclid P →L[ℝ] Euclid P,
    ∀ a : T, A (D.v a) = D.v (rotate T x a) :=
  D.extend (fun a => D.v (rotate T x a)) fun a b => by rw [rotate_add,D.plus]

def Grid.act (x : M) := (D.rotation x).choose

theorem Grid.act_v (x : M) (a : T) : D.act x (D.v a) = D.v (rotate T x a) :=
  (D.rotation x).choose_spec a

omit [Fintype P] in theorem Grid.inner_trivial (x : M) (hx : x ∈ T) (a : T) :
    D.v (rotate T x a) = D.v a := by
  have e : rotate T x a = (⟨x,hx⟩ : T) * a * (⟨x,hx⟩ : T)⁻¹ := rfl
  rw [e,D.plus,D.plus,D.neg]
  abel

theorem Grid.modulo (x y : M) (hy : y ∈ T) (a : T) :
    D.v (rotate T (x*y) a) = D.v (rotate T x a) := by
  rw [rotate_mul,← D.act_v,D.inner_trivial y hy,D.act_v]

/-- Equal cosets have identical action on integral points. -/
theorem Grid.coset (x y : M) (h : QuotientGroup.mk' T x = QuotientGroup.mk' T y) (a : T) :
    D.v (rotate T x a) = D.v (rotate T y a) := by
  have hy : y⁻¹ * x ∈ T := by
    rw [← QuotientGroup.ker_mk' T, MonoidHom.mem_ker,map_mul,map_inv,h,inv_mul_cancel]
  simpa using D.modulo y (y⁻¹ * x) hy a

omit [T.Normal] in theorem Grid.approx (π : G →* M) (onto : Function.Surjective π)
    (w : Euclid P) (hw : w ≠ 0) :
    ∃ (a : ℕ → T) (t : ℕ → G) (C : ℝ),
      (∀ n : ℕ, π (t n) = T.subtype (a n) ∧ ‖D.v (a n) - (n:ℝ) • w‖ ≤ C) ∧
      ∀ J : Set G, J.Finite → ∀ᶠ n in atTop, t n ∉ J := by
  obtain ⟨a,C,ha⟩ := D.round w
  choose t ht using fun n => onto (T.subtype (a n))
  refine ⟨a,t,C,fun n => ⟨ht n,ha n⟩,fun J fj => ?_⟩
  have fin := (fj.image π).preimage T.subtype_injective.injOn
  obtain ⟨B,hB⟩ := (fin.image fun z => ‖D.v z‖).exists_le
  obtain ⟨k,hk⟩ := exists_nat_gt ((B+C) / ‖w‖)
  filter_upwards [eventually_ge_atTop k] with n hn mem
  have small : ‖D.v (a n)‖ ≤ B := hB _ ⟨a n,⟨t n,mem,ht n⟩,rfl⟩
  have big := (div_lt_iff₀ (norm_pos_iff.mpr hw)).mp (hk.trans_le (by exact_mod_cast hn :
    (k:ℝ) ≤ n))
  have le := norm_sub_le (D.v (a n)) (D.v (a n) - (n:ℝ) • w)
  rw [sub_sub_cancel,norm_smul,Real.norm_of_nonneg (by positivity)] at le
  linarith [ha n]

variable {π : G →* M} {β : G →* Q} {I : Set M} {back : M → Q → Prop}

def Grid.frame (d : WordData T) (sh : Short d D.v) (onto : Function.Surjective π)
    (repr : ∀ i ∈ I, ∀ g, back i (β g) → ∃ a : T, ∃ j ∈ I, i * π g = T.subtype a * j) :
    Frame (d.geometry D.v sh) π T.subtype I β back where
  A := D.act
  add := D.plus
  neg := D.neg
  turn x a := ⟨rotate T x a, by simp [rotate,mul_assoc], (D.act_v x a).symm⟩
  repr := repr
  approx := D.approx π onto

theorem reps (T : Subgroup M) [T.Normal] [T.FiniteIndex] :
    ∃ I : Set M, I.Finite ∧ I.Nonempty ∧
      (∀ m : M, ∃ a : T, ∃ j ∈ I, m = T.subtype a * j) ∧ range T.subtype * I = univ := by
  let q := QuotientGroup.mk' T
  choose r hr using QuotientGroup.mk'_surjective T
  have split (m : M) : ∃ a : T, ∃ j ∈ range r, m = T.subtype a * j := by
    have h : m * (r (q m))⁻¹ ∈ T := by
      rw [← QuotientGroup.eq_one_iff,← QuotientGroup.mk'_apply,map_mul,map_inv,hr]
      exact mul_inv_cancel _
    exact ⟨⟨_,h⟩,_,⟨_,rfl⟩,(inv_mul_cancel_right _ _).symm⟩
  refine ⟨_,finite_range r,range_nonempty r,split,eq_univ_of_forall fun m => ?_⟩
  obtain ⟨a,j,hj,e⟩ := split m
  exact ⟨_,⟨a,rfl⟩,j,hj,e.symm⟩

theorem lifts (N : Subgroup G) [N.Normal]
    (D : Set (G ⧸ N)) (fd : D.Finite) (nd : D.Nonempty) :
    ∃ I : Set G, I.Finite ∧ I.Nonempty ∧
      ∀ i ∈ I, ∀ g : G, QuotientGroup.mk' N i * QuotientGroup.mk' N g ∈ D →
        ∃ a : N, ∃ j ∈ I, i * g = N.subtype a * j := by
  let q := QuotientGroup.mk' N
  choose r hr using QuotientGroup.mk'_surjective N
  refine ⟨_,fd.image r,nd.image r,fun i _ g hg => ?_⟩
  have h : i * g * (r (q (i*g)))⁻¹ ∈ N := by
    rw [← QuotientGroup.eq_one_iff,← QuotientGroup.mk'_apply,map_mul,map_inv,hr]
    exact mul_inv_cancel _
  exact ⟨⟨_,h⟩,_,⟨q (i*g),by rwa [map_mul],rfl⟩,(inv_mul_cancel_right _ _).symm⟩

theorem compact_pieces {V : Type} [MetricSpace V] {K : Set V} (ck : IsCompact K)
    (prop : Set V → Prop) (localPiece : ∀ u ∈ K, ∃ O ∈ 𝓝 u,
      ∀ W : Set V, IsCompact W → W.Nonempty → W ⊆ K → W ⊆ O → prop W) :
    ∃ F : Set (Set V), F.Finite ∧ K ⊆ ⋃₀ F ∧ ∀ W ∈ F, prop W := by
  choose O ho pick using localPiece
  choose B hb closed sub using fun u hu => exists_mem_nhds_isClosed_subset (ho u hu)
  obtain ⟨t,cover⟩ := ck.elim_nhds_subcover' B hb
  let W (u : K) := K ∩ B u u.property
  refine ⟨_,t.finite_toSet.image W,?_,?_⟩
  · intro v hv
    obtain ⟨u,h⟩ := mem_iUnion.mp (cover hv)
    obtain ⟨hu,hv'⟩ := mem_iUnion.mp h
    exact mem_sUnion.mpr ⟨_,⟨u,hu,rfl⟩,hv,hv'⟩
  · rintro _ ⟨u,_,rfl⟩
    exact pick u u.property _ (ck.inter_right (closed _ _))
      ⟨u,u.property,mem_of_mem_nhds (hb _ _)⟩ inter_subset_left
      (inter_subset_right.trans (sub _ _))

end Poly
