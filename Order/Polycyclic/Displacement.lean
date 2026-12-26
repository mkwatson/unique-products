module
public import Order.Polycyclic.Layers

/-! Convert a test on linear directions into two rays with errors bounded
independently of the lattice parameter. This includes the change of section
after each possible quotient return. -/

@[expose] public section
namespace Poly
open scoped Pointwise RealInnerProductSpace
open Set Filter Topology
variable {G Q M L V : Type} [Group G] [Group Q] [Group M] [Group L]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Equivariance of horizontal coordinates and a section for rounding
horizontal displacements. No multiplicative section of the quotient is used. -/
structure Frame (H : Geometry L V) (π : G →* M) (f : L →* M)
    (I : Set M) (β : G →* Q) (back : M → Q → Prop) where
  A : M → V →L[ℝ] V
  add : ∀ a b, H.v (a*b) = H.v a + H.v b
  neg : ∀ a, H.v a⁻¹ = -H.v a
  turn : ∀ x a, ∃ b, x * f a = f b * x ∧ H.v b = A x (H.v a)
  repr : ∀ i ∈ I, ∀ g, back i (β g) → ∃ a, ∃ j ∈ I, i * π g = f a * j
  approx : ∀ w : V, w ≠ 0 → ∃ (a : ℕ → L) (t : ℕ → G) (C : ℝ),
    (∀ n : ℕ, π (t n) = f (a n) ∧ ‖H.v (a n) - (n:ℝ) • w‖ ≤ C) ∧
    ∀ J : Set G, J.Finite → ∀ᶠ n in atTop, t n ∉ J

variable {H : Geometry L V} {π : G →* M} {f : L →* M} {I : Set M}
  {β : G →* Q} {back : M → Q → Prop}
  (F : Frame H π f I β back)

/-- Test only the leading vectors. This contains no unknown future return
branches and no sets of left or right factors. -/
def Frame.Directions (F : Frame H π f I β back) (i : M) (K : Set V) : Prop :=
  IsCompact K ∧ K ⊆ Metric.sphere (0:V) 1 ∧
  ∃ U : Set G, (∀ S : Set G, S.Finite → Colourable S U) ∧
    ∀ E : Set G, E.Finite → E ⊆ U →
    ∃ (p : G) (w : V), w ≠ 0 ∧ ∀ h ∈ E, ∀ u ∈ K,
      0 < ⟪u, F.A (i * π h) w⟫ ∧ 0 < ⟪u, F.A (i * π h * (π p)⁻¹) (-w)⟫

include F in
theorem Frame.ray {i : M} {K : Set V} (x : M) (g : G) (d : ℕ → G) (hi : i ∈ I)
    (a : ℕ → L) (C : ℝ) (w : V) (close : ∀ n, ‖H.v (a n) - (n:ℝ) • w‖ ≤ C)
    (step : ∀ n, i * π (d n) = x * f (a n) * x⁻¹ * (i * π g))
    (pos : ∀ u ∈ K, 0 < ⟪u,F.A x w⟫)
    (done : back i (β g)) : Ray H π f I i K d := by
  obtain ⟨a₀,j,hj,eq⟩ := F.repr i hi g done
  refine ⟨F.A x w, ‖F.A x‖ * C + ‖H.v a₀‖,pos,fun n => ?_⟩
  obtain ⟨b,hb,vb⟩ := F.turn x (a n)
  refine ⟨b*a₀,j,hj,?_,?_⟩
  · rw [step,eq,hb,mul_inv_cancel_right,map_mul,mul_assoc]
  · rw [F.add,vb,add_sub_right_comm,← map_smul,← map_sub]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact ((F.A x).le_opNorm _).trans (mul_le_mul_of_nonneg_left (close n) (norm_nonneg _))

theorem Frame.piece {i : M} {K : Set V} (hi : i ∈ I)
    (data : F.Directions i K) : Piece H π f I β back i K := by
  obtain ⟨ck,sk,U,col,pick⟩ := data
  refine ⟨ck,sk,U,col,fun E fe eu => ?_⟩
  obtain ⟨p,w,nw,gain⟩ := pick E fe eu
  obtain ⟨a,t,C,ap,avoid⟩ := F.approx w nw
  refine ⟨β p,(fun n => t n * p),?_,?_⟩
  · intro J fj
    filter_upwards [avoid _ (fj.image (· * p⁻¹))] with n outside
    exact fun ht => outside ⟨t n * p, ht, mul_inv_cancel_right _ _⟩
  intro h hh z
  constructor
  · intro b
    refine F.ray (i * π h) (h * p * z) _ hi a C w (fun n => (ap n).2) ?_
      (fun u hu => (gain h hh u hu).1) (by simpa only [map_mul] using b)
    intro n
    simp only [map_mul,(ap n).1]
    group
  · intro b
    refine F.ray (i * π h * (π p)⁻¹) (h * p⁻¹ * z) _ hi
      (fun n => (a n)⁻¹) C (-w) ?_ ?_ (fun u hu => (gain h hh u hu).2)
      (by simpa only [map_mul,map_inv] using b)
    · intro n
      rw [F.neg,smul_neg,neg_sub_neg,norm_sub_rev]
      exact (ap n).2
    intro n
    simp only [map_mul,map_inv,(ap n).1]
    group

theorem Frame.layers {i : M} {B : Set V} (hi : i ∈ I)
    (l : Layers (F.Directions i) B) : Layers (Piece H π f I β back i) B := by
  induction l with
  | empty => exact .empty
  | next _ compact cover ih =>
    refine .next ih compact ?_
    intro K ck sk
    obtain ⟨A,fa,sub,dir⟩ := cover K ck sk
    exact ⟨A,fa,sub,fun W hW => F.piece hi (dir W hW)⟩

end Poly
