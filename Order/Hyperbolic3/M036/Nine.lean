module
public import Order.Hyperbolic3.M036.Kernel
public import Mathlib.Tactic.IntervalCases

/-! The exponent sums modulo three determine the trace modulo three.
Combining with trace parity restricts the differences of rows in a collision
at a product of maximal height. -/
@[expose] public section
namespace Nine
open Five Proof Proof.L Witness.M44 Extreme Complex
abbrev F := ZMod 3
abbrev D := Multiplicative (F × F)
local instance : Fintype D := Fintype.ofEquiv (F × F) Multiplicative.ofAdd
def deg (i : Bool) : D := Multiplicative.ofAdd (if i then (0,1) else (1,0))
theorem relations (w : FreeGroup Bool) (h : w ∈ rels r s) :
    FreeGroup.lift deg w = 1 := by
  have he : FreeGroup.lift deg ∘ FreeGroup.of = deg := by
    funext i
    exact FreeGroup.lift_apply_of
  rcases (show w = ev FreeGroup.of r ∨ w = ev FreeGroup.of s by simpa [rels] using h) with h|h
  all_goals rw [h,ev_map,he]; decide +kernel

def η : G →* D := PresentedGroup.toGroup relations
abbrev K₉ : Subgroup G := η.ker
theorem onto : Function.Surjective η := by
  have all : ∀ j : D, ∃ x y : Fin 3, (deg false)^x.val * (deg true)^y.val = j :=
    by decide +kernel
  intro j
  obtain ⟨x,y,hxy⟩ := all j
  refine ⟨(gen r s false)^x.val*(gen r s true)^y.val,?_⟩
  rw [map_mul,map_pow,map_pow,show η (gen r s false) = deg false from
    PresentedGroup.toGroup.of relations,show η (gen r s true) = deg true from
    PresentedGroup.toGroup.of relations,hxy]

lemma project (w : Word) : η (val r s w) = ev deg w := by
  have he : η ∘ gen r s = deg := by funext i; exact PresentedGroup.toGroup.of relations
  exact (ev_map (gen r s) η w).trans (by rw [he])

abbrev State := F × F × F × F
def data (p : Four ℤ) : State :=
  let (_,v,w,h) := p
  (((tr p).1:F) - (tr p).2,(tr p).2, (v.1:F)-v.2+h.1-h.2,(w.1:F)-w.2+h.1-h.2)

def adv (p : State) (c : L) : State :=
  let (m,n,x,y) := p
  match c with
  | a => (m,n-m-x,x-m,y)
  | A => (m,n-m+x,x+m,y)
  | b => (m,n-m-y,x,y-m)
  | B => (m,n-m+y,x,y+m)

private lemma update_a (p : Four ℤ) : data (step p a) = adv (data p) a := by
  rcases p with ⟨⟨u,U⟩,⟨v,V⟩,⟨w,W⟩,⟨h,H⟩⟩
  have h3 : (3 : F) = 0 := by decide +kernel
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals simp [data,step,adv,tr,T,Z]
  · linear_combination (-(u:F) - (v:F) + (V:F) + (w:F) + (W:F)) * h3
  · linear_combination ((u:F) - (U:F) - 2*(V:F) - (w:F) - (W:F) + (h:F)) * h3
  · linear_combination ((u:F) - (U:F) - (v:F) - (V:F) - (w:F) - (W:F) + (h:F) + (H:F)) * h3
  · linear_combination (-(w:F)) * h3

private lemma update_A (p : Four ℤ) : data (step p A) = adv (data p) A := by
  rcases p with ⟨⟨u,U⟩,⟨v,V⟩,⟨w,W⟩,⟨h,H⟩⟩
  have h3 : (3 : F) = 0 := by decide +kernel
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals simp [data,step,adv,tr,T,Z]
  · linear_combination (-(u:F) + (v:F) - (w:F) - (h:F) - (H:F)) * h3
  · linear_combination ((u:F) - (U:F) - (v:F) - (W:F) + (h:F) + (H:F)) * h3
  · linear_combination (-(u:F) + (U:F) + (V:F) + (w:F) + (W:F) - 2*(h:F) - (H:F)) * h3
  · linear_combination (-(h:F)) * h3

private lemma update_b (p : Four ℤ) : data (step p b) = adv (data p) b := by
  rcases p with ⟨⟨u,U⟩,⟨v,V⟩,⟨w,W⟩,⟨h,H⟩⟩
  have h3 : (3 : F) = 0 := by decide +kernel
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals simp [data,step,adv,tr,T,Z]
  · linear_combination (-(u:F) + (v:F) + (V:F) - (w:F) + (W:F)) * h3
  · linear_combination ((u:F) - (U:F) - (v:F) - (V:F) - 2*(W:F) + (h:F)) * h3
  · linear_combination (-(h:F)) * h3
  · linear_combination ((u:F) - (U:F) - (V:F) - (w:F) - (W:F)) * h3

private lemma update_B (p : Four ℤ) : data (step p B) = adv (data p) B := by
  rcases p with ⟨⟨u,U⟩,⟨v,V⟩,⟨w,W⟩,⟨h,H⟩⟩
  have h3 : (3 : F) = 0 := by decide +kernel
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals simp [data,step,adv,tr,T,Z]
  · linear_combination (-(u:F) - (v:F) + (w:F) - (h:F) - (H:F)) * h3
  · linear_combination ((u:F) - (U:F) - (V:F) - (w:F) + (h:F) + (H:F)) * h3
  · linear_combination (-(v:F)) * h3
  · linear_combination (-(u:F) + (U:F) + (V:F) + (W:F) - (h:F)) * h3

lemma update (p : Four ℤ) (c : L) : data (step p c) = adv (data p) c := by
  cases c
  · exact update_a p
  · exact update_b p
  · exact update_A p
  · exact update_B p

def QF (j : D) : F := j.toAdd.1^2 + j.toAdd.2^2
def need (j : D) : State := (-1,QF j,j.toAdd.1,j.toAdd.2)
lemma next (j : D) (c : L) : adv (need j) c = need (j * letter deg c) := by
  have h : ∀ j : D, adv (need j) a = need (j * letter deg a) ∧
      adv (need j) A = need (j * letter deg A) ∧
      adv (need j) b = need (j * letter deg b) ∧
      adv (need j) B = need (j * letter deg B) := by decide +kernel
  obtain ⟨h1,h2,h3,h4⟩ := h j
  cases c <;> assumption

theorem invariant (w : Word) : data (coeff w) = need (ev deg w) := by
  induction w using List.reverseRecOn with
  | nil => decide +kernel
  | append_singleton w c ih =>
    rw [ev_cat,show ev deg [c] = letter deg c by simp [ev]]
    rw [show coeff (w++[c]) = step (coeff w) c by simp [coeff],update,ih,next]

def edge (g : G) : Prop :=
  (expected (χ g) = (0,1) ∧ QF (η g) = 1) ∨
  (expected (χ g) = (1,1) ∧ QF (η g) = 2)

lemma small (x y : ℤ) (low : x*x+x*y+y*y < 4) (red : (x:F)-y = -1)
    (neq : (x,y) ≠ (-1,0)) : (x,y) = (0,1) ∨ (x,y) = (1,-1) := by
  have a : x*x ≤ 4 := by nlinarith [sq_nonneg (x+2*y)]
  have b : y*y ≤ 4 := by nlinarith [sq_nonneg (2*x+y)]
  have hx : -2 ≤ x ∧ x ≤ 2 := by constructor <;> nlinarith
  have hy : -2 ≤ y ∧ y ≤ 2 := by constructor <;> nlinarith
  obtain ⟨xl,xh⟩ := hx
  obtain ⟨yl,yh⟩ := hy
  interval_cases x <;> interval_cases y <;> revert low red neq <;> decide +kernel

theorem shortEdge (w : Word) (neq : tr (coeff w) ≠ (-1,0))
    (low : let (x,y) := tr (coeff w); x*x+x*y+y*y < 4) : edge (val r s w) := by
  have st := invariant w
  have red : ((tr (coeff w)).1:F) - (tr (coeff w)).2 = -1 := congrArg Prod.fst st
  have sum : ((tr (coeff w)).2:F) = QF (ev deg w) := congrArg (fun p => p.2.1) st
  have bitEq := (tr_bit (coeff w)).trans (word_bit w).1
  unfold edge
  rw [Nine.project,Five.project,←bitEq,←sum]
  rcases small (tr (coeff w)).1 (tr (coeff w)).2 low red neq with e | e
  · rw [show tr (coeff w) = (0,1) from e]; decide +kernel
  · rw [show tr (coeff w) = (1,-1) from e]; decide +kernel



/-- A trace of −1 would be an element of projective order three. -/
def NoThird : Prop := ∀ w : Word, tr (coeff w) ≠ (-1,0)

theorem escape (M : Model) (ok : NoThird) (g x : G) (ng : g ≠ 1) (no : ¬ edge g) :
    H M x < H M (g*x) ∨ H M x < H M (g⁻¹*x) := by
  obtain ⟨w,rfl⟩ := represented g
  refine escapeOf M _ _ ng _ ?_ (M.traceLaw w x)
  have h := mt (shortEdge w (ok w)) no
  generalize tr (coeff w) = e at h ⊢
  obtain ⟨u,v⟩ := e
  have k : (4:ℤ) ≤ u*u+u*v+v*v := le_of_not_gt h
  have k' : (4:ℝ) ≤ (u:ℝ)*u+u*v+v*v := by exact_mod_cast k
  have e : normSq (eval M.t (u,v)) = (u:ℝ)*u+u*v+v*v := by
    simp [eval,normSq_apply]
    rw [show M.t.re = 1/2 by linarith [M.realPart]]
    linear_combination ((v:ℝ)^2/4)*M.imagPart
  exact e.symm ▸ k'

theorem diffuse (M : Model) (ok : NoThird) : Diffuse K₉ := by
  rintro S ⟨ne,bad⟩
  obtain ⟨x,hx,top⟩ := Finset.exists_max_image S (fun x : K₉ => H M x) ne
  obtain ⟨g,ng,hy,hz⟩ := bad x hx
  have n : (g:G) ≠ 1 := fun h => ng (Subtype.ext h)
  have none : ¬edge g := by
    have z : QF (η g) = 0 := by rw [show η g = 1 from g.property]; decide +kernel
    unfold edge
    rw [z]
    rintro (⟨_,h⟩|⟨_,h⟩)
    · exact (by decide +kernel : (0:F) ≠ 1) h
    · exact (by decide +kernel : (0:F) ≠ 2) h
  rcases escape M ok _ x n none with c|c
  · exact c.not_ge (top _ hy)
  · exact c.not_ge (top _ hz)

theorem kernelUP (M : Model) (ok : NoThird) : UniqueProds K₉ := diffuse_up (diffuse M ok)

theorem peak (M : Model) (ok : NoThird) (A B : Finset G)
    {x y u v : G} (hx : x ∈ A) (hy : y ∈ B) (ua : u ∈ A) (vb : v ∈ B)
    (top : ∀ p ∈ A ×ˢ B, H M (p.1*p.2) ≤ H M (x*y))
    (e : u*v = x*y) (ne : u ≠ x) : edge (u*x⁻¹) := by
  by_contra off
  rcases Nine.escape M ok (u*x⁻¹) (x*y) (mt mul_inv_eq_one.mp ne) off with h|h
  · rw [mul_assoc,inv_mul_cancel_left] at h
    exact h.not_ge (top (u,y) (Finset.mem_product.mpr ⟨ua,hy⟩))
  · have q : (u*x⁻¹)⁻¹*(x*y)=x*v := by
      rw [←e,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left]
    rw [q] at h
    exact h.not_ge (top (x,v) (Finset.mem_product.mpr ⟨hx,vb⟩))

/-- Five pairwise compatible residue classes in cyclic order would give
such a pentagon in the grid. Translate its initial grid point to zero. -/
theorem noPentagon : ∀ a b c d : D,
    QF a = 1 → QF b = 2 → QF c = 2 → QF d = 1 →
    QF (b*a⁻¹) = 1 → QF (c*a⁻¹) = 2 → QF (d*a⁻¹) = 2 →
    QF (c*b⁻¹) = 1 → QF (d*b⁻¹) = 2 → QF (d*c⁻¹) = 1 → False := by
  decide +kernel

/-- If a bad rectangle exists, a collision at its maximum must use
one of the sixteen allowed differences in the quotient of order 45. -/
theorem needed (M : Model) (ok : NoThird) (A B : Finset G)
    (ha : A.Nonempty) (hb : B.Nonempty)
    (bad : ¬ ∃ a ∈ A, ∃ b ∈ B, UniqueMul A B a b) :
    ∃ x ∈ A, ∃ y ∈ B, ∃ u ∈ A, ∃ v ∈ B, u*v = x*y ∧ edge (u*x⁻¹) := by
  obtain ⟨⟨x,y⟩,hm,top⟩ := Finset.exists_max_image (A ×ˢ B) (fun p => H M (p.1*p.2))
    (ha.product hb)
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hm
  have hu : ¬ UniqueMul A B x y := fun h => bad ⟨x,hx,y,hy,h⟩
  unfold UniqueMul at hu
  push Not at hu
  obtain ⟨u,v,ua,vb,e,n⟩ := hu
  have ne : u ≠ x := by
    intro eq
    exact n eq (mul_left_cancel (by rwa [eq] at e : x*v=x*y))
  refine ⟨x,hx,y,hy,u,ua,v,vb,e,?_⟩
  exact peak M ok A B hx hy ua vb top e ne

end Nine
