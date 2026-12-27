module
public import Order.Hyperbolic3.M036.Frame
public import Order.Hyperbolic3.M036.Estimates

/-! The semantics of a closed branch. The two externally evaluated finite
facts are separated: completeness of the move pool, and a covering by
closed trees. An approximate match may drop a constraint in a child. -/
@[expose] public section
noncomputable section
namespace Boundary
open Classical Complex
variable {M : Model}

def Cap (x y : Vec) (D K : ℝ) : Prop :=
  0 ≤ K ∧ 0 < normSq (wedge x y) ∧
  D^2 * (sq x + sq y + 2*‖dot x y‖) ≤ K^2 * normSq (wedge x y)

lemma Cap.bound {v x y : Vec} {D K : ℝ} (h : Cap x y D K)
    (hx : ‖wedge v x‖ ≤ D) (hy : ‖wedge v y‖ ≤ D) : size v ≤ K := by
  apply le_of_sq_le_sq _ h.1
  rw [size_sq]
  exact le_of_mul_le_mul_right ((cap v x y D hx hy).trans h.2.2) h.2.1

def Possible (M : Model) (p q : Vec) (K L : ℝ) (S T : Finset Γ) (x y : Γ) :=
    size (atG M x p) ≤ K ∧ size (atG M y q) ≤ L ∧
    (∀ z ∈ T, ‖wedge (atG M x p) (atG M z q)‖ ≤ ‖wedge p q‖) ∧
    (∀ z ∈ S, ‖wedge (atG M z p) (atG M y q)‖ ≤ ‖wedge p q‖)

def numerator (x y : Vec) (K L : ℝ) : ℝ := K^2*sq y+L^2*sq x+2*K*L*‖dot y x‖

inductive Closed (M : Model) (pool : Finset Γ) (p q : Vec) (K L : ℝ) :
    Finset Γ → Finset Γ → Prop
  | prune {S T : Finset Γ} (x y : Γ) (hx : x ∈ S) (hy : y ∈ T)
      (deny : ‖wedge p q‖ < ‖wedge (atG M x p) (atG M y q)‖) :
      Closed M pool p q K L S T
  | weaken {S T U V : Finset Γ} (left : U ⊆ S) (right : V ⊆ T)
      (sub : Closed M pool p q K L U V) : Closed M pool p q K L S T
  | branch {S T : Finset Γ} (i j : Γ) (hi : i ∈ S) (hj : j ∈ T) (lim : ℝ)
      (pos : 0 < normSq (wedge (atG M i p) (atG M j q)))
      (valid : numerator (atG M i p) (atG M j q) K L ≤
        lim * normSq (wedge (atG M i p) (atG M j q)))
      (small : lim ≤ 200)
      (steps : ∀ g ∈ pool, g ≠ 1 → F (M.ρ g) ≤ lim →
        Possible M p q K L S T (g*i) (g*j) →
        Closed M pool p q K L (insert (g*i) S) (insert (g*j) T)) :
      Closed M pool p q K L S T

def Full (M : Model) (pool : Finset Γ) : Prop :=
  ∀ g, g ≠ 1 → F (M.ρ g) ≤ 200 → g ∈ pool

theorem closed_sound {pool X Y S T : Finset Γ} {a : Γ} {p q : Vec} {K L : ℝ}
    (cert : Closed M pool p q K L S T) (full : Full M pool)
    (P : Peak M X Y a p q)
    (rx : ∀ x ∈ X, size (atG M x p) ≤ K)
    (cy : ∀ y ∈ Y, size (atG M y q) ≤ L)
    (sx : S ⊆ X) (ty : T ⊆ Y) : False := by
  induction cert with
  | prune x y hx hy deny => exact deny.not_ge (P.top _ (sx hx) _ (ty hy))
  | weaken l r _ ih => exact ih (l.trans sx) (r.trans ty)
  | @branch S T i j hi hj lim pos valid small steps ih =>
    obtain ⟨g,ng,gi,gj⟩ := P.bad _ (sx hi) _ (ty hj)
    have hk := rx _ gi
    have hl := cy _ gj
    have ok : Possible M p q K L S T (g*i) (g*j) :=
      ⟨hk,hl,fun z hz => P.top _ gi _ (ty hz),fun z hz => P.top _ (sx hz) _ gj⟩
    rw [at_mul] at hk hl
    have inrange : F (M.ρ g) ≤ lim := le_of_mul_le_mul_right
      ((ceiling (M.ρ g) (atG M i p) (atG M j q) _ _ hk hl).trans valid) pos
    have hp := full g ng (inrange.trans small)
    exact ih g hp ng inrange ok (Finset.insert_subset gi sx) (Finset.insert_subset gj ty)

/-- Finite computation, stated for the points of each verified box. -/
def Cover (H : Frame M) (pool : Finset Γ) : Prop :=
  ∀ t u, Region t u →
  let p : Vec := (1,t)
  let q : Vec := (u,1)
  let D := ‖wedge p q‖
  D < ‖wedge (atG M H.a p) q‖ ∨ D < ‖wedge p (atG M H.a q)‖ ∨
  ∃ K L, Cap q (atG M H.a q) D K ∧ Cap p (atG M H.a p) D L ∧
    Closed M pool p q K L {1,H.a} {1,H.a}

theorem unique (H : Frame M) (pool : Finset Γ) (full : Full M pool) (cover : Cover H pool) :
    UniqueProds Γ := by
  by_contra bad
  obtain ⟨t,u,⟨X,Y,P⟩,region⟩ := compact H bad
  have top := P.top
  rcases cover t u region with left | right | ⟨K,L,k,l,c⟩
  · have h := top _ P.xg _ P.y1
    rw [at_one] at h
    exact left.not_ge h
  · have h := top _ P.x1 _ P.yg
    rw [at_one] at h
    exact right.not_ge h
  refine closed_sound c full P ?_ ?_ ?_ ?_
  · intro x hx
    have h := top _ hx _ P.y1
    rw [at_one] at h
    exact k.bound h (top _ hx _ P.yg)
  · intro y hy
    have h := top _ P.x1 _ hy
    rw [at_one] at h
    apply l.bound
    · rw [flip,norm_neg]; exact h
    · rw [flip,norm_neg]; exact top _ P.xg _ hy
  · exact Finset.insert_subset P.x1 (Finset.singleton_subset_iff.mpr P.xg)
  · exact Finset.insert_subset P.y1 (Finset.singleton_subset_iff.mpr P.yg)

theorem separation (H : Frame M) (pool : Finset Γ) (full : Full M pool)
    (cover : Cover H pool) : UniqueProds Γ ∧ ¬ Extreme.Diffuse Γ :=
  ⟨unique H pool full cover,Witness.M44.result.1⟩

end Boundary
