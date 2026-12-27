module
public import Order.Hyperbolic3.M036.Nine
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp

/-! Boundary reduction for m036(-3,2). The representation data and the
geometric change of frame are kept separate from the certificate. -/
@[expose] public section
noncomputable section
namespace Boundary
open Classical Complex Proof Witness.M44
abbrev Γ := Five.G
abbrev Vec := ℂ × ℂ
structure Mat where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  deriving DecidableEq

def act (M : Mat) (p : Vec) : Vec := (M.a*p.1+M.b*p.2,M.c*p.1+M.d*p.2)
def tr (M : Mat) := M.a+M.d
def wedge (p q : Vec) : ℂ := p.1*q.2-p.2*q.1
def scale (c : ℂ) (p : Vec) : Vec := (c*p.1,c*p.2)
def diag (l u : ℂ) : Mat := ⟨l,0,0,u⟩
lemma flip (x y : Vec) : wedge y x = -wedge x y := by unfold wedge; ring

structure Model where
  ρ : Γ → Mat
  mul : ∀ g h v, act (ρ (g*h)) v = act (ρ g) (act (ρ h) v)
  one : ∀ v, act (ρ 1) v = v
  unit : ∀ g, (ρ g).a*(ρ g).d - (ρ g).b*(ρ g).c = 1
  inj : Function.Injective ρ
  free : ∀ g : Γ, g ≠ 1 → g ≠ g⁻¹
  t : ℂ
  re : 2*t.re = 1
  im : 4*(t.im*t.im) = 3
  trace : ∀ w, tr (ρ (val r s w)) = Five.eval t (Five.tr (Five.coeff w))
  noThird : Nine.NoThird

variable (M : Model)
def atG (g : Γ) := act (M.ρ g)
lemma at_mul (g h : Γ) (x : Vec) : atG M (g*h) x = atG M g (atG M h x) := M.mul g h x
@[simp] lemma at_one (x : Vec) : atG M 1 x = x := M.one x
lemma preserve (g : Γ) (x y : Vec) : wedge (atG M g x) (atG M g y) = wedge x y := by
  unfold atG wedge act
  dsimp
  linear_combination (x.1*y.2-x.2*y.1) * M.unit g
lemma shift (g h : Γ) (x y : Vec) :
    wedge (atG M g x) (atG M h y) = wedge x (atG M (g⁻¹*h) y) := by
  rw [←preserve M g x (atG M (g⁻¹*h) y),←at_mul,mul_inv_cancel_left]
lemma cross (g : Γ) (x y : Vec) :
    wedge (atG M g x) y + wedge x (atG M g y) = tr (M.ρ g)*wedge x y := by
  simp only [atG,act,wedge,tr]
  ring

/-- Simultaneously avoid a finite family of nonzero affine functions. -/
lemma avoid {ι : Type} (S : Finset ι) (a b : ι → ℂ)
    (h : ∀ i ∈ S, a i ≠ 0 ∨ b i ≠ 0) :
    ∃ z : ℂ, ∀ i ∈ S, a i + b i*z ≠ 0 := by
  obtain ⟨z,hz⟩ := Infinite.exists_notMem_finset (S.image fun i => -a i/b i)
  refine ⟨z,?_⟩
  intro i hi e
  apply hz
  refine Finset.mem_image.mpr ⟨i,hi,?_⟩
  have hb : b i ≠ 0 := by
    intro s
    rw [s,zero_mul,add_zero] at e
    exact (h i hi).elim (fun f => f e) (fun f => f s)
  apply (div_eq_iff hb).mpr
  linear_combination -e

/-- Avoid equal matrix coefficients even when their absolute values tie. -/
lemma separate (S : Finset Mat) :
    ∃ x y : Vec, ∀ m ∈ S, ∀ n ∈ S, m ≠ n → wedge x (act m y) ≠ wedge x (act n y) := by
  let P := (S ×ˢ S).filter fun p => p.1 ≠ p.2
  let first := fun p : Mat × Mat => p.1.a ≠ p.2.a ∨ p.1.b ≠ p.2.b
  let a := fun p : Mat × Mat => if first p then p.1.a-p.2.a else p.1.c-p.2.c
  let b := fun p : Mat × Mat => if first p then p.1.b-p.2.b else p.1.d-p.2.d
  have hh : ∀ p ∈ P, a p ≠ 0 ∨ b p ≠ 0 := by
    rintro ⟨m,n⟩ hp
    have ne : m ≠ n := (Finset.mem_filter.mp hp).2
    dsimp [a,b]
    by_cases h : first (m,n)
    · simp only [ite_eq_left h,sub_ne_zero]
      exact h
    · simp only [ite_eq_right h,sub_ne_zero]
      simp only [first,not_or,ne_eq,not_not] at h
      by_contra! h'
      cases m; cases n
      simp_all
  obtain ⟨z,hz⟩ := avoid P a b hh
  let v := fun m => act m (1,z)
  have neq : ∀ p ∈ P, (v p.1).2 - (v p.2).2 ≠ 0 ∨ (v p.2).1 - (v p.1).1 ≠ 0 := by
    intro p hp
    have h := hz p hp
    dsimp [a,b] at h
    by_cases c : first p
    · rw [ite_eq_left c,ite_eq_left c] at h
      right; intro e; apply h
      dsimp [v,act] at e
      linear_combination -e
    · rw [ite_eq_right c,ite_eq_right c] at h
      left; intro e; apply h
      dsimp [v,act] at e
      linear_combination e
  obtain ⟨w,hw⟩ := avoid P (fun p => (v p.1).2 - (v p.2).2)
    (fun p => (v p.2).1 - (v p.1).1) neq
  refine ⟨(1,w),(1,z),?_⟩
  intro m hm n hn h e
  apply hw (m,n) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm,hn⟩,h⟩)
  dsimp [v]
  dsimp [wedge] at e
  linear_combination e

def Fails (X Y : Finset Γ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ∃ g : Γ, g ≠ 1 ∧ g*x ∈ X ∧ g*y ∈ Y

theorem obstruction (h : ¬ UniqueProds Γ) :
    ∃ X Y : Finset Γ, X.Nonempty ∧ Y.Nonempty ∧ Fails X Y := by
  by_contra no
  apply h
  constructor
  intro A B ha hb
  by_contra bad
  apply no
  refine ⟨A.image Inv.inv,B,ha.image _,hb,?_⟩
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  have hn : ¬ UniqueMul A B a y := fun p => bad ⟨a,ha,y,hy,p⟩
  unfold UniqueMul at hn
  push Not at hn
  obtain ⟨c,d,hc,hd,e,ne⟩ := hn
  refine ⟨c⁻¹*a,fun eq => ne (inv_mul_eq_one.mp eq) ?_,?_,?_⟩
  · rw [inv_mul_eq_one.mp eq] at e
    exact mul_left_cancel e
  · rw [mul_inv_cancel_right]
    exact Finset.mem_image.mpr ⟨c,hc,rfl⟩
  · rw [mul_assoc,←e,inv_mul_cancel_left]; exact hd

/-- Two different complex numbers of modulus at most |p| cannot
have sum t p for |t| >= 2. -/
theorem sharp (u v p t : ℂ) (h : u+v=t*p) (ne : u ≠ v)
    (hu : ‖u‖ ≤ ‖p‖) (hv : ‖v‖ ≤ ‖p‖) : normSq t < 4 := by
  have hs := congrArg normSq h
  rw [normSq_add,normSq_mul] at hs
  have hd := normSq_pos.mpr (sub_ne_zero.mpr ne)
  rw [normSq_sub] at hd
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) hu 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) hv 2
  rw [Complex.sq_norm,Complex.sq_norm] at h₁ h₂
  by_contra! e
  linarith only [h₁,h₂,hs,hd,mul_le_mul_of_nonneg_right e (normSq_nonneg p)]

def Short (g : Γ) : Prop := tr (M.ρ g) = M.t ∨ tr (M.ρ g) = 1-M.t
lemma short (g : Γ) (h : normSq (tr (M.ρ g)) < 4) : Short M g := by
  obtain ⟨w,rfl⟩ := Five.represented g
  unfold Short
  rw [M.trace] at h ⊢
  have st := Nine.invariant w
  have red : ((Five.tr (Five.coeff w)).1:Nine.F)-(Five.tr (Five.coeff w)).2 = -1 :=
    congrArg Prod.fst st
  have ne := M.noThird w
  generalize Five.tr (Five.coeff w) = k at red ne h ⊢
  obtain ⟨u,v⟩ := k
  have e : normSq (Five.eval M.t (u,v)) = (u:ℝ)*u+u*v+v*v := by
    simp [Five.eval,normSq_apply]
    rw [show M.t.re = 1/2 by linarith [M.re]]
    linear_combination ((v:ℝ)^2/4)*M.im
  rw [e] at h
  have h' : u*u+u*v+v*v < (4:ℤ) := by exact_mod_cast h
  rcases Nine.small u v h' red ne with c|c
  · rw [c]; simp [Five.eval]
  · rw [c]; simp [Five.eval,sub_eq_add_neg]

structure Peak (X Y : Finset Γ) (g : Γ) (p q : Vec) : Prop where
  x1 : 1 ∈ X
  y1 : 1 ∈ Y
  xg : g ∈ X
  yg : g ∈ Y
  nz : wedge p q ≠ 0
  top : ∀ x ∈ X, ∀ y ∈ Y, ‖wedge (atG M x p) (atG M y q)‖ ≤ ‖wedge p q‖
  bad : Fails X Y

theorem normalize (fail : ¬UniqueProds Γ) :
    ∃ X Y g p q, Peak M X Y g p q ∧ Short M g := by
  obtain ⟨X,Y,nx,ny,f⟩ := obstruction fail
  let P := X ×ˢ Y
  let mat := fun z : Γ × Γ => M.ρ (z.1⁻¹*z.2)
  obtain ⟨v,w,sep⟩ := separate (P.image mat)
  let H := fun z : Γ × Γ => ‖wedge (atG M z.1 v) (atG M z.2 w)‖
  obtain ⟨⟨x,y⟩,h,best⟩ := Finset.exists_max_image P H (nx.product ny)
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp h
  obtain ⟨g,hg,gx,gy⟩ := f x hx y hy
  let p := atG M x v
  let q := atG M y w
  have high (a : Γ) (ha : a ∈ X) (b : Γ) (hb : b ∈ Y) :
      ‖wedge (atG M a v) (atG M b w)‖ ≤ ‖wedge p q‖ :=
    best (a,b) (Finset.mem_product.mpr ⟨ha,hb⟩)
  have ne : wedge (atG M g p) q ≠ wedge p (atG M g q) := by
    dsimp [p,q]
    rw [←at_mul,←at_mul,shift,shift]
    refine sep _ (Finset.mem_image.mpr ⟨(g*x,y),Finset.mem_product.mpr ⟨gx,hy⟩,rfl⟩)
      _ (Finset.mem_image.mpr ⟨(x,g*y),Finset.mem_product.mpr ⟨hx,gy⟩,rfl⟩) ?_
    intro e
    have a := M.inj e
    rw [mul_inv_rev,mul_assoc] at a
    exact M.free g hg (mul_right_cancel (mul_left_cancel a)).symm
  have l : ‖wedge (atG M g p) q‖ ≤ ‖wedge p q‖ := by
    dsimp [p,q]; rw [←at_mul]; exact high _ gx _ hy
  have r : ‖wedge p (atG M g q)‖ ≤ ‖wedge p q‖ := by
    dsimp [p,q]; rw [←at_mul]; exact high _ hx _ gy
  let U := X.image (fun a => a*x⁻¹)
  let V := Y.image (fun a => a*y⁻¹)
  have um (a : Γ) : a ∈ U ↔ a*x ∈ X := by
    constructor
    · intro e
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp e
      simpa using hi
    · intro e; exact Finset.mem_image.mpr ⟨a*x,e,by simp⟩
  have vm (a : Γ) : a ∈ V ↔ a*y ∈ Y := by
    constructor
    · intro e
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp e
      simpa using hi
    · intro e; exact Finset.mem_image.mpr ⟨a*y,e,by simp⟩
  refine ⟨U,V,g,p,q,⟨(um _).mpr (by simpa), (vm _).mpr (by simpa),
    (um _).mpr gx,(vm _).mpr gy,?_,?_,?_⟩,short M g (sharp _ _ _ _ (cross M g p q) ne l r)⟩
  · intro h0
    rw [h0,norm_zero,norm_le_zero_iff] at l r
    exact ne (l.trans r.symm)
  · intro i hi j hj
    dsimp [p,q]
    rw [←at_mul,←at_mul]
    exact high _ ((um _).mp hi) _ ((vm _).mp hj)
  · intro i hi j hj
    obtain ⟨k,hk,ki,kj⟩ := f _ ((um _).mp hi) _ ((vm _).mp hj)
    exact ⟨k,hk,(um _).mpr (by rwa [mul_assoc]),(vm _).mpr (by rwa [mul_assoc])⟩

end Boundary
