module
public import Order.Hyperbolic3.M036.Boundary

/-! Reduction to the actual region used in the certificate. -/
@[expose] public section
noncomputable section
namespace Boundary
open Classical
variable {M : Model} {X Y : Finset Γ} {g : Γ} {p q : Vec}

structure Change (M : Model) (g h : Γ) where
  σ : Γ ≃* Γ
  send : σ g = h
  R : Vec → Vec
  cov : ∀ k v, atG M (σ k) (R v) = R (atG M k v)
  c : ℝ
  pos : 0 < c
  det : ∀ x y, ‖wedge (R x) (R y)‖ = c * ‖wedge x y‖

lemma Peak.transfer (P : Peak M X Y g p q) {h : Γ} (e : Change M g h) :
    Peak M (X.image e.σ) (Y.image e.σ) h (e.R p) (e.R q) := by
  refine ⟨Finset.mem_image.mpr ⟨1,P.x1,map_one _⟩,Finset.mem_image.mpr ⟨1,P.y1,map_one _⟩,
    Finset.mem_image.mpr ⟨g,P.xg,e.send⟩,Finset.mem_image.mpr ⟨g,P.yg,e.send⟩,?_,?_,?_⟩
  · apply norm_pos_iff.mp
    rw [e.det]
    exact mul_pos e.pos (norm_pos_iff.mpr P.nz)
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    rw [e.cov,e.cov,e.det,e.det]
    exact mul_le_mul_of_nonneg_left (P.top _ hi _ hj) e.pos.le
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨k,hk,ki,kj⟩ := P.bad _ hi _ hj
    exact ⟨e.σ k,fun z => hk (e.σ.injective (z.trans (map_one _).symm)),
      Finset.mem_image.mpr ⟨_,ki,map_mul _ _ _⟩,Finset.mem_image.mpr ⟨_,kj,map_mul _ _ _⟩⟩

lemma Peak.swap (P : Peak M X Y g p q) : Peak M Y X g q p := by
  refine ⟨P.y1,P.x1,P.yg,P.xg,by rw [flip]; exact neg_ne_zero.mpr P.nz,?_,?_⟩
  · intro y hy x hx
    rw [flip,flip p q,norm_neg,norm_neg]
    exact P.top _ hx _ hy
  · intro y hy x hx
    obtain ⟨k,ne,a,b⟩ := P.bad _ hx _ hy
    exact ⟨k,ne,b,a⟩

lemma scale_act (M : Model) (g : Γ) (z : ℂ) (v : Vec) :
    atG M g (scale z v) = scale z (atG M g v) := by
  apply Prod.ext <;> dsimp [atG,act,scale] <;> ring
lemma scale_wedge (c d : ℂ) (x y : Vec) :
    wedge (scale c x) (scale d y) = c*d*wedge x y := by
  dsimp [wedge,scale]; ring

lemma Peak.rescale (P : Peak M X Y g p q) {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) :
    Peak M X Y g (scale c p) (scale d q) := by
  refine ⟨P.x1,P.y1,P.xg,P.yg,?_,?_,P.bad⟩
  · rw [scale_wedge]
    exact mul_ne_zero (mul_ne_zero hc hd) P.nz
  · intro x hx y hy
    rw [scale_act,scale_act,scale_wedge,scale_wedge,norm_mul,norm_mul (c*d)]
    exact mul_le_mul_of_nonneg_left (P.top _ hx _ hy) (norm_nonneg _)

structure Frame (M : Model) where
  a : Γ
  l : ℂ
  μ : ℂ
  big : 1539/1000 < ‖l‖
  small : ‖l‖ < 1540/1000
  inv : l*μ = 1
  matrix : M.ρ a = diag l μ
  partner : ∀ g, Short M g → Nonempty (Change M g a)
  powers : ∀ k : ℤ, ∃ e : Change M a a, ∃ d : ℂ,
    ‖d‖ = ‖l‖ ^ k ∧ ∀ v, e.R v = (v.1,d*v.2)

variable (H : Frame M)
lemma noExpansion {a b : ℂ} (ha : 1 < ‖a‖) (hb : b ≠ 0) : ¬ ‖a*b‖ ≤ ‖b‖ := by
  rw [norm_mul]; exact not_le.mpr (by simpa using mul_lt_mul_of_pos_right ha (norm_pos_iff.mpr hb))

lemma Frame.coords (P : Peak M X Y H.a p q) : p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  have left := P.top _ P.xg _ P.y1
  have right := P.top _ P.x1 _ P.yg
  rw [at_one,atG,H.matrix] at left right
  have a : 1 < ‖H.l‖ := by linarith [H.big]
  constructor
  · intro h
    have e : wedge p (act (diag H.l H.μ) q) = H.l*wedge p q := by
      simp only [act,diag,wedge,h]; ring
    rw [e] at right
    exact noExpansion a P.nz right
  · intro h
    have e : wedge (act (diag H.l H.μ) p) q = H.l*wedge p q := by
      simp only [act,diag,wedge,h]; ring
    rw [e] at left
    exact noExpansion a P.nz left

def Rays (t u : ℂ) : Prop := ∃ X Y, Peak M X Y H.a (1,t) (u,1)
lemma makeRays (P : Peak M X Y H.a p q) : Rays H (p.2/p.1) (q.1/q.2) := by
  have a := (H.coords P).1
  have b := (H.coords P.swap).2
  have h := P.rescale (inv_ne_zero a) (inv_ne_zero b)
  rw [show scale p.1⁻¹ p = (1,p.2/p.1) by simp [scale,a,div_eq_mul_inv,mul_comm],
      show scale q.2⁻¹ q = (q.1/q.2,1) by simp [scale,b,div_eq_mul_inv,mul_comm]] at h
  exact ⟨_,_,h⟩

lemma firstRays (bad : ¬UniqueProds Γ) : ∃ t u, Rays H t u ∧ ‖t*u‖ ≤ 1 := by
  obtain ⟨X,Y,g,p,q,P,hs⟩ := normalize M bad
  obtain ⟨e⟩ := H.partner g hs
  obtain ⟨A,B,Q⟩ := makeRays H (P.transfer e)
  generalize (e.R p).2 / (e.R p).1 = t at Q
  generalize (e.R q).1 / (e.R q).2 = u at Q
  by_cases h : ‖t*u‖ ≤ 1
  · exact ⟨t,u,⟨_,_,Q⟩,h⟩
  refine ⟨_,_,makeRays H Q.swap,?_⟩
  change ‖(1/u)*(1/t)‖ ≤ 1
  rw [one_div,one_div,←mul_inv_rev,norm_inv]
  exact inv_le_one_of_one_le₀ (le_of_not_ge h)

def Region (t u : ℂ) : Prop :=
  649/1000 ≤ ‖t‖ ∧ ‖t‖ ≤ 1 ∧ 3/10 ≤ ‖u‖ ∧ ‖u‖ ≤ 1541/1000 ∧ ‖t*u‖ ≤ 1

lemma restrict (t u : ℂ) (h : Rays H t u) (hl : 1 ≤ ‖H.l‖*‖t‖)
    (ht : ‖t‖ ≤ 1) (htu : ‖t*u‖ ≤ 1) : Region t u := by
  obtain ⟨X,Y,P⟩ := h
  have z := H.big
  have v := H.small
  have ht' : 649/1000 ≤ ‖t‖ := by nlinarith [norm_nonneg t]
  have hu' : ‖u‖ ≤ 1541/1000 := by
    rw [norm_mul] at htu
    nlinarith [mul_le_mul_of_nonneg_left htu (norm_nonneg H.l),
      mul_le_mul_of_nonneg_right hl (norm_nonneg u)]
  refine ⟨ht',ht,?_,hu',htu⟩
  have c := P.top _ P.xg _ P.y1
  rw [at_one,atG,H.matrix] at c
  have e : H.l = wedge (act (diag H.l H.μ) (1,t)) (u,1) + H.μ*(t*u) := by
    dsimp [wedge,act,diag]; ring
  have k := norm_add_le (wedge (act (diag H.l H.μ) (1,t)) (u,1)) (H.μ*(t*u))
  rw [←e,norm_mul] at k
  have r : ‖wedge (1,t) (u,1)‖ ≤ 1+‖t*u‖ := by
    simpa [wedge] using norm_sub_le (1:ℂ) (t*u)
  have hμ : ‖H.μ‖ ≤ 7/10 := by
    have h := congrArg norm H.inv
    rw [norm_mul,norm_one] at h
    nlinarith [norm_nonneg H.μ]
  have lo := mul_le_mul_of_nonneg_right hμ (norm_nonneg (t*u))
  have hi : ‖t*u‖ ≤ ‖u‖ := by
    rw [norm_mul]; simpa using mul_le_mul_of_nonneg_right ht (norm_nonneg u)
  linarith

theorem compact (bad : ¬UniqueProds Γ) : ∃ t u, Rays H t u ∧ Region t u := by
  obtain ⟨t,u,⟨X,Y,P⟩,htu⟩ := firstRays H bad
  have hp := norm_pos_iff.mpr (show t ≠ 0 from (H.coords P).2)
  have hL : 1 < ‖H.l‖ := by linarith [H.big]
  obtain ⟨k,low,high⟩ := exists_mem_Ico_zpow (inv_pos.mpr hp) hL
  obtain ⟨e,d,hd,h⟩ := H.powers k
  have a : 0 < ‖d‖ := by rw [hd]; exact zpow_pos (by linarith) _
  have h' := makeRays H (P.transfer e)
  rw [h,h] at h'
  simp only [mul_one,div_one] at h'
  refine ⟨d*t,u/d,h',restrict H _ _ h' ?_ ?_ ?_⟩
  · rw [norm_mul,hd]
    rw [zpow_add₀ (by linarith : ‖H.l‖ ≠ 0),zpow_one] at high
    have key := (inv_lt_iff_one_lt_mul₀ hp).mp high
    linarith
  · rw [norm_mul,hd]
    simpa [ne_of_gt hp] using mul_le_mul_of_nonneg_right low hp.le
  · rw [show d*t*(u/d) = t*u by field_simp [norm_pos_iff.mp a]]
    exact htu

end Boundary
