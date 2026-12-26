module
public import Order.Polycyclic.Reduction.Collect

/-! Uniform estimates indexed by an arbitrary type. The filtration is on
families of elements with bounded cost. Congruences are relative to that
filtration, so all error bounds are uniform in the scale. -/
@[expose] public section
namespace Poly.Words
open Real Set
open scoped commutatorElement
variable {G I : Type} [Group G] {S : Set G} {i j k : ℕ} {s : I → ℕ}
    {x y z : I → G} {L : GroupNorm G}

noncomputable def rate (s : I → ℕ) (a : I) : ℝ := (s a : ℝ)⁻¹
theorem rate_nn (s : I → ℕ) (a : I) : 0 ≤ rate s a := by unfold rate; positivity

def Level (S : Set G) (s : I → ℕ) (k : ℕ) (x : I → G) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ a, W S (rate s a) k (x a) C

def Cheap (L : GroupNorm G) (s : I → ℕ) (x : I → G) : Prop :=
  ∃ C : ℝ, ∀ a, L (x a) * rate s a ≤ C

theorem Level.one : Level S s k 1 := ⟨0,le_rfl,fun _ => .one⟩
theorem Level.down (hx : Level S s k x) (le : i ≤ k) : Level S s i x := by
  obtain ⟨C,p,h⟩ := hx
  exact ⟨C,p,fun a => (h a).down le⟩

theorem Level.mul (hx : Level S s k x) (hy : Level S s k y) : Level S s k (x*y) := by
  obtain ⟨C,p,h⟩ := hx
  obtain ⟨D,q,g⟩ := hy
  exact ⟨C+D,add_nonneg p q,fun a => (h a).mul (g a)⟩

theorem Level.inv (hx : Level S s k x) : Level S s k x⁻¹ := by
  obtain ⟨C,p,h⟩ := hx
  exact ⟨C,p,fun a => (h a).inv⟩

theorem Level.conj (hx : Level S s i x) (hy : Level S s j y) : Level S s j (x*y*x⁻¹) := by
  obtain ⟨C,p,h⟩ := hx
  obtain ⟨D,q,g⟩ := hy
  exact ⟨_,mul_nonneg (exp_pos C).le q,fun a => (h a).conj (rate_nn _ _) (g a)⟩

theorem Level.comm (hx : Level S s i x) (hy : Level S s j y) : Level S s (i+j) ⁅x,y⁆ := by
  obtain ⟨C,p,h⟩ := hx
  obtain ⟨D,q,g⟩ := hy
  exact ⟨_,mul_nonneg (expn p) (expn q),fun a => (h a).comm (rate_nn _ _) (g a)⟩

theorem Level.chain (hx : Level S s k (x*y⁻¹)) (hy : Level S s k (y*z⁻¹)) :
    Level S s k (x*z⁻¹) := by
  simpa [mul_assoc] using hx.mul hy

theorem Level.left_comm (hx : Level S s (i+1) (x*y⁻¹)) (hy : Level S s i y)
    (hz : Level S s j z) : Level S s (i+j+1) (⁅x,z⁆ * ⁅y,z⁆⁻¹) := by
  have e : x*y⁻¹*y = x := inv_mul_cancel_right _ _
  have key := ((hx.comm (hy.comm hz)).down (show i+j+1 ≤ i+1+(i+j) by omega)).mul
    ((hy.comm hz).conj ((hx.comm hz).down (by omega)))
  rw [← e,commutatorElement_mul_left_eq_conj_mul]
  convert key using 1
  rw [commutatorElement_def (x*y⁻¹) ⁅y,z⁆]
  group

theorem Level.right_comm (hx : Level S s i x) (hy : Level S s (j+1) (y*z⁻¹))
    (hz : Level S s j z) : Level S s (i+j+1) (⁅x,y⁆ * ⁅x,z⁆⁻¹) := by
  have key := ((hx.comm hy).down (show i+j+1 ≤ i+(j+1) by omega)).mul
    ((hy.comm (hx.comm hz)).down (by omega))
  rw [← inv_mul_cancel_right y z,commutatorElement_mul_right_eq_mul_conj]
  convert key using 1
  rw [commutatorElement_def (y*z⁻¹) ⁅x,z⁆]
  group

theorem Cheap.one : Cheap L s 1 := ⟨0,by simp⟩
theorem Cheap.mul (hx : Cheap L s x) (hy : Cheap L s y) : Cheap L s (x*y) := by
  obtain ⟨C,h⟩ := hx
  obtain ⟨D,g⟩ := hy
  refine ⟨C+D,fun a => ?_⟩
  apply (mul_le_mul_of_nonneg_right (map_mul_le_add L (x a) (y a)) (rate_nn s a)).trans
  rw [add_mul]
  exact add_le_add (h a) (g a)

theorem Cheap.inv (hx : Cheap L s x) : Cheap L s x⁻¹ := by
  obtain ⟨C,h⟩ := hx
  exact ⟨C,by simpa⟩

theorem Cheap.comm (hx : Cheap L s x) (hy : Cheap L s y) : Cheap L s ⁅x,y⁆ :=
  ((hx.mul hy).mul hx.inv).mul hy.inv

def Realized (S : Set G) (s : I → ℕ) (L : GroupNorm G) (k : ℕ) (x : I → G) :=
  Level S s k x ∧ ∃ y, Cheap L s y ∧ Level S s (k+1) (x * y⁻¹)

theorem Realized.rep (h : Realized S s L k x) :
    ∃ y, Cheap L s y ∧ Level S s k y ∧ Level S s (k+1) (x * y⁻¹) := by
  obtain ⟨hx,y,cy,e⟩ := h
  exact ⟨y,cy,by simpa [mul_assoc] using (e.inv.down (Nat.le_succ k)).mul hx,e⟩

theorem Realized.mul (hx : Realized S s L k x) (hy : Realized S s L k y) :
    Realized S s L k (x*y) := by
  obtain ⟨u,cu,_,eu⟩ := hx.rep
  obtain ⟨v,cv,_,ev⟩ := hy.rep
  refine ⟨hx.1.mul hy.1,u*v,cu.mul cv,?_⟩
  convert (hx.1.conj ev).mul eu using 1
  group

theorem Realized.comm (hx : Realized S s L i x) (hy : Realized S s L j y) :
    Realized S s L (i+j) ⁅x,y⁆ := by
  obtain ⟨u,cu,fu,eu⟩ := hx.rep
  obtain ⟨v,cv,fv,ev⟩ := hy.rep
  exact ⟨hx.1.comm hy.1,⁅u,v⁆,cu.comm cv,
    (eu.left_comm fu hy.1).chain (fu.right_comm ev fv)⟩

theorem Realized.replace (h : Realized S s L k x) (fy : Level S s k y)
    (e : Level S s (k+1) (x*y⁻¹)) : Realized S s L k y := by
  obtain ⟨_,z,cz,ez⟩ := h
  exact ⟨fy,z,cz, Level.chain (y := x) (by simpa using e.inv) ez⟩

end Poly.Words
