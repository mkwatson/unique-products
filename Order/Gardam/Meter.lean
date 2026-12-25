module

public import Order.Gardam.Margin

@[expose] public section

noncomputable section
namespace Cuts.Index
open Associates
local notation "mk" => Associates.mk
variable {k V : Type*} [Field k] [AddCommGroup V] [Module (Poly k) V]
local notation "R" => Poly k
local notation "D" => Associates (Poly k)

def w (p : Line) (x : D) := width p (Quot.out x)
theorem wn (p : Line) {x : D} (nx : x ≠ 0) : 0 ≤ w p x :=
  width_nn p (mk_ne_zero.mp (by rw [quot_out]; exact nx))

theorem wm (p : Line) (a : R) (na : a ≠ 0) : w p (mk a) = width p a :=
  width_assoc p (mk_eq_mk_iff_associated.mp (quot_out (mk a))) na

theorem wp (p : Line) {x y : D} (nx : x ≠ 0) (ny : y ≠ 0) :
    w p (x*y) = w p x + w p y := by
  obtain ⟨a,rfl⟩ := mk_surjective x
  obtain ⟨b,rfl⟩ := mk_surjective y
  rw [mk_ne_zero] at nx ny
  rw [mk_mul_mk,wm p _ (mul_ne_zero nx ny),wm p _ nx,wm p _ ny,width_mul p nx ny]

theorem wd (p : Line) {x y : D} (h : x ≤ y) (ny : y ≠ 0) :
    w p x ≤ w p y := by
  apply width_dvd
  · rw [←mk_le_mk_iff_dvd,quot_out,quot_out]
    exact h
  rw [←mk_ne_zero,quot_out]
  exact ny

theorem zeroWidth (p : Line) : w p (1:D) = 0 := by
  rw [←mk_one,wm p _ one_ne_zero,width_unit p isUnit_one]

variable (T : Bool → Turn (Poly k) V) (u : V) (r : Bool) (n : ℕ) (a : Axis)
def Match (t : Turn (Poly k) V) (ax : Axis) :=
  (∀ f, t.σ f = ax.flip f) ∧ t.y = ax.Y k

theorem matched (e : Match (T r) a) {x : D} (nx : x ≠ 0) :
    w a.φ (act (T r).σ x) = w a.φ x := by
  obtain ⟨b,rfl⟩ := mk_surjective x
  rw [mk_ne_zero] at nx
  rw [act_mk,e.1,wm _ _ (a.flip_ne nx),wm _ _ nx,a.width_flip nx]

theorem measured (e : Match (T r) a) (p : Bounded T u) (large : size T u ≤ 2*n) :
    w a.φ (cut T u r) + w a.φ (a0 T u r n) =
      w a.φ (cut T u (!r)) + w a.φ (a1 T u r n) := by
  rw [←wp a.φ (cut_ne T u r p) (n0 T u r n p),eqn T u r n p large,
    wp a.φ (cut_ne T u (!r) p) ((T r).nz (n1 T u r n p large)),
    matched T r a e (n1 T u r n p large)]

theorem gain (e : Match (T r) a) {f g : R} (hg : g ≠ 0)
    (p : Bounded T u) (q : Bounded T (change T u r f g)) :
    2*w a.φ (cut T u (!r)) + width a.φ (a.delta f g) ≤
    w a.φ (cut T u r) + w a.φ (cut T (change T u r f g) r) + 2*width a.φ g := by
  let z := change T u r f g
  let i := size T u + size T z
  have j : size T u ≤ 2*i := by unfold i; omega
  have l : size T z ≤ 2*i := by unfold i; omega
  have he : delta T r f g = a.delta f g := by simp only [delta,off,e.1,e.2,Axis.delta]
  have hd := (a.bound f hg).1
  have nz : delta T r f g ≠ 0 := he ▸ hd
  obtain ⟨x,y⟩ := margins T u r i f g nz
  rw [he] at y
  have c := wd a.φ x (mul_ne_zero (mk_ne_zero.mpr hg) (n1 T u r i p j))
  have d := wd a.φ y (mul_ne_zero (mk_ne_zero.mpr hg) (n1 T z r i q l))
  rw [wp a.φ (mk_ne_zero.mpr hg) (n1 T u r i p j),wm _ _ hg] at c
  rw [wp a.φ (mk_ne_zero.mpr hg) (n1 T z r i q l),
    wp a.φ (mk_ne_zero.mpr hd) (n0 T u r i p),wm _ _ hd,wm _ _ hg] at d
  have v := measured T u r i a e p j
  have b := measured T z r i a e q l
  unfold z at b d
  rw [opposite T u r f g p q nz] at b
  omega

theorem reflect_bound (e : Match (T r) a) (b : Axis) (nz : b.φ a.y ≠ 0) (p : Bounded T u) :
    w a.φ (cut T u r) ≤ w b.φ (cut T u r) := by
  have q := cut_fixed T u r p
  have t := cut_ne T u r p
  generalize cut T u r = x at q t ⊢
  obtain ⟨c,rfl⟩ := mk_surjective x
  rw [mk_ne_zero] at t
  rw [wm _ _ t,wm _ _ t]
  rw [act_mk,e.1] at q
  exact a.compare b.φ nz t (mk_eq_mk_iff_associated.mp q.symm)

end Cuts.Index
