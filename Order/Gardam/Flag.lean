module

public import Order.Gardam.Content

/-! Gcd of a column modulo a list of earlier columns, using integral linear forms. -/

@[expose] public section

noncomputable section
namespace Cuts.Index
open Associates
local notation "mk" => Associates.mk
variable {R V : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [AddCommGroup V] [Module R V]
local notation "D" => Associates R
local notation "F" => V →ₗ[R] R
variable {A B C : List V} {v w : V}

def kill (l : F) (A : List V) := ∀ x ∈ A, l x = 0
omit [IsDomain R] [UniqueFactorizationMonoid R] in
@[simp] theorem kcons {l : F} : kill l (v::A) ↔ l v = 0 ∧ kill l A := by
  simp [kill]
omit [IsDomain R] [UniqueFactorizationMonoid R] in
@[simp] theorem kappend {l : F} : kill l (A++B) ↔ kill l A ∧ kill l B := by
  simp [kill,or_imp,forall_and]
def val (v : V) (A : List V) (l : {l : F // kill l A}) := l.1 v
def d (v : V) (A : List V) : D := mk (Classical.choose (finite_content (val (R:=R) v A)))

theorem test {t q : R} :
    mk q ≤ mk t * d v A ↔ ∀ l : F, kill l A → q ∣ t * l v := by
  unfold d
  rw [mk_mul_mk,mk_le_mk_iff_dvd,Classical.choose_spec (finite_content (val v A))]
  exact ⟨fun h l z => h ⟨l,z⟩,fun h l => h l.1 l.2⟩

theorem test1 {q : D} :
    q ≤ d v A ↔ ∀ l : F, kill l A → q ≤ mk (l v) := by
  obtain ⟨a,rfl⟩ := mk_surjective q
  simpa only [mk_one,one_mul,mk_le_mk_iff_dvd] using
    (test (t:=(1:R)) (q:=a) (A:=A) (v:=v))

theorem reduce (e : ∀ l : F, kill l B → kill l A) : d (R:=R) v A ≤ d v B :=
  test1.mpr fun l z => test1.mp le_rfl l (e l z)

theorem dcongr (e : ∀ l : F, kill l B ↔ kill l A) : d (R:=R) v A = d v B :=
  le_antisymm (reduce fun l => (e l).mp) (reduce fun l => (e l).mpr)

def det (l m : F) (v w : V) := l v*m w - m v*l w
theorem det_dvd (l m : F) (hl : kill l A) (hm : kill m A) :
    d v A * d w (v::A) ≤ mk (det l m v w) := by
  obtain ⟨a,ha⟩ := mk_surjective (d (R:=R) v A)
  obtain ⟨x,hx⟩ := mk_le_mk_iff_dvd.mp (ha.le.trans (test1.mp le_rfl l hl))
  obtain ⟨y,hy⟩ := mk_le_mk_iff_dvd.mp (ha.le.trans (test1.mp le_rfl m hm))
  let p := x • m - y • l
  have hp : kill p (v::A) := by
    rw [kcons]
    constructor
    · simp [p,hx,hy]; ring
    intro z hz
    simp [p,hl z hz,hm z hz]
  have e : det l m v w = a * p w := by simp [det,p,hx,hy]; ring
  rw [e,←mk_mul_mk,ha]
  exact mul_dvd_mul (dvd_refl _) (test1.mp le_rfl p hp)

theorem det_test {z : D} {t : R}
    (h : ∀ l m : F, kill l A → kill m A → z ≤ mk (t * det l m v w)) :
    z ≤ mk t * (d v A * d w (v::A)) := by
  obtain ⟨a,rfl⟩ := mk_surjective z
  obtain ⟨b,hb⟩ := mk_surjective (d (R:=R) w (v::A))
  rw [←hb,mul_comm _ (mk b),←mul_assoc,mk_mul_mk,test]
  intro l hl
  rw [mul_right_comm,←mk_le_mk_iff_dvd,←mk_mul_mk,hb,test]
  intro m hm
  have e := h l m hl (kcons.mp hm).2
  rw [mk_le_mk_iff_dvd,det,(kcons.mp hm).1,zero_mul,sub_zero,←mul_assoc] at e
  exact e

theorem exchange : d (R:=R) v A * d w (v::A) = d w A * d v (w::A) := by
  suffices ∀ x y : V, d (R:=R) x A * d y (x::A) ≤ d y A * d x (y::A) from
    le_antisymm (this v w) (this w v)
  intro x y
  rw [←one_mul (d (R:=R) y A * d x (y::A)),←Associates.mk_one]
  apply det_test (t:=(1:R))
  intro l m hl hm
  rw [one_mul,show det l m y x = det m l x y by unfold det; ring]
  exact det_dvd m l hm hl

def vol : List V → D
  | [] => 1
  | x::A => d x A * vol A
theorem perm (p : A.Perm B) : vol (R:=R) A = vol B := by
  induction p with
  | nil => rfl
  | @cons x a b h ih =>
    rw [vol,vol,ih,dcongr (R:=R) (v:=x) (A:=a) (B:=b) (fun l => by simp [kill,h.mem_iff])]
  | swap x y t => rw [vol,vol,vol,vol,←mul_assoc,←mul_assoc,mul_comm (d x _),exchange,
      mul_comm (d y (x::t))]
  | trans _ _ e f => exact e.trans f
end Cuts.Index
