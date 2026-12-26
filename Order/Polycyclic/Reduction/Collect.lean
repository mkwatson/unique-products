module
public import Order.Polycyclic.Reduction.Cost

/-! Collection with error control. The same product lemma accounts for
ordinary collection and for the rectangle of brackets in [x^m,y^n]. -/
@[expose] public section
namespace Poly.Words
open Set Real
open scoped commutatorElement
variable {G : Type} [Group G] {S E : Set G} {i j k m n : ℕ} {a x y : G} {t u v : ℝ}

theorem Cost.pow (h : Cost S t k E a u) (m : ℕ) : Cost S t k E (a^m) (m*u) := by
  induction m with
  | zero => simp; exact .one
  | succ m ih =>
    rw [pow_succ,Nat.cast_succ,add_one_mul]
    exact ih.mul h

theorem Cost.strict (h : Cost S t (k+1) univ a u) : Cost S t k E a u := by
  induction h with
  | one => exact .one
  | letter p le _ => exact .letter p (by omega) (by omega)
  | mul _ _ l r => exact l.mul r
  | inc _ le ih => exact ih.inc le

def Col (S : Set G) (t : ℝ) (k : ℕ) (E : Set G) (a x : G) (m : ℕ) (u : ℝ) : Prop :=
  (m:ℝ)*t^k ≤ u ∧ ∃ e, Cost S t k E e (exp u * u) ∧ x = e * a^m

theorem Col.one (a : G) : Col S t k E a 1 0 0 :=
  ⟨by simp,1,by rw [mul_zero]; exact .one,by simp⟩

theorem Col.inc (p : Col S t k E a x m u) (pt : 0 ≤ t) (le : u ≤ v) :
    Col S t k E a x m v := by
  obtain ⟨hm,e,he,rfl⟩ := p
  exact ⟨hm.trans le,e,he.inc (mul_le_mul (exp_le_exp.mpr le) le
    (le_trans (by positivity) hm) (exp_pos _).le),rfl⟩

theorem Col.mul (p : Col S t k E a x m u) (q : Col S t k E a y n v)
    (pt : 0 ≤ t) (ha : Atom S k a) : Col S t k E a (x*y) (m+n) (u+v) := by
  obtain ⟨hm,e,he,rfl⟩ := p
  obtain ⟨hn,f,hf,rfl⟩ := q
  have pv : 0 ≤ v := le_trans (by positivity) hn
  refine ⟨by rw [Nat.cast_add,add_mul]; exact add_le_add hm hn,
    e*(a^m*f*(a^m)⁻¹), (he.mul ((((atom ha).pow m).inc hm).conj pt hf)).inc ?_,
    by rw [pow_add]; group⟩
  rw [mul_add (exp (u+v)),exp_add,← mul_assoc (exp u) (exp v) v]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (exp_pos _).le
    (one_le_exp pv)) (le_trans (by positivity) hm)) le_rfl

theorem collect (pt : 0 ≤ t) (ha : Atom S k a)
    (p : Cost S t k (insert a E) x u) : ∃ m, Col S t k E a x m u := by
  induction p with
  | one => exact ⟨0,.one a⟩
  | @letter i x h le ok =>
    by_cases e : i = k ∧ x = a
    · obtain ⟨rfl,rfl⟩ := e
      exact ⟨1,by simp,1,Cost.one.inc (by positivity),by simp⟩
    have hx : Cost S t k E x (t^i) := .letter h le fun eq =>
      (ok eq).resolve_left fun m => e ⟨eq,m⟩
    exact ⟨0,by simpa using pow_nonneg pt i,x,hx.inc
      (le_mul_of_one_le_left (pow_nonneg pt i) (one_le_exp (pow_nonneg pt i))),by simp⟩
  | mul _ _ l r =>
    obtain ⟨m,hm⟩ := l
    obtain ⟨n,hn⟩ := r
    exact ⟨_,hm.mul hn pt ha⟩
  | inc _ le ih =>
    obtain ⟨m,hm⟩ := ih
    exact ⟨m,hm.inc pt le⟩

theorem col_conjugate (pt : 0 ≤ t) (ha : Atom S k a) (p : W S t 1 x u) :
    Col S t k ∅ a (x*a*x⁻¹) 1 (1 * (exp u*t^k)) := by
  have one := one_le_exp (p.nonneg pt)
  have bound := le_mul_of_one_le_left (pow_nonneg pt k) one
  have comm : Cost S t k ∅ ⁅x,a⁆ ((exp u-1)*t^k) := by
    have e := comm_letter pt p ha
    rw [add_comm] at e
    exact e.strict
  rw [one_mul]
  exact ⟨by simpa using bound,⁅x,a⁆,comm.inc
    ((mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (pow_nonneg pt k)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_exp (by positivity)))),
    by simp [commutatorElement_def]⟩

theorem rectangle (pt : 0 ≤ t) (hx : Atom S i x) (hy : Atom S j y) {R : ℝ}
    (p : W S t 1 a u) (le : u + (m:ℝ)*t^i + (n:ℝ)*t^j ≤ R) :
    Col S t (i+j) ∅ ⁅x,y⁆ (a * ⁅x^m,y^n⁆ * a⁻¹) (m*n)
      ((m*n:ℕ) * (exp R*t^(i+j))) := by
  have xp := (atom (t := t) hx).down hx.pos
  have yp := (atom (t := t) hy).down hy.pos
  have base (a : G) (u : ℝ) (p : W S t 1 a u) (h : u + (n:ℝ)*t^j ≤ R) :
      Col S t (i+j) ∅ ⁅x,y⁆ (a * ⁅x,y^n⁆ * a⁻¹) n ((n:ℝ) * (exp R*t^(i+j))) := by
    clear le
    induction n generalizing a u with
    | zero => simp [commutatorElement_def]; exact .one _
    | succ n ih =>
      rw [Nat.cast_succ,add_one_mul] at h ⊢
      have c := col_conjugate pt (hx.br hy) (p.inc (show u ≤ R by
        have : 0 ≤ (n:ℝ)*t^j := by positivity
        linarith [pow_nonneg pt j]))
      have d := ih _ _ (p.mul yp) (by linarith)
      rw [pow_succ',commutatorElement_mul_right_eq_mul_conj,
        show a * (⁅x,y⁆ * y * ⁅x,y^n⁆ * y⁻¹) * a⁻¹ =
          (a*⁅x,y⁆*a⁻¹) * (a*y*⁅x,y^n⁆*(a*y)⁻¹) by group]
      simpa only [one_mul,add_comm] using c.mul d pt (hx.br hy)
  induction m generalizing a u with
  | zero => simp [commutatorElement_def]; exact .one _
  | succ m ih =>
    rw [Nat.cast_succ,add_one_mul] at le
    have c := base a u p (by
      have : 0 ≤ (m:ℝ)*t^i := by positivity
      linarith [pow_nonneg pt i])
    have d := ih (p.mul xp) (by linarith)
    rw [pow_succ',commutatorElement_mul_left_eq_conj_mul,
      show a * (x * ⁅x^m,y^n⁆ * x⁻¹ * ⁅x,y^n⁆) * a⁻¹ =
        (a*x*⁅x^m,y^n⁆*(a*x)⁻¹) * (a*⁅x,y^n⁆*a⁻¹) by group,
      Nat.succ_mul,Nat.cast_add,add_mul]
    exact d.mul c pt (hx.br hy)

end Poly.Words
