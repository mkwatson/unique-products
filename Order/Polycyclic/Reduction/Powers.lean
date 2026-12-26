module
public import Order.Polycyclic.Reduction.Families

/-! Compress powers modulo the next level, then remove successive levels.
The index type is arbitrary, so the resulting bounds are uniform even
when the group element varies with the scale. -/
@[expose] public section
namespace Poly.Words
open Set Real
open scoped commutatorElement
variable {G I : Type} [Group G] {S : Set G} {i j k : ℕ} {s m n : I → ℕ}
    {x y : G} {L : GroupNorm G}

def Budget (s : I → ℕ) (k : ℕ) (m : I → ℕ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ a, (m a : ℝ) * rate s a ^ k ≤ C

theorem Budget.mono (h : Budget s k n) (le : ∀ a, m a ≤ n a) : Budget s k m := by
  obtain ⟨C,p,b⟩ := h
  exact ⟨C,p,fun a => (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le a))
    (pow_nonneg (rate_nn _ _) _)).trans (b a)⟩

theorem Budget.mul (hm : Budget s i m) (hn : Budget s j n) : Budget s (i+j) (m*n) := by
  obtain ⟨C,p,b⟩ := hm
  obtain ⟨D,q,c⟩ := hn
  refine ⟨C*D,mul_nonneg p q,fun a => ?_⟩
  rw [Pi.mul_apply,Nat.cast_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (b a) (c a) (mul_nonneg (by positivity) (pow_nonneg (rate_nn _ _) _)) p

theorem rate_id (ps : ∀ a, 0 < s a) (a : I) (k : ℕ) :
    ((s a ^ k : ℕ) : ℝ) * rate s a ^ k = 1 := by
  have h : (s a : ℝ) ≠ 0 := by exact_mod_cast (ps a).ne'
  rw [Nat.cast_pow,rate,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ h)]

theorem scale_budget (ps : ∀ a, 0 < s a) (k : ℕ) : Budget s k (fun a => s a ^ k) :=
  ⟨1,zero_le_one,fun a => (rate_id ps a k).le⟩

theorem Budget.div (h : Budget s (i+j) m) (ps : ∀ a, 0 < s a) :
    Budget s i (fun a => m a / s a ^ j) := by
  obtain ⟨C,p,b⟩ := h
  refine ⟨C,p,fun a => ?_⟩
  have le := (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (Nat.div_mul_le_self (m a) (s a ^ j)))
    (pow_nonneg (rate_nn _ _) _)).trans (b a)
  rw [Nat.cast_mul,pow_add,mul_mul_mul_comm,rate_id ps,mul_one] at le
  exact le

def powers (x : G) (m : I → ℕ) (a : I) := x ^ m a

theorem pow_level (hx : Atom S k x) (hm : Budget s k m) : Level S s k (powers x m) := by
  obtain ⟨C,p,b⟩ := hm
  exact ⟨C,p,fun a => ((atom hx).pow (m a)).inc (b a)⟩

theorem power_comm (hx : Atom S i x) (hy : Atom S j y)
    (hm : Budget s i m) (hn : Budget s j n) :
    Level S s (i+j+1) (⁅powers x m,powers y n⁆ * (powers ⁅x,y⁆ (m*n))⁻¹) := by
  obtain ⟨K,pk,key⟩ := hm.mul hn
  obtain ⟨C,p,b⟩ := hm
  obtain ⟨D,q,c⟩ := hn
  let R := C+D
  let A := exp R * K
  have pa : 0 ≤ A := mul_nonneg (exp_pos _).le pk
  refine ⟨exp A * A,mul_nonneg (exp_pos _).le pa,fun a => ?_⟩
  have pt := rate_nn s a
  have h := rectangle (m := m a) (n := n a) (R := R) pt hx hy Cost.one
    (by rw [zero_add]; exact add_le_add (b a) (c a))
  have le : ((m a*n a : ℕ) : ℝ) * (exp R * rate s a ^ (i+j)) ≤ A := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (key a) (exp_pos _).le
  obtain ⟨_,e,he,eq⟩ := h.inc pt le
  have out : (⁅powers x m,powers y n⁆ * (powers ⁅x,y⁆ (m*n))⁻¹) a = e := by
    change ⁅x ^ m a,y ^ n a⁆ * (⁅x,y⁆ ^ (m a * n a))⁻¹ = e
    simpa using (mul_inv_eq_iff_eq_mul.mpr (by simpa using eq) :
      ⁅x ^ m a,y ^ n a⁆ * (⁅x,y⁆ ^ (m a * n a))⁻¹ = e)
  rw [out]
  exact he.promote

theorem generator_power (x : G) (h : Budget s 1 m) : Cheap L s (powers x m) := by
  obtain ⟨C,p,b⟩ := h
  have le (n : ℕ) : L (x^n) ≤ n * L x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,Nat.cast_succ,add_one_mul]
      exact (map_mul_le_add L _ _).trans (add_le_add ih le_rfl)
  refine ⟨L x * C,fun a => ?_⟩
  apply (mul_le_mul_of_nonneg_right (le (m a)) (rate_nn s a)).trans
  rw [mul_comm (m a : ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa using b a) (apply_nonneg L x)

theorem realize_power (ps : ∀ a, 0 < s a) (hx : Atom S k x) (hm : Budget s k m) :
    Realized S s L k (powers x m) := by
  induction hx generalizing m with
  | gen h =>
    exact ⟨pow_level (.gen h) hm,_,generator_power _ hm,
      by rw [mul_inv_cancel]; exact .one⟩
  | neg h =>
    exact ⟨pow_level (.neg h) hm,_,generator_power _ hm,
      by rw [mul_inv_cancel]; exact .one⟩
  | @br i j x y a b l r =>
    have pair (u v : I → ℕ) (hu : Budget s i u) (hv : Budget s j v) :
        Realized S s L (i+j) (powers ⁅x,y⁆ (u*v)) :=
      ((l hu).comm (r hv)).replace (pow_level (a.br b) (hu.mul hv)) (power_comm a b hu hv)
    let d := fun z => s z ^ j
    let q := fun z => m z / d z
    let w := fun z => m z % d z
    have A := pair q d (hm.div ps) (scale_budget ps _)
    have B := pair 1 w ((scale_budget ps i).mono fun z => Nat.one_le_pow _ _ (ps z))
      ((scale_budget ps j).mono fun z => (Nat.mod_lt _ (pow_pos (ps z) _)).le)
    have e : powers ⁅x,y⁆ m = powers ⁅x,y⁆ (q*d) * powers ⁅x,y⁆ (1*w) := by
      funext z
      simp only [powers,Pi.mul_apply,one_mul,← pow_add,q,w,Nat.div_add_mod']
    rw [e]
    exact A.mul B

end Poly.Words
