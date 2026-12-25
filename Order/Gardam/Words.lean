module

public import Order.Gardam.Example
public import Order.Gardam.GroupRing

/-! Canonical lifts at every signed distance in the trace-six example. -/

@[expose] public section

noncomputable section
namespace Sol
open Cuts

def side (r : Bool) := if r then s else t
def rot : ℕ → Bool → L ≃+ L
  | 0, _ => AddEquiv.refl L
  | n+1,r => (rot n (!r)).trans (side r).σ

theorem rot_succ (n : ℕ) (r : Bool) (v : L) :
    rot (n+1) r v = (side r).σ (rot n (!r) v) := rfl

def start : L := (2,1)

theorem cone (n : ℕ) :
    let v := rot (n+1) true start
    let w := rot (n+1) false start
    0 < v.1 ∧ v.2 < 0 ∧ 0 < w.1 ∧ w.1 < w.2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    dsimp only at ih ⊢
    rw [rot_succ (n+1) true,rot_succ (n+1) false]
    change 0 < (B (rot n true start)).1 ∧ -(B (rot n true start)).2 < 0 ∧
      0 < (B (rot (n+1) true start)).1 ∧
      (B (rot (n+1) true start)).1 < (B (rot (n+1) true start)).2
    change 0 < (rot (n+1) false start).1 ∧ -(rot (n+1) false start).2 < 0 ∧ _
    simp only [B]
    omega

theorem turn_inj {n m : ℕ} {r q : Bool}
    (h : rot n r start = rot m q start) : endpt r n = endpt q m := by
  have base (i : ℕ) (p : Bool) : rot (i+1) p start ≠ start := by
    intro e
    have h' := cone i
    cases p <;> rw [e] at h' <;> simp [start] at h'
  induction n generalizing m r q with
  | zero =>
    cases m with
    | zero => simp [endpt]
    | succ m => exact (base m q h.symm).elim
  | succ n ih =>
    cases m with
    | zero => exact (base n r h).elim
    | succ m =>
      have eq : r = q := by
        have e := cone n
        have f := cone m
        cases r <;> cases q <;> first | rfl | (rw [h] at e; omega)
      subst q
      rw [rot_succ,rot_succ] at h
      have he := ih ((side r).σ.injective h)
      cases r <;> simp [endpt,sign] at he ⊢ <;> omega

theorem indices (i : ℤ) : endpt (decide (0<i)) i.natAbs = i := by
  by_cases h : 0 < i
  · simp [endpt,sign,h,abs_of_pos h]
  simp [endpt,sign,h,abs_of_nonpos (not_lt.mp h)]

theorem closer (r : Bool) (n : ℕ) :
    sign r - endpt (!r) n = endpt r (n+1) := by
  cases r <;> simp [sign,endpt] <;> omega

theorem add_prod (r : Bool) (n : ℕ) (j : ℤ) :
    prod (endpt r (n+1)) j = sign r - prod (endpt (!r) n) j := by
  cases r <;> simp [sign,endpt,prod] <;> split_ifs <;> omega

def turn (i : ℤ) := rot i.natAbs (decide (0<i))

theorem end_abs (r : Bool) (n : ℕ) : (endpt r n).natAbs = n := by
  cases r <;> simp only [endpt,sign] <;> simp

theorem end_dir (r : Bool) (n : ℕ) : decide (0 < endpt r (n+1)) = r := by
  cases r <;> simp [endpt,sign]

theorem turn_end (r : Bool) (n : ℕ) : turn (endpt r n) = rot n r := by
  cases n with
  | zero => simp [endpt,turn,rot]
  | succ n =>
    rw [turn,end_abs,end_dir]

theorem turn_injective {i j : ℤ} (h : turn i start = turn j start) : i = j :=
  (indices i).symm.trans ((turn_inj h).trans (indices j))

namespace Model
variable {G : Type*} [Group G] (M : Model G)

def gen (r : Bool) := if r then M.a else M.b

theorem gen_act (r : Bool) (v : L) :
    M.gen r * M.F.f v = M.F.f ((side r).σ v) * M.gen r := by
  cases r
  · exact M.actB v
  exact M.actA v

theorem square (r : Bool) : M.gen r * M.gen r = M.F.f (side r).y := by
  cases r
  · exact M.bb
  exact M.aa

def word : ℕ → Bool → G
  | 0,_ => 1
  | n+1,r => M.gen r * word n (!r)

def lift (i : ℤ) := M.word i.natAbs (decide (0<i))

theorem lift_end (r : Bool) (n : ℕ) : M.lift (endpt r n) = M.word n r := by
  cases n with
  | zero => simp [endpt,lift,word]
  | succ n => rw [lift,end_abs,end_dir]

theorem lift_zero : M.lift 0 = 1 := rfl

theorem act_word (n : ℕ) (r : Bool) (v : L) :
    M.word n r * M.F.f v = M.F.f (rot n r v) * M.word n r := by
  induction n generalizing r with
  | zero => simp [word,rot]
  | succ n ih => rw [word,mul_assoc,ih,←mul_assoc,M.gen_act,mul_assoc,rot_succ]

theorem act_lift (i : ℤ) (v : L) :
    M.lift i * M.F.f v = M.F.f (turn i v) * M.lift i := M.act_word ..

theorem letter (r : Bool) : M.lift (sign r) = M.gen r := by
  rw [show sign r = endpt r 1 by simp [endpt],M.lift_end,word,word,mul_one]

theorem reduced (r : Bool) (i : ℤ) (hi : sign r*i ≤ 0) :
    M.gen r * M.lift i = M.lift (sign r-i) := by
  have e : i = endpt (!r) i.natAbs := by
    cases r
    · simp [sign] at hi
      simp [sign,endpt,abs_of_nonneg hi]
    simp [sign] at hi
    simp [sign,endpt,abs_of_nonpos hi]
  conv_lhs => rhs; rw [e]
  conv_rhs => rw [e]
  rw [closer,M.lift_end,M.lift_end,word]

theorem append (r : Bool) (i : ℤ) :
    ∃ v, M.gen r * M.lift i = M.F.f v * M.lift (sign r-i) := by
  by_cases h : sign r * i ≤ 0
  · exact ⟨0,by rw [M.F.zero,one_mul,M.reduced _ _ h]⟩
  have l : sign r*(sign r-i) ≤ 0 := by cases r <;> simp [sign] at h ⊢ <;> omega
  have e := M.reduced _ _ l
  rw [sub_sub_cancel] at e
  exact ⟨_,by rw [←e,←mul_assoc,M.square]⟩

theorem prod_word (n : ℕ) (r : Bool) (j : ℤ) :
    ∃ v, M.word n r * M.lift j = M.F.f v * M.lift (prod (endpt r n) j) := by
  induction n generalizing r with
  | zero => exact ⟨0,by simp [word,M.F.zero,endpt,prod]⟩
  | succ n ih =>
    obtain ⟨v,e⟩ := ih (!r)
    obtain ⟨w,h⟩ := M.append r (prod (endpt (!r) n) j)
    refine ⟨(side r).σ v+w,?_⟩
    rw [word,mul_assoc,e,←mul_assoc,M.gen_act,mul_assoc,h,←mul_assoc,←M.F.plus,add_prod]

theorem product (i j : ℤ) : ∃ v,
    M.lift i * M.lift j = M.F.f v * M.lift (prod i j) := by
  have h := M.prod_word i.natAbs (decide (0<i)) j
  rw [indices] at h
  exact h

def code (v : L × ℤ) := M.F.f v.1 * M.lift v.2

theorem injective : Function.Injective M.code := by
  have e (v : L × ℤ) (x : L) : M.code v * M.F.f x = M.F.f (turn v.2 x) * M.code v := by
    rw [code,mul_assoc,M.act_lift,←mul_assoc,(M.comm _ _).eq,mul_assoc]
  rintro ⟨x,i⟩ ⟨y,j⟩ eq
  have h := e (x,i) start
  rw [eq,e] at h
  have s : j = i := turn_injective (M.inj (mul_right_cancel h))
  subst j
  exact Prod.ext (M.inj (mul_right_cancel eq)) rfl

def coordinates (cover : Function.Surjective M.code) : Coordinates G where
  axis := side
  tr := { toFun := fun x => M.F.f x.toAdd
          map_one' := M.F.zero
          map_mul' := fun x y => M.F.plus _ _ }
  lift := M.lift
  zero := M.lift_zero
  pos := Equiv.ofBijective _ ⟨M.injective,cover⟩
  repr := fun _ _ => rfl
  action := turn
  act := M.act_lift
  coc := fun i j => (M.product i j).choose
  mul := fun i j => (M.product i j).choose_spec
  letter := by
    intro r
    rw [show sign r = endpt r 1 by simp [endpt],turn_end]
    rfl
  sq := by
    intro r
    rw [M.letter]
    exact M.square _
  reduced := by intro r i hi; rw [M.letter,M.reduced _ _ hi]

end Model
end Sol
