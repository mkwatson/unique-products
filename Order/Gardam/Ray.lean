module

public import Order.Gardam.Turn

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
variable (T : Bool → Turn R V) (u : V) (r : Bool) (n m : ℕ)

def ray (r : Bool) : ℕ → List V
  | 0 => []
  | n+1 => u :: (ray (!r) n).map (T r).a
def branch := (ray T u (!r) n).map (T r).a
def tip (r : Bool) : ℕ → V
  | 0 => u
  | n+1 => (T r).a (tip (!r) n)
omit [IsDomain R] [UniqueFactorizationMonoid R] in
theorem snoc : ray T u r (n+1) = ray T u r n ++ [tip T u r n] := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => rw [ray,ih,List.map_append,List.map_singleton,ray,tip,List.cons_append]

omit [UniqueFactorizationMonoid R] in
theorem turn2 (A : List V) (l : F) :
    kill l ((A.map (T r).a).map (T r).a) ↔ kill l A := by
  have y := (T r).yunit.ne_zero
  simp [kill,(T r).sq,y]

def front := d (R:=R) (tip T u r n) (ray T u r n ++ branch T u (!r) m)
theorem advance :
    front T u r (n+1) m = act (T r).σ (front T u (!r) n (m+1)) := by
  unfold front
  rw [tip,←(T r).shift,List.map_append]
  apply dcongr
  intro l
  simp only [branch,Bool.not_not,turn2,ray,kappend,kcons]
  tauto

def h := d (R:=R) u (branch T u r n)
theorem mono : Monotone (h T u r) := by
  apply monotone_nat_of_le_succ
  intro i
  unfold h branch
  rw [snoc,List.map_append]
  exact reduce fun _ l => (kappend.mp l).1

def Bounded := ∀ r, ∃ b : D, b ≠ 0 ∧ ∀ i, h T u r i ∣ b

theorem endStable (p : Bounded T u) :
    ∃ N, ∀ r n m, N ≤ n → front T u r n m = front T u r n 0 := by
  have base (q : Bool) : ∃ N, ∀ i ≥ N, h T u q i = h T u q N := by
    obtain ⟨b,bn,e⟩ := p q
    exact stable _ (mono T u q) bn e
  obtain ⟨a,ha⟩ := base false
  obtain ⟨b,hb⟩ := base true
  have fix (q : Bool) (i j : ℕ) (l : max a b ≤ j) :
      front T u q i j = front T u q i (max a b) := by
    suffices ∀ z w, max a b ≤ z → max a b ≤ w →
        front T u q i z = front T u q i w from this j _ l le_rfl
    induction i generalizing q with
    | zero =>
      intro z w f g
      change h T u (!q) z = h T u (!q) w
      cases q
      · exact (hb z (by omega)).trans (hb w (by omega)).symm
      exact (ha z (by omega)).trans (ha w (by omega)).symm
    | succ i ih =>
      intro z w f g
      rw [advance,advance,ih (!q) (z+1) (w+1) (by omega) (by omega)]
  refine ⟨max a b,fun q i j l => ?_⟩
  suffices ∀ z w, max a b ≤ i+z → max a b ≤ i+w →
        front T u q i z = front T u q i w from this j 0 (by omega) (by omega)
  clear l
  induction i generalizing q with
  | zero =>
    intro z w f g
    exact (fix q 0 z (by omega)).trans (fix q 0 w (by omega)).symm
  | succ i ih =>
    intro z w f g
    rw [advance,advance]
    exact congrArg _ (ih (!q) (z+1) (w+1) (by omega) (by omega))

theorem fne (p : Bounded T u) : front T u r n m ≠ 0 := by
  induction n generalizing r m with
  | zero =>
    obtain ⟨b,bn,e⟩ := p (!r)
    exact ne_zero_of_dvd_ne_zero bn (e m)
  | succ n ih =>
    rw [advance]
    exact (T r).nz (ih _ _)

theorem full (p : Bounded T u) :
    vol (R:=R) (ray T u r n ++ branch T u (!r) m) ≠ 0 := by
  have aux (q : Bool) (i : ℕ) : vol (R:=R) (ray T u q i) ≠ 0 := by
    induction i generalizing q with
    | zero => exact one_ne_zero
    | succ i ih =>
      obtain ⟨b,bn,e⟩ := p q
      rw [ray,vol,(T q).vshift]
      exact mul_ne_zero (ne_zero_of_dvd_ne_zero bn (e i)) ((T q).nz (ih _))
  induction n with
  | zero =>
    rw [ray,List.nil_append,branch,(T (!r)).vshift]
    exact (T (!r)).nz (aux _ _)
  | succ n ih =>
    rw [snoc,List.append_assoc,List.singleton_append,perm List.perm_middle,vol]
    exact mul_ne_zero (fne T u r n m p) ih

end Cuts.Index
