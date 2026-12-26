module
public import Order.Polycyclic.Obstruction
public import Mathlib.Geometry.Group.WordMetric
public import Mathlib.Data.Set.Finite.List

/-! The geodesic and ball laws for an arbitrary finitely generated group.
The only extra metric input is an estimate on tracking errors. -/

@[expose] public section
namespace Poly
open Set
variable {L V ι : Type} [Group L] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

structure WordData (L : Type) [Group L] where
  len : L → ℕ
  gen : Set L
  fg : gen.Finite
  balls : ∀ n, {l | len l ≤ n}.Finite
  tri : ∀ x y, len (x*y) ≤ len x + len y
  geodesic : ∀ l n, n ≤ len l → ∃ W : List L,
    W.length = n ∧ (∀ x ∈ W, x ∈ gen) ∧ len (l * W.prod) + n ≤ len l

noncomputable def words [Finite ι] (P : Group.Generators L ι) : WordData L := by
  let letter (i : ι × Bool) := cond i.2 (P.val i.1) (P.val i.1)⁻¹
  have prod (w : List (ι × Bool)) : (w.map letter).prod = P.wordProd w := by
    induction w with
    | nil => simp
    | cons i w ih => rw [List.map_cons, List.prod_cons, ih, P.wordProd_cons]
  refine ⟨P.wordLength, range letter, finite_range _, ?_, P.wordLength_mul_le, ?_⟩
  · intro n
    refine ((List.finite_length_le (ι × Bool) n).image P.wordProd).subset ?_
    intro a ha
    obtain ⟨w,hw,e⟩ := (P.wordLength_le_iff _).mp ha
    exact ⟨w,hw,e⟩
  intro l n hn
  obtain ⟨w,geo,hw⟩ := P.exists_isGeodesic l⁻¹
  have len := geo.eq
  rw [hw,P.wordLength_inv] at len
  have cut := P.wordProd_append (w.take n) (w.drop n)
  rw [List.take_append_drop,hw] at cut
  refine ⟨(w.take n).map letter, by simp [List.length_take,← len,min_eq_left hn],?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨i,rfl⟩
  have e : l * P.wordProd (w.take n) = (P.wordProd (w.drop n))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [mul_assoc,← cut,mul_inv_cancel]
  rw [prod,e,P.wordLength_inv]
  have small := P.wordLength_wordProd_le (w.drop n)
  rw [List.length_drop] at small
  omega

theorem wordData_exists (L : Type) [Group L] [Group.FG L] : Nonempty (WordData L) := by
  obtain ⟨n,⟨P⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp (inferInstance : Group.FG L)
  exact ⟨words P⟩

omit [InnerProductSpace ℝ V] in
def Short (d : WordData L) (v : L → V) : Prop :=
  ∀ A : Set L, A.Finite → ∀ (R : ℝ), 0 ≤ R → ∀ (b : ℕ), 0 < b →
    ∃ n : ℕ, 0 < n ∧ ∀ W : List L, W.length = n → (∀ x ∈ W, x ∈ d.gen) →
      ∀ y, Follows v A R 0 (pad v b W) y → d.len (W.prod⁻¹ * y) < n

def WordData.geometry (d : WordData L) (v : L → V) (short : Short d v) : Geometry L V :=
  ⟨v,d.len,d.gen,d.fg,d.balls,d.tri,d.geodesic,short⟩

omit [InnerProductSpace ℝ V] in
theorem follows_bound {v : L → V} (add : ∀ x y, v (x*y) = v x + v y)
    {A : Set L} {R : ℝ} {e : V} {W : List V} {y : L} (h : Follows v A R e W y)
    (he : ‖e‖ ≤ R) : ‖e + v y - W.sum‖ ≤ R := by
  have one : v 1 = 0 := by simpa using (add 1 1).symm
  induction h with
  | nil => simpa [one]
  | cons _ b _ ih =>
    rw [add,List.sum_cons,show ∀ a b c d e : V, a + (b+c) - (d+e) =
      (a+b-d)+c-e from by intros; abel]
    exact ih b

theorem pad_sum {v : L → V} (add : ∀ x y, v (x*y) = v x + v y)
    (b : ℕ) (bp : 0 < b) (W : List L) : (pad v b W).sum = v W.prod := by
  induction W with
  | nil =>
    have one : v 1 = 0 := by simpa using (add 1 1).symm
    simp [pad,one]
  | cons x W ih =>
    unfold pad at *
    rw [List.flatMap_cons,List.sum_append,List.sum_replicate,ih,List.prod_cons,add,
      ← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ (by positivity)]

/-- A proper horizontal map gives a bound independent of the reference word. -/
theorem short_of_proper (d : WordData L) {v : L → V}
    (add : ∀ x y, v (x*y) = v x + v y) (proper : ∀ R, {x | ‖v x‖ ≤ R}.Finite) :
    Short d v := by
  intro A _ R hr b bp
  obtain ⟨m,hm⟩ := ((proper R).image d.len).exists_le
  refine ⟨m+1,Nat.succ_pos _,fun W _ _ y hy => Nat.lt_succ_of_le (hm _ ⟨_,?_,rfl⟩)⟩
  have one : v 1 = 0 := by simpa using (add 1 1).symm
  have neg : v W.prod⁻¹ = -v W.prod :=
    eq_neg_of_add_eq_zero_left (by rw [← add,inv_mul_cancel,one])
  have bound := follows_bound add hy (by simpa)
  rw [zero_add,pad_sum add _ bp] at bound
  change ‖v _‖ ≤ R
  rwa [add,neg,add_comm,← sub_eq_add_neg]

end Poly
