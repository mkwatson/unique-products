module
public import Order.Polycyclic.Reduction.Powers

/-! A linear bound on the original length of any word of weighted cost
at most one. The scale may be any positive integer. -/
@[expose] public section
namespace Poly.Words
open Set Real
variable {G I : Type} [Group G] {S E : Set G} {k : ℕ} {s : I → ℕ}
    {x : I → G} {L : GroupNorm G}

theorem support {t u : ℝ} {y : G} (h : W S t k y u) :
    Cost S t k {a | Atom S k a} y u := by
  induction h with
  | one => exact .one
  | letter p le _ => exact .letter p le (by rintro rfl; exact p)
  | mul _ _ l r => exact l.mul r
  | inc _ le ih => exact ih.inc le

theorem descend (ps : ∀ a, 0 < s a)
    (next : ∀ z : I → G, Level S s (k+1) z → Cheap L s z)
    (fe : E.Finite) (ok : ∀ a ∈ E, Atom S k a) {C : ℝ} (pc : 0 ≤ C)
    (p : ∀ a, Cost S (rate s a) k E (x a) C) : Cheap L s x := by
  induction E,fe using Set.Finite.induction_on generalizing x C with
  | empty => exact next _ ⟨C,pc,fun a => (p a).promote⟩
  | @insert y E _ _ ih =>
    have hy := ok y (Set.mem_insert _ _)
    choose m hm using fun a => collect (rate_nn _ _) hy (p a)
    choose e he eq using fun a => (hm a).2
    have small := ih (fun a ha => ok a (.inr ha)) (mul_nonneg (exp_pos _).le pc) he
    obtain ⟨_,z,cz,err⟩ := realize_power (L := L) ps hy
      (show Budget s k m from ⟨C,pc,fun a => (hm a).1⟩)
    have power : Cheap L s (powers y m) := by simpa using (next _ err).mul cz
    have xe : x = e * powers y m := funext eq
    rw [xe]
    exact small.mul power

theorem bounded_cheap [Group.IsNilpotent G] (fs : S.Finite)
    (ps : ∀ a, 0 < s a) (hx : Level S s k x) : Cheap L s x := by
  obtain ⟨n,hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp
    (inferInstance : Group.IsNilpotent G)
  suffices ∀ d k : ℕ, 2^n ≤ k+d → ∀ x : I → G, Level S s k x → Cheap L s x from
    this (2^n) k (by omega) x hx
  intro d
  induction d with
  | zero =>
    rintro k hk x ⟨C,_,h⟩
    have eq {t u : ℝ} {y : G} (a : W S t k y u) : y = 1 := by
      induction a with
      | one => rfl
      | letter b le _ =>
        have deep := b.deep (n := n) (by omega)
        rwa [hn,Subgroup.mem_bot] at deep
      | mul _ _ l r => rw [l,r,mul_one]
      | inc _ _ ih => exact ih
    rw [show x = 1 from funext fun a => eq (h a)]
    exact .one
  | succ d ih =>
    rintro k hk x ⟨C,pc,h⟩
    have fin : {a | Atom S k a}.Finite :=
      (finite_atoms fs k).subset fun _ ha => ⟨_,le_rfl,ha⟩
    exact descend ps (ih (k+1) (by omega)) fin (fun _ h => h) pc (fun a => support (h a))

/-- Quantify over all scales and all endpoints at once. -/
theorem compression [Group.IsNilpotent G] (fs : S.Finite) (L : GroupNorm G) :
    ∃ B : ℕ, 0 < B ∧ ∀ (r : ℕ), 0 < r → ∀ y : G, W S (r:ℝ)⁻¹ 1 y 1 → L y < (B:ℝ)*r := by
  let A := {a : ℕ × G // 0 < a.1 ∧ W S (a.1:ℝ)⁻¹ 1 a.2 1}
  let s (a : A) := a.val.1
  let x (a : A) := a.val.2
  obtain ⟨C,h⟩ := bounded_cheap (L := L) fs (show ∀ a, 0 < s a from fun a => a.property.1)
    (show Level S s 1 x from ⟨1,zero_le_one,fun a => a.property.2⟩)
  obtain ⟨B,hB⟩ := exists_nat_gt (max C 0)
  refine ⟨B,by exact_mod_cast (lt_of_le_of_lt (le_max_right C 0) hB),fun r hr y hy => ?_⟩
  apply (div_lt_iff₀ (by exact_mod_cast hr : (0:ℝ) < r)).mp
  rw [div_eq_mul_inv]
  exact (h ⟨(r,y),hr,hy⟩).trans_lt ((le_max_left _ _).trans_lt hB)

end Poly.Words
