module
public import Order.Polycyclic.Reduction.Errors

/-! Collapse each padding block. Intermediate errors in the abelianization
take only finitely many values. Each transition contributes a bounded
commutator word and conjugates the previous error by one letter. -/
@[expose] public section
namespace Poly
open Set Real Words
open scoped Pointwise
variable {G P : Type} [Group G] [Fintype P] (D : Grid G P)

theorem split_follow {A : Set G} {R : ℝ} {e : Euclid P} {y : G}
    (U V : List (Euclid P)) (h : Follows D.v A R e (U ++ V) y) (he : ‖e‖ ≤ R) :
    ∃ a ∈ A ^ U.length, ∃ z, y = a*z ∧ ‖e+D.v a-U.sum‖ ≤ R ∧
      Follows D.v A R (e+D.v a-U.sum) V z := by
  have one : D.v 1 = 0 := by simpa using (D.plus 1 1).symm
  induction U generalizing e y with
  | nil => exact ⟨1,by simp,y,one_mul _ |>.symm,by simpa [one],by simpa [one]⟩
  | cons w U ih =>
    rw [List.cons_append] at h
    cases h with
    | @cons _ _ _ x _ hx b tail =>
      obtain ⟨a,ha,z,rfl,bound,go⟩ := ih tail b
      refine ⟨x*a,by rw [List.length_cons,pow_succ']; exact Set.mul_mem_mul hx ha,
        z,(mul_assoc _ _ _).symm,?_⟩
      rw [D.plus,List.sum_cons,show e + (D.v x + D.v a) - (w + U.sum) =
        e + D.v x - w + D.v a - U.sum by abel]
      exact ⟨bound,go⟩

/-- A blocked walk on the error group, with the bound at every prefix. -/
inductive Walk (K S T : Set G) : G → ℕ → G → Prop
  | stop {q : G} : q ∈ K → Walk K S T q 0 q
  | step {q x a y : G} {n : ℕ} : q ∈ K → x ∈ S → a ∈ T →
      Walk K S T (x⁻¹*q*a) n y → Walk K S T q (n+1) y

theorem walk_of_follows {A S : Set G} {R : ℝ} {b : ℕ} (bp : 0 < b)
    (W : List G) (letters : ∀ x ∈ W, x ∈ S) (q y : G) (bound : ‖D.v q‖ ≤ R)
    (h : Follows D.v A R (D.v q) (pad D.v b W) y) :
    Walk {x | ‖D.v x‖ ≤ R} S (A^b) q W.length (W.prod⁻¹*q*y) := by
  induction W generalizing q y with
  | nil =>
    simp [pad] at h
    cases h
    simp
    exact .stop bound
  | cons x W ih =>
    let U := List.replicate b ((b:ℝ)⁻¹ • D.v x)
    obtain ⟨a,ha,z,rfl,le,go⟩ := split_follow D U (pad D.v b W) h bound
    have e : D.v q + D.v a - U.sum = D.v (x⁻¹*q*a) := by
      unfold U
      rw [List.sum_replicate,← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ (by positivity),
        D.plus,D.plus,D.neg]
      abel
    rw [e] at le go
    have mem : a ∈ A^b := by simpa [U] using ha
    rw [List.length_cons,List.prod_cons,show (x*W.prod)⁻¹*q*(a*z) = W.prod⁻¹*(x⁻¹*q*a)*z by group]
    exact .step bound (letters _ List.mem_cons_self) mem
      (ih (fun t ht => letters _ (List.mem_cons_of_mem _ ht)) _ _ le go)

namespace Walk
variable {K S T : Set G} {n : ℕ} {q y : G}

theorem first (h : Walk K S T q n y) : q ∈ K := by cases h <;> assumption

theorem costs {U : Set G} {r : G → G} {C t : ℝ} (pt : 0 ≤ t) (pc : 0 ≤ C)
    (sub : S ⊆ U) (rep : ∀ a ∈ K, r a ∈ U)
    (localCost : ∀ q ∈ K, ∀ x ∈ S, ∀ a ∈ T, x⁻¹*q*a ∈ K →
      W U t 1 (x⁻¹*r q*a*(r (x⁻¹*q*a))⁻¹) (C*t^2))
    (h : Walk K S T q n y) {u : ℝ} (hu : W U t 1 (q*(r q)⁻¹) u) :
    W U t 1 y (exp (n*t) * (u+n*(C*t^2)) + t) := by
  induction h generalizing u with
  | @stop q hq =>
    have hit : W U t 1 (r q) t := by simpa using atom (t := t) (Atom.gen
      (rep q hq))
    simpa using hu.mul hit
  | @step q x a y n hq hx ha tail ih =>
    have letter : W U t 1 x⁻¹ t := by simpa using atom (t := t) (Atom.neg (sub hx))
    have step := (letter.conj pt hu).mul (localCost q hq x hx a ha tail.first)
    rw [show x⁻¹*(q*(r q)⁻¹)*(x⁻¹)⁻¹*(x⁻¹*r q*a*(r (x⁻¹*q*a))⁻¹) =
      (x⁻¹*q*a)*(r (x⁻¹*q*a))⁻¹ by group] at step
    apply (ih step).inc
    rw [Nat.cast_succ,add_one_mul,exp_add]
    apply add_le_add_left
    have big := mul_le_mul_of_nonneg_right (one_le_exp pt)
      (show 0 ≤ C*t^2 + n*(C*t^2) by positivity)
    have le := mul_le_mul_of_nonneg_left big (exp_pos ((n:ℝ)*t)).le
    linarith only [le]

theorem finite_steps (A : Set G) (f : A.Finite) (b : ℕ) : (A^b).Finite := by
  induction b with
  | zero => rw [pow_zero]; exact finite_singleton _
  | succ n ih => rw [pow_succ]; exact ih.mul f

theorem alphabet (fs : S.Finite) (ft : T.Finite) (r : G → G)
    (tag : ∀ x, Abelianization.of (r x) = Abelianization.of x) (fr : (r '' K).Finite) :
    ∃ U : Set G, U.Finite ∧ S ⊆ U ∧ (∀ a ∈ K, r a ∈ U) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ x ∈ S, ∀ a ∈ T, x⁻¹*q*a ∈ K →
      ∀ t : ℝ, W U t 1 (x⁻¹*r q*a*(r (x⁻¹*q*a))⁻¹) (C*t^2) := by
  obtain ⟨E,fe,C,pc,he⟩ := finite_cost
    ((((fs.inv.mul fr).mul ft).mul fr.inv).inter_of_left (commutator G)) inter_subset_right
  refine ⟨S ∪ (r '' K) ∪ E,(fs.union fr).union fe,
    subset_union_left.trans subset_union_left,fun a ha => .inl (.inr ⟨_,ha,rfl⟩),
    C,pc,fun q hq x hx a ha h t => ?_⟩
  apply Cost.down (Cost.enlarge (he _ ?_ t) subset_union_right) (by decide)
  refine ⟨Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul (Set.inv_mem_inv.mpr hx)
    (mem_image_of_mem r hq)) ha) (Set.inv_mem_inv.mpr (mem_image_of_mem r h)),?_⟩
  change x⁻¹*r q*a*(r (x⁻¹*q*a))⁻¹ ∈ commutator G
  rw [← Abelianization.ker_of,MonoidHom.mem_ker,map_mul,map_inv,tag,map_mul,map_mul,
    tag,map_mul,map_mul,mul_inv_cancel]

end Walk
end Poly
