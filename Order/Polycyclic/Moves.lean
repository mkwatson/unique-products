module
public import Order.Sol.Replace
public import Order.Sol.Solvable
public import Mathlib.Combinatorics.Pigeonhole

/-! Finite patches, their composition, and peeling into one colour.
The centre is the inverse of a right factor. -/

@[expose] public section
namespace Poly
open scoped Pointwise
open Retreat Finset
variable {G : Type} [Group G] {S T : Set G} {P Q : G → Prop}

/-- An available choice. Its permitted right moves satisfy P. -/
def Push (S : Set G) (P : G → Prop) := Can S (fun b => P b⁻¹)

theorem Push.mono (h : Push S P) (pq : ∀ d, P d → Q d) : Push S Q :=
  Can.weaken h fun b => pq b⁻¹

theorem Push.bound (h : Push S P) (fs : S.Finite) :
    ∃ D : Set G, D.Finite ∧ Push S (fun d => d ∈ D ∧ P d) := by
  obtain ⟨C, fc, one, act⟩ := h
  refine ⟨(S * C)⁻¹ * S, (fs.mul fc).inv.mul fs, C, fc, one, ?_⟩
  intro s hs c hc
  obtain ⟨a, ha, b, hb, ne, eq⟩ := act s hs c hc
  refine ⟨a, ha, b, hb.imp_right (fun good => ⟨?_, good⟩), ne, eq⟩
  have m := Set.mul_mem_mul (Set.inv_mem_inv.mpr (Set.mul_mem_mul hs hc)) ha
  rwa [show (s * c)⁻¹ * a = b⁻¹ by rw [← eq]; group] at m

def Reach (S : Set G) (P : G → Prop) := P 1 ∨ Push S P

/-- Graft one continuation at each outgoing move. The argument builds the new
right set explicitly, including only finitely many translates. -/
theorem Push.bind (p : Push S P) (fs : S.Finite)
    (q : ∀ d, P d → Reach S (fun e => Q (d * e))) : Push S Q := by
  classical
  obtain ⟨D, fd, C, fc, one, act⟩ := p.bound fs
  let U := {d ∈ D | P d ∧ ¬ Q d}
  have fu : U.Finite := fd.subset (fun _ hu => hu.1)
  have child (d : G) (hd : d ∈ U) : Can S (fun b => Q (d * b⁻¹)) := by
    rcases q d hd.2.1 with fin | go
    · exact (hd.2.2 (by simpa using fin)).elim
    · exact go
  unfold Can at child
  choose A fa oa ma using child
  let B := C ∪ ⋃ d, ⋃ hd : d ∈ U, (· * d⁻¹) '' A d hd
  have sub : C ⊆ B := Set.subset_union_left
  have inside (d) (hd : d ∈ U) (c) (hc : c ∈ A d hd) : c * d⁻¹ ∈ B :=
    .inr (Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨hd,c,hc,rfl⟩⟩)
  refine ⟨B, fc.union (fu.biUnion' fun d hd => (fa d hd).image _), sub one, ?_⟩
  intro s hs z hz
  rcases hz with hz | hz
  · obtain ⟨a,ha,b,hb,ne,eq⟩ := act s hs z hz
    refine ⟨a,ha,b,?_,ne,eq⟩
    rcases hb with h | ⟨hd,hp⟩
    · exact .inl (sub h)
    by_cases h : Q b⁻¹
    · exact .inr h
    have m : b⁻¹ ∈ U := ⟨hd,hp,h⟩
    exact .inl (by simpa using inside _ m 1 (oa _ m))
  · obtain ⟨d,hd'⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hd,c,hc,rfl⟩ := Set.mem_iUnion.mp hd'
    obtain ⟨a,ha,b,hb,ne,eq⟩ := ma d hd s hs c hc
    refine ⟨a,ha,b * d⁻¹,?_,ne,by rw [← mul_assoc,eq,mul_assoc]⟩
    exact hb.imp (inside d hd b) (fun h => by simpa using h)

theorem Reach.mono (h : Reach S P) (pq : ∀ d, P d → Q d) : Reach S Q :=
  h.imp (pq 1) (fun p => Push.mono p pq)

theorem Reach.bind (p : Reach S P) (fs : S.Finite)
    (q : ∀ d, P d → Reach S (fun e => Q (d * e))) : Reach S Q := by
  rcases p with p | p
  · simpa using q 1 p
  · exact .inr (Push.bind p fs q)

theorem trapped (fs : S.Finite) (os : 1 ∈ S) (ft : T.Finite) (nt : T.Nonempty)
    (loop : ∀ x ∈ T, Push S (fun d => x * d ∈ T)) : ¬UniqueProds G := by
  apply finish fs os (ft.image Inv.inv) (nt.image _)
  rintro _ ⟨x,hx,rfl⟩
  apply Can.weaken (loop x hx)
  intro b hb
  exact ⟨x * b⁻¹, hb, by simp⟩

/-- Prefixes form a preorder, and preserve even composite choices. -/
def Extends (S T : Set G) :=
  ∃ X : Set G, X.Finite ∧ 1 ∈ X ∧ T = X * S

theorem Extends.refl (S : Set G) : Extends S S :=
  ⟨{1}, by simp, rfl, by simp⟩

theorem Extends.trans {U : Set G} (h : Extends S T) (g : Extends T U) : Extends S U := by
  obtain ⟨X,fx,ox,rfl⟩ := h
  obtain ⟨Y,fy,oy,rfl⟩ := g
  exact ⟨Y * X,fy.mul fx,by simpa using Set.mul_mem_mul oy ox,(mul_assoc _ _ _).symm⟩

theorem Extends.finite (h : Extends S T) (f : S.Finite) : T.Finite := by
  obtain ⟨_,fx,_,rfl⟩ := h
  exact fx.mul f

theorem Extends.one (h : Extends S T) (o : 1 ∈ S) : 1 ∈ T := by
  obtain ⟨_,_,ox,rfl⟩ := h
  simpa using Set.mul_mem_mul ox o

theorem Push.keep (h : Push S P) (e : Extends S T) : Push T P := by
  obtain ⟨X,_,_,rfl⟩ := e
  exact Can.prefix h X

theorem Reach.keep (h : Reach S P) (e : Extends S T) : Reach T P :=
  h.imp_right fun p => Push.keep p e


/- The deletion argument from Order.Sol.Peel works for any exceptional set. -/
open Classical in
theorem peel (U : Set G) (S F : Finset G) (small : ((S * F).filter (· ∉ U)).card < F.card) :
    ∃ C : Finset G, C.Nonempty ∧
      ∀ s ∈ S, ∀ c ∈ C, s * c ∉ U → ∃ a ∈ S, ∃ b ∈ C, a ≠ s ∧ a * b = s * c := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    have pos := (Nat.zero_le _).trans_lt small
    by_cases good : ∀ s ∈ S, ∀ c ∈ F, s * c ∉ U →
        ∃ a ∈ S, ∃ b ∈ F, a ≠ s ∧ a * b = s * c
    · exact ⟨F, card_pos.mp pos, good⟩
    push Not at good
    obtain ⟨s, hs, c, hc, out, only⟩ := good
    apply ih (F.erase c) (erase_ssubset hc)
    let O := (S * F).filter (· ∉ U)
    have mem : s * c ∈ O := mem_filter.mpr ⟨mul_mem_mul hs hc, out⟩
    have sub : ((S * F.erase c).filter (· ∉ U)) ⊆ O.erase (s * c) := by
      intro x hx
      obtain ⟨m, ho⟩ := mem_filter.mp hx
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp m
      obtain ⟨ne, bf⟩ := mem_erase.mp hb
      refine mem_erase.mpr ⟨fun eq => ?_, mem_filter.mpr ⟨mul_mem_mul ha bf, ho⟩⟩
      exact only a ha b bf (fun e => ne (mul_left_cancel (e ▸ eq : s * b = s * c))) eq
    apply (card_le_card sub).trans_lt
    rw [card_erase_of_mem mem, card_erase_of_mem hc]
    have := card_pos.mpr (show O.Nonempty from ⟨_, mem⟩)
    change O.card < F.card at small
    omega

theorem colour (am : Fol G) {ι : Type} [Fintype ι] (f : G → ι) (A : Finset G) (oa : 1 ∈ A) :
    ∃ i : ι, ∃ C : Finset G, C.Nonempty ∧
      ∀ s ∈ A, ∀ c ∈ C, f (s*c) ≠ i → ∃ a ∈ A, ∃ b ∈ C, a ≠ s ∧ a*b = s*c := by
  classical
  let m := (univ : Finset ι).card
  have pm : 0 < m := card_pos.mpr ⟨f 1, mem_univ _⟩
  have rp : (0 : ℝ) < m := by exact_mod_cast pm
  obtain ⟨F,lt⟩ := am A (1+1/(m:ℝ)) (lt_add_of_pos_right _ (by positivity))
  have sub : F ⊆ A * F := fun c hc => by simpa using mul_mem_mul oa hc
  have bound : m * ((A*F).card - F.card) < (A*F).card := by
    have cp := card_le_card sub
    have mon := Nat.mul_le_mul_left m cp
    rw [Nat.mul_sub]
    have h : m * (A*F).card < m * F.card + F.card := by
      have q : (m:ℝ) * (A*F).card < (m:ℝ) * F.card + F.card := by
        calc
          _ < (m:ℝ) * ((1+1/(m:ℝ)) * F.card) := mul_lt_mul_of_pos_left lt rp
          _ = _ := by field_simp
      exact_mod_cast q
    omega
  obtain ⟨i,_,hi⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f:=f) (fun _ _ => mem_univ _) bound
  refine ⟨i,peel {z | f z = i} A F ?_⟩
  have parts := card_filter_add_card_filter_not (s:=A*F) (fun z => f z = i)
  simp only [Set.mem_ofPred_eq]
  omega

def Colourable (S U : Set G) :=
  ∃ (ι : Type) (_ : Fintype ι) (f : G → ι),
    ∀ s ∈ S, ∀ x y, f x = f y → s⁻¹ * x * y⁻¹ * s ∈ U

/-- Choose errors before the two prefixes. The exceptional left row can depend
on the surviving patch. -/
theorem prepare (am : Fol G) (up : UniqueProds G) (fs : S.Finite) (os : 1 ∈ S)
    {U : Set G} (good : Colourable S U) :
    ∃ E J : Set G, E.Finite ∧ E ⊆ U ∧ J.Finite ∧
      ∀ k ∉ J, ∃ T, Extends S T ∧ Push T (fun d => ∃ h ∈ E, d = h*k ∨ d = h*k⁻¹) := by
  classical
  obtain ⟨ι,fi,f,same⟩ := good
  have oa := fs.mem_toFinset.mpr os
  obtain ⟨i,A,na,act⟩ := colour am f _ oa
  obtain ⟨s₀,hs₀,z,hz,uniq⟩ := up.uniqueMul_of_nonempty (show fs.toFinset.Nonempty from ⟨1,oa⟩) na
  have origin : f (s₀ * z) = i := by
    by_contra ne
    obtain ⟨a,ha,b,hb,diff,eq⟩ := act s₀ hs₀ z hz ne
    exact diff (uniq ha hb eq).1
  have mem := fs.mem_toFinset.mp hs₀
  let err := fun x => s₀⁻¹ * (s₀*z) * x⁻¹ * s₀
  let E := (err '' (S * (A : Set G))) ∩ U
  let Y := (s₀⁻¹ * ·) '' S
  have fy := fs.image (s₀⁻¹ * ·)
  refine ⟨E,Y ∪ Y⁻¹, ((fs.mul A.finite_toSet).image _).subset Set.inter_subset_left,
    Set.inter_subset_right,fy.union fy.inv,?_⟩
  intro k nk
  let x := s₀ * k * s₀⁻¹
  let X : Set G := {1,x}
  have one : (1:G) ∈ X := by simp [X]
  have two : x ∈ X := by simp [X]
  have alt : s₀ * k ∈ X * S := by
    simpa [x,mul_assoc] using Set.mul_mem_mul two mem
  have alt' : s₀ ∈ X * S := by simpa using Set.mul_mem_mul one mem
  refine ⟨X*S,⟨X, by simp [X],one,rfl⟩,(· * z⁻¹) '' (A : Set G), A.finite_toSet.image _,
    ⟨z,hz,mul_inv_cancel z⟩,?_⟩
  rintro _ ⟨p,hp,s,hs,rfl⟩ _ ⟨c,hc,rfl⟩
  by_cases out : f (s*c) ≠ i
  · obtain ⟨a,ha,b,hb,diff,eq⟩ := act s (fs.mem_toFinset.mpr hs) c hc out
    refine ⟨p*a,Set.mul_mem_mul hp (fs.mem_toFinset.mp ha),b*z⁻¹,.inl ⟨b,hb,rfl⟩,
      (fun e => diff (mul_left_cancel e)),?_⟩
    rw [mul_assoc p, ← mul_assoc a, eq, mul_assoc p, mul_assoc s]
  have he : err (s*c) ∈ E :=
    ⟨⟨s*c,Set.mul_mem_mul hs hc,rfl⟩,same s₀ mem _ _ (origin.trans (not_not.mp out).symm)⟩
  rcases (show p = 1 ∨ p = x by simpa [X] using hp) with rfl | rfl
  · refine ⟨s₀*k,alt,(err (s*c)*k)⁻¹,.inr ⟨_,he, .inl (inv_inv _)⟩,?_,?_⟩
    · intro e
      exact nk (.inl ⟨s,hs,by change s₀*k = 1*s at e; rw [one_mul] at e; rw [← e]; group⟩)
    · unfold err; group
  · refine ⟨s₀,alt',(err (s*c)*k⁻¹)⁻¹,.inr ⟨_,he, .inr (inv_inv _)⟩,?_,?_⟩
    · intro e
      apply nk
      refine .inr (Set.mem_inv.mpr ⟨s,hs,?_⟩)
      calc
        _ = s₀⁻¹ * (x⁻¹ * s₀) := by rw [show x⁻¹ * s₀ = s from by rw [e]; group]
        _ = _ := by unfold x; group
    · unfold x err; group

end Poly
