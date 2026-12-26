module
public import Order.Polycyclic.Moves
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Tracking reference words. The geometric input is the estimate 'short'
for walks of bounded horizontal discrepancy, proved for nilpotent groups in §3. -/

@[expose] public section
namespace Poly
open scoped Pointwise RealInnerProductSpace
open Set Filter Topology
variable {G M L V : Type} [Group G] [Group M] [Group L] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]

/-- The discrepancy starts at e. The actual word uses letters from A and has
product y. We impose the bound at every step, including interpolated steps. -/
inductive Follows (v : L → V) (A : Set L) (R : ℝ) : V → List V → L → Prop
  | nil (e : V) : Follows v A R e [] 1
  | cons {e w : V} {ws : List V} {a y : L} :
      a ∈ A → ‖e + v a - w‖ ≤ R → Follows v A R (e + v a - w) ws y →
      Follows v A R e (w :: ws) (a*y)

noncomputable def pad (v : L → V) (b : ℕ) (W : List L) : List V :=
  W.flatMap fun x => List.replicate b ((b:ℝ)⁻¹ • v x)

structure Geometry (L V : Type) [Group L] [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  v : L → V
  len : L → ℕ
  gen : Set L
  fg : gen.Finite
  balls : ∀ n, {l | len l ≤ n}.Finite
  tri : ∀ x y, len (x*y) ≤ len x + len y
  geodesic : ∀ l n, n ≤ len l → ∃ W : List L,
    W.length = n ∧ (∀ x ∈ W, x ∈ gen) ∧ len (l * W.prod) + n ≤ len l
  short : ∀ A : Set L, A.Finite → ∀ (R : ℝ), 0 ≤ R → ∀ (b : ℕ), 0 < b →
    ∃ n : ℕ, 0 < n ∧ ∀ W : List L, W.length = n → (∀ x ∈ W, x ∈ gen) →
      ∀ y, Follows v A R 0 (pad v b W) y → len (W.prod⁻¹ * y) < n

variable (H : Geometry L V)

theorem Geometry.descent (A : Set L) (fa : A.Finite) (R : ℝ) (r : 0 ≤ R)
    (ε : ℝ) (ep : 0 < ε) :
    ∃ n, ∀ l, n ≤ H.len l → ∃ B : List V, (∀ w ∈ B, ‖w‖ ≤ ε) ∧
      ∀ y, Follows H.v A R 0 B y → H.len (l*y) < H.len l := by
  obtain ⟨M,bound⟩ := (H.fg.image fun x => ‖H.v x‖).exists_le
  obtain ⟨b,big⟩ := exists_nat_gt (max 0 (M / ε))
  have bp : 0 < (b:ℝ) := lt_of_le_of_lt (le_max_left _ _) big
  obtain ⟨n,_,short⟩ := H.short A fa R r b (by exact_mod_cast bp)
  refine ⟨n,fun l hl => ?_⟩
  obtain ⟨W,hw,letters,drop⟩ := H.geodesic l n hl
  refine ⟨pad H.v b W, ?_, ?_⟩
  · intro w h
    obtain ⟨x,hx,rep⟩ := List.mem_flatMap.mp h
    rw [(List.mem_replicate.mp rep).2,norm_smul,Real.norm_of_nonneg (by positivity)]
    apply (inv_mul_le_iff₀ bp).mpr
    have le : ‖H.v x‖ ≤ M := bound _ ⟨x,letters _ hx,rfl⟩
    exact le.trans ((div_lt_iff₀ ep).mp (lt_of_le_of_lt (le_max_right _ _) big)).le
  · intro y followed
    have small := short W hw letters y followed
    have le := H.tri (l * W.prod) (W.prod⁻¹ * y)
    rw [show l * W.prod * (W.prod⁻¹ * y) = l * y by group] at le
    omega

/-- In the target M, the current point has the form f(l) i with i in I.
The move d acts on the right via π. -/
def Geometry.Win (H : Geometry L V) (π : G →* M) (f : L →* M) (I : Set M) (i : M) (u : V) (d : G) : Prop :=
  ∃ a : L, ∃ j ∈ I, i * π d = f a * j ∧ 0 < ⟪u, H.v a⟫

def Geometry.Menu (H : Geometry L V) (π : G →* M) (f : L →* M) (I : Set M) (S : Set G) :=
  ∀ i ∈ I, ∀ u ∈ Metric.sphere (0:V) 1, Push S (H.Win π f I i u)

variable {π : G →* M} {f : L →* M} {I : Set M} {S : Set G}

omit [InnerProductSpace ℝ V] in
/-- Strict tests on finitely many exits hold in an open set. -/
theorem push_open {R : V → G → Prop} (fs : S.Finite)
    (op : ∀ d, IsOpen {u | R u d}) : IsOpen {u | Push S (R u)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro u hu
  obtain ⟨D,fd,p⟩ := Push.bound hu fs
  have ev : ∀ᶠ v in 𝓝 u, ∀ d ∈ D, R u d → R v d := by
    apply fd.eventually_all.mpr
    intro d _
    by_cases h : R u d
    · exact ((op d).eventually_mem h).mono fun _ hv _ => hv
    · exact Eventually.of_forall fun _ h' => (h h').elim
  exact ev.mono fun _ hv => p.mono fun _ hd => hv _ hd.1 hd.2

theorem Geometry.win_open (π : G →* M) (f : L →* M) (I : Set M) (i : M)
    (fs : S.Finite) : IsOpen {u | Push S (H.Win π f I i u)} := by
  apply push_open fs
  intro d
  apply isOpen_iff_mem_nhds.mpr
  rintro u ⟨a,j,hj,eq,pos⟩
  have op : IsOpen {v | 0 < ⟪v,H.v a⟫} :=
    isOpen_lt continuous_const (continuous_id.inner continuous_const)
  exact (op.eventually_mem pos).mono fun _ hp => ⟨a,j,hj,eq,hp⟩

def Geometry.Test (H : Geometry L V) (π : G →* M) (f : L →* M) (I : Set M) (i : M)
    (n : ℕ) (u : V) (d : G) : Prop :=
  ∃ a : L, ∃ j ∈ I, i * π d = f a * j ∧ H.len a ≤ n ∧
    1 / ((n:ℝ) + 1) < ⟪u,H.v a⟫

theorem Geometry.inc {i : M} {n m : ℕ} {u : V} {d : G} (le : n ≤ m)
    (h : H.Test π f I i n u d) : H.Test π f I i m u d := by
  obtain ⟨a,j,hj,eq,small,pos⟩ := h
  exact ⟨a,j,hj,eq,small.trans le,lt_of_le_of_lt
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right le 1)) pos⟩

theorem Geometry.uniform [FiniteDimensional ℝ V] (fs : S.Finite) (fi : I.Finite)
    (h : H.Menu π f I S) :
    ∃ n, ∀ i ∈ I, ∀ u ∈ Metric.sphere (0:V) 1, Push S (H.Test π f I i n u) := by
  classical
  let C (i : M) (n : ℕ) := {u : V | Push S (H.Test π f I i n u)}
  have mono (i : M) : Monotone (C i) :=
    fun _ _ le _ p => Push.mono p (fun _ hd => H.inc le hd)
  have op (i : M) (n : ℕ) : IsOpen (C i n) := by
    apply push_open fs
    intro d
    apply isOpen_iff_mem_nhds.mpr
    rintro u ⟨a,j,hj,eq,small,pos⟩
    have test : IsOpen {v | 1 / ((n:ℝ)+1) < ⟪v,H.v a⟫} :=
      isOpen_lt continuous_const (continuous_id.inner continuous_const)
    exact (test.eventually_mem pos).mono fun _ hp => ⟨a,j,hj,eq,small,hp⟩
  have cov (i) (hi : i ∈ I) : Metric.sphere (0:V) 1 ⊆ ⋃ n, C i n := by
    intro u hu
    obtain ⟨D,fd,p⟩ := (h i hi u hu).bound fs
    have good (d : G) (hd : d ∈ D ∧ H.Win π f I i u d) : ∃ n, H.Test π f I i n u d := by
      obtain ⟨a,j,hj,eq,pos⟩ := hd.2
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt pos
      exact ⟨max n (H.len a),a,j,hj,eq,le_max_right _ _,lt_of_le_of_lt
        (one_div_le_one_div_of_le (by positivity)
          (by gcongr; exact le_max_left _ _)) hn⟩
    let J := {d | d ∈ D ∧ H.Win π f I i u d}
    have fj : J.Finite := fd.subset fun _ hd => hd.1
    have : Finite J := fj
    choose r hr using fun d : J => good d d.property
    obtain ⟨n,b⟩ := Finite.exists_le r
    exact mem_iUnion.mpr ⟨n, p.mono fun d hd => H.inc (b ⟨d,hd⟩) (hr ⟨d,hd⟩)⟩
  have : Finite I := fi
  choose r hr using fun i : I => (isCompact_sphere (0:V) 1).elim_directed_cover
    (C i) (op i) (cov i i.property) (mono i).directed_le
  obtain ⟨n,b⟩ := Finite.exists_le r
  exact ⟨n,fun i hi _ hu => mono i (b ⟨i,hi⟩) (hr ⟨i,hi⟩ hu)⟩


/-- A discrepancy ball works for paths of arbitrary length. -/
theorem invariant_ball {δ M : ℝ} (pd : 0 < δ) (pm : 0 ≤ M) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ e a w : V, ‖e‖ ≤ R → ‖a‖ ≤ M → ‖w‖ ≤ δ/2 →
      ⟪e,a⟫ ≤ -(δ * ‖e‖) → ‖e+a-w‖ ≤ R := by
  let K := M + δ/2
  let J := K^2 / δ
  have pk : 0 ≤ K := by unfold K; positivity
  have pj : 0 ≤ J := by unfold J; positivity
  refine ⟨J + K,add_nonneg pj pk,fun e a w he ha hw dir => ?_⟩
  have hk := (norm_sub_le a w).trans (add_le_add ha hw)
  rw [add_sub_assoc]
  by_cases small : ‖e‖ ≤ J
  · exact (norm_add_le _ _).trans (add_le_add small hk)
  have large : K^2 ≤ δ * ‖e‖ := by
    rw [mul_comm]; exact (div_le_iff₀ pd).mp (le_of_not_ge small)
  have cw := (neg_le_abs ⟪e,w⟫).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left hw (norm_nonneg _)))
  have sq : ‖e+(a-w)‖^2 ≤ ‖e‖^2 := by
    rw [norm_add_sq_real,inner_sub_right]
    have sk : ‖a-w‖^2 ≤ K^2 := pow_le_pow_left₀ (norm_nonneg _) hk 2
    linarith
  exact (le_of_sq_le_sq sq (norm_nonneg _)).trans he

variable [Nontrivial V]

theorem opposite (e : V) : ∃ u ∈ Metric.sphere (0:V) 1,
    ∀ (a : V) (δ : ℝ), δ < ⟪u,a⟫ → ⟪e,a⟫ ≤ -(δ*‖e‖) := by
  by_cases h : e = 0
  · obtain ⟨u,hu⟩ := (NormedSpace.sphere_nonempty (E:=V) (x:=0)).mpr (zero_le_one' ℝ)
    exact ⟨u,hu,by simp [h]⟩
  have hp := norm_pos_iff.mpr h
  refine ⟨‖e‖⁻¹ • (-e), ?_, fun a δ ha => ?_⟩
  · simp [norm_smul,h]
  · rw [real_inner_smul_left,inner_neg_left,lt_inv_mul_iff₀ hp] at ha
    linarith

theorem Geometry.follow (fs : S.Finite) {n : ℕ}
    (menu : ∀ i ∈ I, ∀ u ∈ Metric.sphere (0:V) 1, Push S (H.Test π f I i n u))
    {R : ℝ}
    (stable : ∀ (e : V) (a : L) (w : V), ‖e‖ ≤ R → H.len a ≤ n →
      ‖w‖ ≤ 1 / ((n:ℝ) + 1) / 2 →
      ⟪e,H.v a⟫ ≤ -(1 / ((n:ℝ)+1) * ‖e‖) → ‖e + H.v a - w‖ ≤ R)
    (W : List V) (small : ∀ w ∈ W, ‖w‖ ≤ 1 / ((n:ℝ)+1) / 2)
    (i : M) (hi : i ∈ I) (e : V) (he : ‖e‖ ≤ R) :
    Reach S (fun d => ∃ y, Follows H.v {a | H.len a ≤ n} R e W y ∧
      ∃ j ∈ I, i * π d = f y * j) := by
  induction W generalizing i e with
  | nil => exact .inl ⟨1,.nil e,i,hi,by simp⟩
  | cons w ws ih =>
    obtain ⟨u,hu,dir⟩ := opposite e
    refine .inr ((menu i hi u hu).bind fs ?_)
    rintro d ⟨a,j,hj,eq,len,pos⟩
    have bound := stable e a w he len (small _ (by simp)) (dir _ _ pos)
    refine (ih (fun v hv => small _ (List.mem_cons_of_mem w hv)) j hj _ bound).mono ?_
    rintro b ⟨y,path,k,hk,last⟩
    refine ⟨a*y,.cons len bound path,k,hk,?_⟩
    rw [map_mul, ← mul_assoc, eq, mul_assoc, last, map_mul, mul_assoc]

/-- All positions, including those inside the final ball, have positive returns. -/
theorem Geometry.returns [FiniteDimensional ℝ V] (fs : S.Finite) (fi : I.Finite)
    (ni : I.Nonempty) (menu : H.Menu π f I S) :
    ∃ D : Set M, D.Finite ∧ D.Nonempty ∧ D ⊆ Set.range f * I ∧
      ∀ q ∈ Set.range f * I, Push S (fun d => q * π d ∈ D) := by
  obtain ⟨n,h⟩ := H.uniform fs fi menu
  let δ := 1 / ((n:ℝ)+1)
  have pd : 0 < δ := by unfold δ; positivity
  let A := {a | H.len a ≤ n}
  have fa : A.Finite := H.balls _
  obtain ⟨m,upper⟩ := (fa.image fun a => ‖H.v a‖).exists_le
  obtain ⟨R,r,stable⟩ := invariant_ball (V:=V) pd (le_max_left 0 m)
  obtain ⟨k,desc⟩ := H.descent A fa R r (δ/2) (by positivity)
  let D := (f '' {x | H.len x ≤ max k (H.len 1)}) * I
  have near (x) (hx : H.len x ≤ max k (H.len 1)) (i) (hi : i ∈ I) : f x * i ∈ D :=
    Set.mul_mem_mul (mem_image_of_mem _ hx) hi
  obtain ⟨t,ht⟩ := ni
  refine ⟨D, ((H.balls _).image _).mul fi, ⟨_,near _ (le_max_right _ _) t ht⟩,
    Set.mul_subset_mul (Set.image_subset_range _ _) Subset.rfl,?_⟩
  have reduce (x : L) (i : M) (hi : i ∈ I) :
      Reach S (fun d => f x * i * π d ∈ D) := by
    induction x using WellFounded.induction (measure H.len).wf generalizing i with
    | h x ih =>
      by_cases short : H.len x ≤ max k (H.len 1)
      · exact .inl (by simpa using near x short i hi)
      obtain ⟨W,small,drop⟩ := desc x (by omega)
      have path := H.follow fs h (R:=R)
        (fun e a w he ha => stable e (H.v a) w he
          ((upper _ ⟨a,ha,rfl⟩).trans (le_max_right _ _))) W small i hi 0 (by simpa)
      refine path.bind fs ?_
      rintro d ⟨y,follow,j,hj,eq⟩
      refine (ih (x*y) (drop _ follow) _ hj).mono ?_
      intro b hb
      rw [map_mul, ← mul_assoc, mul_assoc (f x) i, eq, ← mul_assoc (f x) (f y), ← map_mul]
      exact hb
  rintro _ ⟨_,⟨x,rfl⟩,i,hi,rfl⟩
  obtain ⟨u,hu,_⟩ := opposite (0:V)
  refine (menu i hi u hu).bind fs ?_
  rintro d ⟨a,j,hj,eq,_⟩
  refine (reduce (x*a) _ hj).mono ?_
  intro b hb
  change f x * i * π (d*b) ∈ D
  rw [map_mul, ← mul_assoc, mul_assoc (f x) i, eq, ← mul_assoc (f x) (f a), ← map_mul]
  exact hb

end Poly
