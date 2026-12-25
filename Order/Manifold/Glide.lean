module

public import Order.Manifold.Rect

/-! A Klein bottle glide gives two families of equal products with distinct left factors. -/

@[expose] public section

namespace Geo
open Finset
open scoped Pointwise Classical
noncomputable section
variable {G U : Type*} [Group G] [AddCommGroup U] {F : Chart U G}

structure Glide (F : Chart U G) where
  b : G
  w : U
  u : U
  s : U →+ U
  act : ∀ v, b * F.f v = F.f (s v) * b
  sq : b * b = F.f w
  fix : s w = w
  flip : s u = -u

namespace Glide
variable (g : Glide F) {A B : Finset G} {Y : Finset U}

/-- The two outer parities give different left endpoints. -/
def Sep (A : Finset G) :=
  ∀ i j : U, ∀ a ∈ A, ∀ c ∈ A, F.f i * a ≠ F.f j * g.b * c

def e : Bool → U | true => g.u + g.w | false => -g.u
def v : Bool → U | true => g.u | false => -g.u
def l (t : U) (i : Bool) := F.f (g.s (t + g.e i))
def m (t : U) (i : Bool) := F.f (t + g.v i) * g.b
def r (i : Bool) := F.f (g.e i)
def n (i : Bool) := F.f (g.v i) * g.b

def L (Y : Finset U) := Y.biUnion fun t =>
  (univ.image (g.l t)) ∪ (univ.image (g.m t))
def R := (univ.image g.r) ∪ (univ.image g.n)

lemma lm {t : U} (ht : t ∈ Y) (i : Bool) : g.l t i ∈ g.L Y :=
  mem_biUnion.mpr ⟨t, ht, mem_union_left _ (mem_image_of_mem _ (mem_univ i))⟩
lemma mm {t : U} (ht : t ∈ Y) (i : Bool) : g.m t i ∈ g.L Y :=
  mem_biUnion.mpr ⟨t, ht, mem_union_right _ (mem_image_of_mem _ (mem_univ i))⟩
lemma rm (i : Bool) : g.r i ∈ g.R := mem_union_left _ (mem_image_of_mem _ (mem_univ i))
lemma nm (i : Bool) : g.n i ∈ g.R := mem_union_right _ (mem_image_of_mem _ (mem_univ i))

lemma odd (t y : U) (i j : Bool) :
    g.l t i * F.f y * g.n j = g.m y j * F.f t * g.r i := by
  unfold l m n r
  rw [← mul_assoc, ← F.plus, ← F.plus, mul_assoc _ g.b (F.f t), g.act t,
    ← mul_assoc (F.f (y + g.v j)) (F.f (g.s t)) g.b, mul_assoc _ g.b, g.act (g.e i)]
  simp only [← mul_assoc, ← F.plus, map_add]
  congr 2; abel

lemma lr (t y : U) (i j : Bool) :
    g.l t i * F.f y * g.r j =
    F.f (g.s t + y + (g.s (g.e i) + g.e j)) := by
  unfold l r
  rw [← F.plus, ← F.plus, map_add]
  congr 1; abel

lemma mn (t y : U) (i j : Bool) :
    g.m y j * F.f t * g.n i =
    F.f (g.s t + y + (g.v j + g.s (g.v i) + g.w)) := by
  unfold m n
  rw [mul_assoc _ g.b, g.act, ← mul_assoc (F.f (y + g.v j)) (F.f (g.s t)) g.b, mul_assoc _ g.b,
    ← mul_assoc g.b, g.act, mul_assoc _ g.b, g.sq]
  simp only [← F.plus]
  congr 1; abel

lemma even (t y : U) (j : Bool) :
    g.l t (!j) * F.f y * g.r j = g.m y j * F.f t * g.n (!j) := by
  rw [g.lr, g.mn]
  congr 2
  cases j <;> simp [e, v, g.fix, g.flip] <;> abel

def next (Y : Finset U) := Y.biUnion fun t => Y.biUnion fun y =>
  ({g.s t + y, g.s t + y + g.w, g.s t + y + (g.w + g.w)} : Finset U)

lemma pair {t y : U} (ht : t ∈ Y) (hy : y ∈ Y)
    (sep : g.Sep A) (hit : ∀ z ∈ Y, Hit A B (F.f z)) (j : Bool) :
    Twice (g.L Y * A) (B * g.R) (g.l t (!j) * F.f y * g.r j) :=
  cross (hit y hy) (hit t ht) (g.lm ht _) (g.rm _) (g.mm hy _) (g.nm _)
    (sep _ _) (g.even _ _ _)

theorem cover (sep : g.Sep A) (hit : ∀ z ∈ Y, Hit A B (F.f z))
    (old : Guard A B (fun x => ∃ y ∈ Y, x = F.f y)) :
    Guard (g.L Y * A) (B * g.R) (fun x => ∃ y ∈ g.next Y, x = F.f y) := by
  intro a ha b hb
  obtain ⟨l, hl, x, hx, rfl⟩ := mem_mul.mp ha
  obtain ⟨w, hw, r, hr, rfl⟩ := mem_mul.mp hb
  rw [mul_assoc, ← mul_assoc x, ← mul_assoc]
  rcases old _ hx _ hw with d | ⟨y, hy, h⟩
  · exact .inl (d.wrap hl hr)
  rw [h]
  obtain ⟨t, ht, hl⟩ := mem_biUnion.mp hl
  have p := g.pair ht hy sep hit
  have q (i j) := cross (hit y hy) (hit t ht) (g.lm ht i) (g.nm j) (g.mm hy j)
    (g.rm i) (sep _ _) (g.odd t y i j)
  have q' (i j) := cross (hit t ht) (hit y hy) (g.lm hy i) (g.nm j) (g.mm ht j)
    (g.rm i) (sep _ _) (g.odd y t i j)
  rcases mem_union.mp hl with hi | hi <;> obtain ⟨i, _, rfl⟩ := mem_image.mp hi <;>
    rcases mem_union.mp hr with hj | hj <;> obtain ⟨j, _, rfl⟩ := mem_image.mp hj
  · by_cases hij : i = !j
    · subst i; exact .inl (p j)
    right
    rw [g.lr]
    refine ⟨_, mem_biUnion.mpr ⟨_, ht, mem_biUnion.mpr ⟨_, hy, ?_⟩⟩, rfl⟩
    cases i <;> cases j <;> first | contradiction | (simp [e, g.fix, g.flip]; done) |
      (simp [e, g.fix, g.flip]; abel_nf; simp)
  · exact .inl (q i j)
  · rw [← g.odd]; exact .inl (q' j i)
  · by_cases hij : j = !i
    · subst j; rw [← g.even]; exact .inl (g.pair hy ht sep hit i)
    right
    rw [g.mn]
    refine ⟨_, mem_biUnion.mpr ⟨_, hy, mem_biUnion.mpr ⟨_, ht, ?_⟩⟩, rfl⟩
    cases i <;> cases j <;> first | contradiction | simp [v, g.flip]

lemma shift (t y : U) (j : Bool) :
    g.l t (!j) * F.f y * g.r j = F.f (g.s t + y + g.w + (g.v j + g.v j)) := by
  rw [g.lr]
  congr 1
  cases j <;> simp [v, e, g.fix, g.flip] <;> abel

theorem corners {t y : U} (ht : t ∈ Y) (hy : y ∈ Y)
    (sep : g.Sep A) (hit : ∀ z ∈ Y, Hit A B (F.f z)) (j : Bool) :
    Twice (g.L Y * A) (B * g.R) (F.f (g.s t + y + g.w + (g.v j + g.v j))) := by
  rw [← g.shift]; exact g.pair ht hy sep hit j

theorem move {t y : U} (ht : t ∈ Y) (d : Twice A B (F.f y)) (j : Bool) :
    Twice (g.L Y * A) (B * g.R) (F.f (g.s t + y + g.w + (g.v j + g.v j))) := by
  rw [← g.shift]; exact d.wrap (g.lm ht _) (g.rm _)

end Glide
end

end Geo
