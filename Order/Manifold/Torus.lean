module

public import Order.Manifold.Glide

/-! Four repeated outputs suffice to close the table for two twisted interval bundles. -/

@[expose] public section

namespace Geo
open Finset
open scoped Pointwise Classical
noncomputable section
variable {G U : Type*} [Group G] [AddCommGroup U] {F : Chart U G}

def InQuad (y a b c d : U) :=
  ∃ i j k l : ℕ, 0 < i + j + k + l ∧
    i • (y - a) + j • (y - b) + k • (y - c) + l • (y - d) = 0

theorem InQuad.cycle {y a b c d : U} (h : InQuad y a b c d) {R : U → Prop}
    (ha : R a) (hb : R b) (hc : R c) (hd : R d) : Cycle R y := by
  obtain ⟨i, j, k, l, p, e⟩ := h
  refine ⟨List.replicate i (y - a) ++ List.replicate j (y - b) ++
    List.replicate k (y - c) ++ List.replicate l (y - d), ?_, ?_, ?_⟩
  · intro he
    have q := congrArg List.length he
    simp only [List.length_append, List.length_replicate, List.length_nil] at q
    omega
  · simpa only [List.sum_append, List.sum_replicate] using e
  intro z hz
  simp only [List.mem_append, List.mem_replicate] at hz
  rcases hz with (((⟨_, rfl⟩ | ⟨_, rfl⟩)|⟨_, rfl⟩)|⟨_, rfl⟩) <;>
    simp only [sub_sub_cancel, ha, hb, hc, hd]

namespace Glide
variable (g : Glide F) {A B : Finset G} {Y : Finset U}

/-- Relative criterion for attaching a twisted interval bundle.
All the convex hull tests are in the additive group of the boundary. -/
theorem finish (sep : g.Sep A) (hit : ∀ z ∈ Y, Hit A B (F.f z))
    (old : Guard A B (fun x => ∃ y ∈ Y, x = F.f y))
    (hy : Y.Nonempty) (r s : U) (hr : Twice A B (F.f r)) (hs : Twice A B (F.f s))
    (quad : ∀ y ∈ g.next Y, ∃ t ∈ Y,
      InQuad y (g.s t + r + g.w + (g.u + g.u)) (g.s t + r + g.w + (-g.u + -g.u))
               (g.s t + s + g.w + (g.u + g.u)) (g.s t + s + g.w + (-g.u + -g.u))) :
    ¬ UniqueProds G := by
  obtain ⟨z, hz⟩ := hy
  obtain ⟨a, ha, b, hb, _⟩ := hit z hz
  refine padded F _ ⟨_, mul_mem_mul (g.lm hz true) ha⟩ ⟨_, mul_mem_mul hb (g.rm true)⟩
    (g.cover sep hit old) ?_
  intro y h
  obtain ⟨t, ht, c⟩ := quad y h
  exact c.cycle (g.move ht hr true) (g.move ht hr false)
    (g.move ht hs true) (g.move ht hs false)

def core := g.next {0}

theorem baseHit (z : U) (hz : z ∈ g.core) : Hit (g.L {0}) g.R (F.f z) := by
  have ht := mem_singleton_self (0 : U)
  have h : Hit ({1} : Finset G) {1} (F.f 0) :=
    ⟨1, by simp, 1, by simp, by simp [F.zero]⟩
  have hl (i) := h.wrap (g.lm ht i) (g.rm i)
  have hm := h.wrap (g.mm ht true) (g.nm true)
  simp only [core, next, mem_biUnion, mem_singleton, exists_eq_left, mem_insert, map_zero,
    add_zero, zero_add] at hz
  rcases hz with rfl | rfl | rfl
  · simpa [g.lr, e, g.flip, show ({1} : Finset G) = 1 from rfl] using hl false
  · simpa [g.mn, v, g.flip, show ({1} : Finset G) = 1 from rfl] using hm
  · simpa [g.lr, e, g.flip, g.fix, show ({1} : Finset G) = 1 from rfl, add_assoc,
      add_left_comm, add_comm] using hl true

theorem baseGuard (sep : g.Sep {1}) :
    Guard (g.L {0}) g.R (fun x => ∃ z ∈ g.core, x = F.f z) := by
  have h : ∀ z ∈ ({0} : Finset U), Hit ({1} : Finset G) {1} (F.f z) := by
    simp [Hit, F.zero]
  have c : Guard ({1} : Finset G) {1} (fun x => ∃ z ∈ ({0} : Finset U), x = F.f z) := by
    simp [Guard, F.zero]
  simpa only [show ({1} : Finset G) = 1 from rfl, mul_one, one_mul, core] using g.cover sep h c

theorem baseCorner (sep : g.Sep {1}) (j : Bool) :
    Twice (g.L {0}) g.R (F.f (g.w + (g.v j + g.v j))) := by
  have h : ∀ z ∈ ({0} : Finset U), Hit ({1} : Finset G) {1} (F.f z) := by
    simp [Hit, F.zero]
  have ht := mem_singleton_self (0 : U)
  simpa only [show ({1} : Finset G) = 1 from rfl, mul_one, one_mul, map_zero, zero_add]
    using g.corners ht ht sep h j

theorem semiBundle (k : Glide F) (sep : g.Sep {1}) (sep' : k.Sep (g.L {0}))
    (quad : ∀ y ∈ k.next g.core,
      InQuad y (g.w + (g.u + g.u) + k.w + (k.u + k.u)) (g.w + (g.u + g.u) + k.w + (-k.u + -k.u))
        (g.w + (-g.u + -g.u) + k.w + (k.u + k.u)) (g.w + (-g.u + -g.u) + k.w + (-k.u + -k.u))) :
    ¬ UniqueProds G := by
  have h : (0 : U) ∈ g.core := by simp [core, next]
  refine k.finish sep' g.baseHit (g.baseGuard sep) ⟨_, h⟩ _ _
    (g.baseCorner sep true) (g.baseCorner sep false) ?_
  intro y hy
  exact ⟨0, h, by simpa [v] using quad y hy⟩

end Glide
end

end Geo
