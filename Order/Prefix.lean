module

public import Order.Fibres

@[expose] public section

namespace Fibres.Chart
open Finset Odd
noncomputable section

variable {G H P I : Type} [Group G] [Group H] [Fintype H]
  [Fintype P] [Nonempty P] [Fintype I] [Nonempty I]
  (C : Chart G H (Vec P))

/-- A replacement in the same fibre using a different right fibre, equal or higher by `size p`. -/
def Better (p : Vec P) (b x b' y : G) :=
  C.π y = C.π x ∧ C.π b' ≠ C.π b ∧ (y = x ∨
    dot p (C.z x) + size p ≤ dot p (C.z y))

omit [Fintype H] in
theorem Better.left {C : Chart G H (Vec P)} {p : Vec P} {b x b' y : G}
    (h : C.Better p b x b' y) (g : G) : C.Better p b (g * x) b' (g * y) := by
  refine ⟨by rw [map_mul, map_mul, h.1], h.2.1, ?_⟩
  rcases h.2.2 with e | u
  · exact .inl (by rw [e])
  right
  rw [C.compose, C.compose, h.1, map_add, map_add]
  omega

/-- Every indexed product admits a replacement in the sense of `Better`. -/
def Good (A : H → I → G) (B : Finset G) (p : Vec P) :=
  ∀ h i b, b ∈ B → ∃ k j c, c ∈ B ∧ C.Better p b (A h i * b) c (A k j * c)

/-- Each row of the array lies in its prescribed fibre. -/
def Covers (A : H → I → G) := ∀ h i, C.π (A h i) = h

/-- Kernel coordinate of the entry taking column `s` to row `k`. -/
def matrix (A : H → I → G) (k s : H) (i : I) := C.w (A (k * s⁻¹) i) s

open scoped Classical in
/-- Lift the matching sums to the fibres selected by the omitted row. -/
def minors (r₀ : H) (A : H → I → G) : Finset G :=
  univ.image fun m : Minor H I => C.r (m.1 r₀) * C.tr (minor (C.matrix A) r₀ m)

open scoped Classical in
omit [Fintype P] [Nonempty P] in
theorem minors_ne (r₀ : H) (A : H → I → G) : (C.minors r₀ A).Nonempty := univ_nonempty.image _

omit [Nonempty I] in
/-- A row pair in the translation table gives a right factor on the group. -/
theorem from_pair (A : H → I → G) (cov : C.Covers A) (r₀ d : H) (nd : d ≠ r₀)
    (p : Vec P) (np : p ≠ 0) (v : Vec P)
    (pair : ∀ s, Paired (C.matrix A r₀ s) (C.matrix A d s) v (dot p) (size p)) :
    C.Good A (C.minors r₀ A) p := by
  classical
  let s (m : Minor H I) := m.1 r₀
  let z := minor (C.matrix A) r₀
  let b (m : Minor H I) := C.r (s m) * C.tr (z m)
  have mem (m) : b m ∈ C.minors r₀ A := mem_image_of_mem _ (mem_univ m)
  have πb (m) : C.π (b m) = s m := by unfold b; rw [map_mul, C.sec, C.ker, mul_one]
  intro h i y hy
  obtain ⟨m, _, rfl⟩ := mem_image.mp hy
  let k := h * s m
  let cell (t) j := A (k * (s t)⁻¹) j * b t
  have tag (t j) : C.π (cell t j) = k := by unfold cell; rw [map_mul, cov, πb, inv_mul_cancel_right]
  have loc (t j) : C.z (cell t j) = C.matrix A k (s t) j + z t := by
    unfold cell b; rw [← mul_assoc, C.right]; rfl
  have orig : cell m i = A h i * b m := by
    unfold cell
    rw [show k * (s m)⁻¹ = h from mul_inv_cancel_right ..]
  change ∃ a j c, c ∈ C.minors r₀ A ∧ C.Better p (b m) (A h i * b m) c (A a j * c)
  rw [← orig]
  obtain ⟨u, ⟨a, t, l, j, ne, e, f⟩, up⟩ := rows (C.matrix A) nd (size_pos np) pair k m i
  have pick : ∃ r i', s r ≠ s m ∧ C.z (cell r i') = u := by
    by_cases eq : s a = s m
    · exact ⟨t, j, fun h => ne (eq.trans h.symm), by rw [loc]; exact f⟩
    exact ⟨a, l, eq, by rw [loc]; exact e⟩
  obtain ⟨r, i', nr, er⟩ := pick
  refine ⟨k * (s r)⁻¹, i', b r, mem r, (tag r i').trans (tag m i).symm, by rwa [πb, πb], ?_⟩
  rcases up with same | up
  · exact .inl (C.ext ((tag r i').trans (tag m i).symm)
      (er.trans (same.trans (loc m i).symm)))
  right
  change _ ≤ dot p (C.z (cell r i'))
  rw [er, loc]
  exact up

variable {J : Type}

/-- Prefix a row by a factor and adjust the row index to keep the target fibre. -/
def extend (A : H → I → G) (f : J → G) (h : H) (t : J × I) :=
  f t.1 * A ((C.π (f t.1))⁻¹ * h) t.2

omit [Fintype H] [Fintype P] [Nonempty P] [Fintype I] [Nonempty I] in
theorem extend_covers {A : H → I → G} (cov : C.Covers A) (f : J → G) :
    C.Covers (C.extend A f) := by
  rintro h ⟨j, i⟩
  rw [extend, map_mul, cov, mul_inv_cancel_left]

omit [Fintype H] [Fintype I] [Nonempty I] in
/-- Prefixes preserve old right factors. In the strict case both
outputs acquire exactly the same extra term in their coordinates. -/
theorem preserve {A : H → I → G} {B : Finset G} {p : Vec P}
    (f : J → G) (h : C.Good A B p) : C.Good (C.extend A f) B p := by
  rintro k ⟨t, i⟩ b hb
  obtain ⟨l, j, c, hc, good⟩ := h ((C.π (f t))⁻¹ * k) i b hb
  refine ⟨C.π (f t) * l, (t, j), c, hc, ?_⟩
  simpa only [extend, inv_mul_cancel_left, mul_assoc] using good.left (f t)

/-- A power of the chosen element followed by translation by `N • v`. -/
def walk (x : G) (v : Vec P) (N i : ℕ) := x ^ i * C.tr (N • v)

omit [Fintype H] [Fintype P] [Nonempty P] in
theorem walk_tag (x : G) (v : Vec P) (N i : ℕ) :
    C.π (C.walk x v N i) = (C.π x) ^ i := by rw [walk, map_mul, map_pow, C.ker, mul_one]

variable (A : H → I → G) (x : G) (v : Vec P)

/-- Matrix coordinate after adjoining the prefix. -/
def entry (N i : ℕ) (k s : H) (j : I) :=
  C.w (C.walk x v N i * A (((C.π x) ^ i)⁻¹ * (k * s⁻¹)) j) s

omit [Fintype H] [Fintype P] [Nonempty P] [Fintype I] [Nonempty I] in
theorem shift_entry (cov : C.Covers A) (N i : ℕ) (k s : H) (j : I) :
    C.entry A x v N (i + 1) (C.π x * k) s j =
      C.entry A x v N i k s j + C.w x k := by
  have t : ((C.π x) ^ (i + 1))⁻¹ * (C.π x * k * s⁻¹) = ((C.π x) ^ i)⁻¹ * (k * s⁻¹) := by
    rw [pow_succ', mul_inv_rev, mul_assoc, mul_assoc (C.π x) k, inv_mul_cancel_left]
  rw [entry, entry, t, show C.walk x v N (i + 1) = x * C.walk x v N i by
    rw [walk, pow_succ', walk, mul_assoc], mul_assoc, C.chain, map_mul, C.walk_tag, cov,
    mul_inv_cancel_left, inv_mul_cancel_right, add_comm]

omit [Fintype H] [Fintype P] [Nonempty P] [Fintype I] [Nonempty I] in
theorem entry_offset (cov : C.Covers A) (N i : ℕ) (k s : H) (j : I) :
    C.entry A x v N i k s j = C.entry A x v 0 i k s j +
      N • C.turn (((C.π x) ^ i)⁻¹ * k) v := by
  unfold Covers at cov
  have e (u : H) (n : ℕ) : C.w (C.tr (n • v)) u = n • C.turn u v := C.turn_nat u n v
  simp only [entry, walk, C.chain, cov, C.ker, one_mul, ← mul_assoc, inv_mul_cancel_right, e]
  rw [zero_smul]
  abel

omit [Nonempty I] in
theorem walk_pair (cov : C.Covers A) {m : ℕ} (period : (C.π x) ^ (m + 1) = 1) :
    ∃ N : ℕ, ∀ r : H, ∀ p : Vec P, p ≠ 0 →
      size p ≤ 2 * dot p (C.turn r v - C.turn (C.π x * r) v) →
      C.Good (C.extend A (fun i : Fin (m + 1) => C.walk x v N i))
        (C.minors r (C.extend A (fun i : Fin (m + 1) => C.walk x v N i))) p := by
  obtain ⟨n, hn⟩ := bounded (fun t : Bool × H × H × I =>
    let r := t.2.1
    let s := t.2.2.1
    let j := t.2.2.2
    if t.1 then C.entry A x v 0 m r s j - C.entry A x v 0 0 r s j
    else C.entry A x v 0 0 (C.π x * r) s j - C.entry A x v 0 1 (C.π x * r) s j)
  let N := 2 * n + 2
  let f (i : Fin (m + 1)) := C.walk x v N i
  let W := C.matrix (C.extend A f)
  have val (k s) (i : Fin (m + 1)) (j : I) : W k s (i, j) = C.entry A x v N i k s j := by
    simp only [W, matrix, extend, f, C.walk_tag, entry]
  refine ⟨N, fun r p np act => ?_⟩
  have pos := size_pos np
  have ne : C.π x ≠ 1 := by
    intro e
    rw [e, one_mul, sub_self, map_zero] at act
    omega
  have mp : 0 < m := by
    by_contra! hm
    exact ne (by simpa [show m = 0 by omega] using period)
  have step (i j : Fin (m + 1)) (h : j.val = i.val + 1) (s) (l : I) :
      W (C.π x * r) s (j, l) = W r s (i, l) + C.w x r := by
    rw [val, val, h]
    exact C.shift_entry A x v cov N i r s l
  have gap {a b : Vec P} (h : dot p (a - b) ≤ n * size p) :
      dot p (a + N • C.turn (C.π x * r) v) + size p ≤ dot p (b + N • C.turn r v) := by
    have g := gain (x := C.turn (C.π x * r) v) h act pos
    rwa [add_comm (C.turn _ _), sub_add_cancel] at g
  apply C.from_pair _ (C.extend_covers cov f) r (C.π x * r) (by simpa using ne) p np (C.w x r)
  intro s
  change Paired (W r s) (W (C.π x * r) s) _ _ _
  constructor
  · rintro ⟨i, l⟩
    by_cases h : i.val < m
    · exact .inl ⟨(⟨i.val + 1, by omega⟩, l), step _ _ rfl s l⟩
    refine .inr ⟨(0, l), ?_⟩
    have eq : ((C.π x) ^ m)⁻¹ = C.π x := by
      rw [inv_eq_iff_mul_eq_one]; rwa [← pow_succ]
    rw [val, val, show i.val = m by omega, Fin.val_zero, C.entry_offset A x v cov,
      C.entry_offset A x v cov N 0, eq, pow_zero, inv_one, one_mul]
    exact gap (hn p np (true, r, s, l))
  · rintro ⟨i, l⟩
    by_cases h : i.val = 0
    · refine .inr ⟨(⟨1, by omega⟩, l), ?_⟩
      rw [val, val, h, C.entry_offset A x v cov, C.entry_offset A x v cov N 1,
        pow_zero, inv_one, one_mul, pow_one, inv_mul_cancel_left]
      exact gap (hn p np (false, r, s, l))
    exact .inl ⟨(⟨i.val - 1, by omega⟩, l), step _ _ (by simp; omega) s l⟩

end

end Fibres.Chart
