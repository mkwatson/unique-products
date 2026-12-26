module
public import Order.Polycyclic.Reduction.Block

/-! Split a complex character into its positive and orthogonal parts. -/
@[expose] public section
noncomputable section
namespace Poly.Plane
variable {K : Type} [Group K]

abbrev R2 := Euclid (Fin 2)

def coord : R2 ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

def spin (u : ℂ) (h : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := u*z
  invFun z := u⁻¹*z
  left_inv z := inv_mul_cancel_left₀ (norm_ne_zero_iff.mp (by rw [h]; norm_num)) z
  right_inv z := mul_inv_cancel_left₀ (norm_ne_zero_iff.mp (by rw [h]; norm_num)) z
  map_add' _ _ := mul_add _ _ _
  map_smul' r z := by simp; ring
  norm_map' z := by change ‖u*z‖ = _; rw [norm_mul,h,one_mul]

def unit (a : ℂ) := a / (‖a‖ : ℂ)

theorem nz (c : K →* ℂ) (k : K) : c k ≠ 0 := by
  intro e
  have h := map_mul c k k⁻¹
  simp [e] at h

theorem unit_norm (c : K →* ℂ) (k : K) : ‖unit (c k)‖ = 1 := by
  rw [unit,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr (nz c k))]

def turns (c : K →* ℂ) : K →* (R2 ≃ₗᵢ[ℝ] R2) :=
  MonoidHom.mk' (fun k => (coord.trans (spin _ (unit_norm c k))).trans coord.symm) (by
    intro x y
    ext1 z
    change coord.symm (unit (c (x*y)) * coord z) =
      coord.symm (unit (c x) * coord (coord.symm (unit (c y) * coord z)))
    rw [map_mul c,LinearIsometryEquiv.apply_symm_apply,← mul_assoc]
    simp only [unit,norm_mul,Complex.ofReal_mul,div_mul_div_comm])

def rate (c : K →* ℂ) : K →* ℝ := normHom.toMonoidHom.comp c

theorem positive (c : K →* ℂ) (k : K) : 0 < rate c k := norm_pos_iff.mpr (nz c k)

theorem polar (c : K →* ℂ) (k : K) (z : R2) :
    c k * coord z = rate c k • coord (turns c k z) := by
  change c k * coord z = ‖c k‖ • coord (coord.symm (unit (c k) * coord z))
  rw [LinearIsometryEquiv.apply_symm_apply,Complex.real_smul,← mul_assoc,unit,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (nz c k)))]

theorem free (c : K →* ℂ) (non : c ≠ 1) (z : R2) (ne : z ≠ 0)
    (fix : ∀ k, turns c k z = z) : rate c ≠ 1 := by
  intro e
  apply non
  ext1 k
  have neq : coord z ≠ 0 := fun h => ne (coord.injective (h.trans (map_zero _).symm))
  apply mul_right_cancel₀ neq
  rw [polar,e,fix,MonoidHom.one_apply,one_smul,MonoidHom.one_apply,one_mul]

end Poly.Plane
