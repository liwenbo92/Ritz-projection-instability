import RitzPk.Interface.MatchedFieldAssembly
import RitzPk.Interface.TraceGauge
import RitzPk.Polynomial.AffineSubstitution

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set

variable {d : ℕ} {ι : Type*}

theorem cellAffine_inverse_at_map
    (F : E d → E d) (cells : ι → Set (E d))
    (A : ι → E d ≃ᵃ[ℝ] E d) (hA : ∀ i, EqOn F (A i) (cells i))
    (i : ι) {x : E d} (hx : x ∈ cells i) :
    (A i).symm (F x) = x := by
  rw [hA i hx, (A i).symm_apply_apply]

/-- All polynomial degrees, including every trace and bubble mode, are
transported by actual affine substitution on their own cell. -/
def piecewiseAffineMatchedEquiv
    (F : E d → E d) (hF : Function.Injective F)
    (degree : ι → ℕ) (cells : ι → Set (E d))
    (A : ι → E d ≃ᵃ[ℝ] E d) (hA : ∀ i, EqOn F (A i) (cells i)) :
    matchedLocalPk degree cells ≃ₗ[ℝ]
      matchedLocalPk degree (fun i => F '' cells i) where
  toFun u := ⟨fun i =>
    ⟨fun x => (u.val i).val ((A i).symm x),
      totalDegree_comp_affine (u.val i).property (A i).symm.toAffineMap⟩, by
      intro i j x hi hj
      obtain ⟨a, ha, rfl⟩ := hi
      obtain ⟨b, hb, hba⟩ := hj
      have hab : b = a := hF hba
      subst b
      change (u.val i).val ((A i).symm (F a)) =
        (u.val j).val ((A j).symm (F a))
      rw [cellAffine_inverse_at_map F cells A hA i ha,
        cellAffine_inverse_at_map F cells A hA j hb]
      exact u.property i j a ha hb⟩
  invFun u := ⟨fun i =>
    ⟨fun x => (u.val i).val (A i x),
      totalDegree_comp_affine (u.val i).property (A i).toAffineMap⟩, by
      intro i j x hi hj
      change (u.val i).val (A i x) = (u.val j).val (A j x)
      rw [← hA i hi, ← hA j hj]
      exact u.property i j (F x) (mem_image_of_mem F hi) (mem_image_of_mem F hj)⟩
  left_inv u := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    funext x
    change (u.val i).val ((A i).symm (A i x)) = (u.val i).val x
    rw [(A i).symm_apply_apply]
  right_inv u := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    funext x
    change (u.val i).val (A i ((A i).symm x)) = (u.val i).val x
    rw [(A i).apply_symm_apply]
  map_add' u v := by ext i x; rfl
  map_smul' r u := by ext i x; rfl

@[simp] theorem piecewiseAffineMatchedEquiv_value
    (F : E d → E d) (hF : Function.Injective F)
    (degree : ι → ℕ) (cells : ι → Set (E d))
    (A : ι → E d ≃ᵃ[ℝ] E d) (hA : ∀ i, EqOn F (A i) (cells i))
    (u : matchedLocalPk degree cells) (i : ι) {x : E d} (hx : x ∈ cells i) :
    ((piecewiseAffineMatchedEquiv F hF degree cells A hA u).val i).val (F x) =
      (u.val i).val x := by
  change (u.val i).val ((A i).symm (F x)) = _
  rw [cellAffine_inverse_at_map F cells A hA i hx]

@[simp] theorem piecewiseAffineMatchedEquiv_symm_value
    (F : E d → E d) (hF : Function.Injective F)
    (degree : ι → ℕ) (cells : ι → Set (E d))
    (A : ι → E d ≃ᵃ[ℝ] E d) (hA : ∀ i, EqOn F (A i) (cells i))
    (u : matchedLocalPk degree (fun i => F '' cells i))
    (i : ι) {x : E d} (hx : x ∈ cells i) :
    (((piecewiseAffineMatchedEquiv F hF degree cells A hA).symm u).val i).val x =
      (u.val i).val (F x) := by
  change (u.val i).val (A i x) = _
  rw [← hA i hx]

/-- The chosen affine representative outside a cell cannot change the
transported physical field on the actual image cells. -/
theorem piecewiseAffineMatchedEquiv_glued_value
    (F : E d → E d) (hF : Function.Injective F)
    (degree : ι → ℕ) (cells : ι → Set (E d))
    (A : ι → E d ≃ᵃ[ℝ] E d) (hA : ∀ i, EqOn F (A i) (cells i))
    (u : matchedLocalPk degree cells) {x : E d}
    (hx : x ∈ ⋃ i, cells i) :
    gluedPk (piecewiseAffineMatchedEquiv F hF degree cells A hA u) (F x) =
      gluedPk u x := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  rw [gluedPk_on_cell _ i (mem_image_of_mem F hi),
    piecewiseAffineMatchedEquiv_value F hF degree cells A hA u i hi,
    gluedPk_on_cell u i hi]

variable [Fintype ι]

/-- Only the common root anchor is quotiented. Raw values at every other
root/child point remain available through the preceding value identity. -/
def piecewiseAffineGaugeEquiv
    (F : E d → E d) (hF : Function.Injective F)
    (degree : ι → ℕ) (cells : ι → Set (E d))
    (A : ι → E d ≃ᵃ[ℝ] E d) (hA : ∀ i, EqOn F (A i) (cells i))
    (i₀ : ι) (x₀ : E d) (hx₀ : x₀ ∈ cells i₀) :
    fieldGauge degree cells i₀ x₀ ≃ₗ[ℝ]
      fieldGauge degree (fun i => F '' cells i) i₀ (F x₀) where
  toFun u := ⟨piecewiseAffineMatchedEquiv F hF degree cells A hA u.val, by
    change ((piecewiseAffineMatchedEquiv F hF degree cells A hA u.val).val i₀).val
      (F x₀) = 0
    rw [piecewiseAffineMatchedEquiv_value F hF degree cells A hA u.val i₀ hx₀]
    exact u.property⟩
  invFun u := ⟨(piecewiseAffineMatchedEquiv F hF degree cells A hA).symm u.val, by
    change (((piecewiseAffineMatchedEquiv F hF degree cells A hA).symm u.val).val i₀).val
      x₀ = 0
    rw [piecewiseAffineMatchedEquiv_symm_value F hF degree cells A hA u.val i₀ hx₀]
    exact u.property⟩
  left_inv u := by
    apply Subtype.ext
    exact (piecewiseAffineMatchedEquiv F hF degree cells A hA).symm_apply_apply u.val
  right_inv u := by
    apply Subtype.ext
    exact (piecewiseAffineMatchedEquiv F hF degree cells A hA).apply_symm_apply u.val
  map_add' u v := by
    apply Subtype.ext
    exact (piecewiseAffineMatchedEquiv F hF degree cells A hA).map_add u.val v.val
  map_smul' r u := by
    apply Subtype.ext
    exact (piecewiseAffineMatchedEquiv F hF degree cells A hA).map_smul r u.val

@[simp] theorem piecewiseAffineGaugeEquiv_value
    (F : E d → E d) (hF : Function.Injective F)
    (degree : ι → ℕ) (cells : ι → Set (E d))
    (A : ι → E d ≃ᵃ[ℝ] E d) (hA : ∀ i, EqOn F (A i) (cells i))
    (i₀ : ι) (x₀ : E d) (hx₀ : x₀ ∈ cells i₀)
    (u : fieldGauge degree cells i₀ x₀) (i : ι) {x : E d} (hx : x ∈ cells i) :
    ((piecewiseAffineGaugeEquiv F hF degree cells A hA i₀ x₀ hx₀ u).val.val i).val
      (F x) = (u.val.val i).val x :=
  piecewiseAffineMatchedEquiv_value F hF degree cells A hA u.val i hx

end RitzPk.Completion
