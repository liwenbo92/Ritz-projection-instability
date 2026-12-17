import RitzPk.Completion.Public.CommonInputAdmission

/-! The prescribed joins, and the exact squared energy requirement, are
explicit. A later choice of different joins is not permitted in the
pointwise conclusion. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzPk.Completion.Inputs Set
open scoped Topology
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {q : ℕ}
  {P : BoundaryPresentation Ω q} {hd : 2 ≤ d} {ell ε : ℝ}

/-- I05 fixes the complete q-presentation before selecting its one
reconstructed affine core and U. It does not coordinate unrelated
presentations for different q. The reconstructed realization, rather
than arbitrary old curved volume maps, supplies the protected core. -/
def PresentationCommonInput (q : ℕ) (P : BoundaryPresentation Ω q)
    (hd : 2 ≤ d) (ell ε : ℝ) : Prop :=
  ∃ joins : P.MixedJoins q,
  ∃ B : TopologicalSpace.Opens (E d), ∃ hΩB : Ω ≤ B,
    Bornology.IsBounded (B : Set (E d)) ∧
    ∃ R : RegularAffineCoreRealization Ω q,
    Nonempty (BoundaryTraceRefinement P R.toAffineCoreRealization.toFixedRealization) ∧
    ∃ U : CommonInput Ω ε,
      tsupport U.value ⊆ R.core ∧
      ∀ k : ℕ, 1 ≤ k → ∃ c γ : ℝ, 0 < c ∧ 1 < γ ∧
        ∃ C : StructuralConstants d B, ∃ G : PolynomialGeometryConstants,
          C.signal = c ∧ C.growth = γ ∧
          tsupport U.value ⊆ C.support ∧ C.support ⊆ R.core ∧
          ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
          ∃ F : StrongFamily B k hd .nonnegative C ell Λ ν,
            FixedInputGrowth F (H01_inclusion hΩB U.u) ∧
            ∃ X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F,
              X.original = R.toAffineCoreRealization.toFixedRealization ∧
              X.originalSeams = joins.selected ∧ Nonempty (SharpPolynomialRates X G) ∧
              Nonempty (MovingReferenceHistory X) ∧
              ∀ J, H01_inclusion (F.inner J) ((X.transport J).map U.u) =
                H01_inclusion hΩB U.u

def SelectedPresentationInput (q : ℕ) (P : BoundaryPresentation Ω q)
    (joins : P.MixedJoins q) (hd : 2 ≤ d) (ell ε : ℝ) : Prop :=
  ∃ B : TopologicalSpace.Opens (E d), ∃ hΩB : Ω ≤ B,
    Bornology.IsBounded (B : Set (E d)) ∧
    ∃ R : RegularAffineCoreRealization Ω q,
    Nonempty (BoundaryTraceRefinement P R.toAffineCoreRealization.toFixedRealization) ∧
    ∃ U : CommonInput Ω ε,
      ‖H01_gradient Ω U.u‖ < ε ∧ ‖H01_gradient Ω U.u‖^2 ≤ (min 1 ε)^2/9 ∧
      tsupport U.value ⊆ R.core ∧
      ∀ k : ℕ, 1 ≤ k → ∃ c γ : ℝ, 0 < c ∧ 1 < γ ∧
        ∃ C : StructuralConstants d B, ∃ G : PolynomialGeometryConstants,
          C.signal = c ∧ C.growth = γ ∧
          tsupport U.value ⊆ C.support ∧ C.support ⊆ R.core ∧
          ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
          ∃ F : StrongFamily B k hd .nonnegative C ell Λ ν,
            FixedInputGrowth F (H01_inclusion hΩB U.u) ∧
            ∃ X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F,
              X.original = R.toAffineCoreRealization.toFixedRealization ∧
              X.originalSeams = joins.selected ∧ Nonempty (SharpPolynomialRates X G) ∧
              Nonempty (MovingReferenceHistory X) ∧
              ∀ J, H01_inclusion (F.inner J) ((X.transport J).map U.u) =
                H01_inclusion hΩB U.u

theorem SelectedPresentationInput.forget {joins : P.MixedJoins q}
    (h : SelectedPresentationInput q P joins hd ell ε) :
    PresentationCommonInput q P hd ell ε := by
  obtain ⟨B,hΩB,hB,R,hR,U,_,_,hU,hk⟩ := h
  exact ⟨joins,B,hΩB,hB,R,hR,U,hU,hk⟩

/-- The degree, witness and normal data may have different descriptions,
but the actual selected seam set must be the same. -/
theorem SelectedPresentationInput.congr_selected {J J' : P.MixedJoins q}
    (h : SelectedPresentationInput q P J hd ell ε) (heq : J.selected = J'.selected) :
    SelectedPresentationInput q P J' hd ell ε := by
  unfold SelectedPresentationInput at h ⊢
  rw [← heq]
  exact h

/-- Calling the existential version with a smaller energy request gives
the numerical budget. This alone cannot prescribe which joins it used. -/
theorem I05_energy_reduction (hε : 0 < ε)
    (h : PresentationCommonInput q P hd ell (min 1 ε / 3)) :
    ∃ J : P.MixedJoins q, SelectedPresentationInput q P J hd ell ε := by
  obtain ⟨J,B,hΩB,hB,R,hR,V,hs,hk⟩ := h
  have hv : ‖H01_gradient Ω V.u‖ < ε := by linarith [V.energy,min_le_right (1:ℝ) ε]
  let U : CommonInput Ω ε := { V with energy := hv.le }
  have hsq : ‖H01_gradient Ω V.u‖^2 ≤ (min 1 ε)^2/9 := by
    have hh := pow_le_pow_left₀ (norm_nonneg (H01_gradient Ω V.u)) V.energy 2
    linarith
  exact ⟨J,B,hΩB,hB,R,hR,U,hv,hsq,hs,hk⟩

theorem I05_fixed_seams_of_unique (J : P.MixedJoins q)
    (unique : ∀ J' : P.MixedJoins q, J'.selected = J.selected)
    (hε : 0 < ε) (h : PresentationCommonInput q P hd ell (min 1 ε / 3)) :
    SelectedPresentationInput q P J hd ell ε := by
  obtain ⟨J',h'⟩ := I05_energy_reduction hε h
  exact h'.congr_selected (unique J')

end RitzPk.Completion.Public
