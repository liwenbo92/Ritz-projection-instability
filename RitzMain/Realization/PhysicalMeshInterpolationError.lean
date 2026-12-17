import RitzMain.Realization.InradiusBarycentricDerivative
import RitzMain.Realization.PhysicalMeshNodalInterpolation
import RitzMain.Realization.FiniteClosedPieceSegmentBound
import RitzMain.Geometry.FiniteComplexPhysicalShape

/-! Uniform value and Lipschitz errors for scalar P1 interpolation on the
actual physical convex carrier of a finite simplicial complex. -/
set_option autoImplicit false
open Set Metric RitzMain.Analysis RitzMain.Analysis.Sobolev
open scoped BigOperators NNReal

namespace RitzMain.Geometry
noncomputable section

open AffineInterpolation

/-- The constants depend on the dimension, the physical shape bound, the
upper diameter factor and the Lipschitz constant of the true derivative. -/
theorem simplicialNodalInterpolant_error {d : ℕ}
    (K : _root_.Geometry.SimplicialComplex ℝ (E d)) (hfinite : K.faces.Finite)
    {P : Set (E d)} (hP : Convex ℝ P) (hinterior : (interior P).Nonempty)
    (hspace : K.space = P) {Γ C D H : ℝ≥0}
    (hshape : fullFacePhysicalShapeBound d K Γ)
    (hdiam : ∀ s ∈ K.faces, s.card = d + 1 →
      diam (convexHull ℝ (s : Set (E d))) ≤ (D : ℝ) * (H : ℝ))
    {ρ : E d → ℝ} (hρ : ContDiff ℝ 2 ρ) (hρ' : LipschitzWith C (fderiv ℝ ρ)) :
    LipschitzOnWith (((d + 1 : ℕ) : ℝ≥0) * Γ * C * D * H)
      (simplicialNodalInterpolant K ρ - ρ) P ∧
    ∀ x ∈ P, |simplicialNodalInterpolant K ρ x - ρ x| ≤ (↑(C * D ^ 2 * H ^ 2) : ℝ) := by
  letI : Fintype (simplicialTopCells K) := (simplicialTopCells_finite K hfinite).fintype
  let b := fullPhysicalCellBasis K
  let T := simplicialTopCellHull K
  let ε := simplicialNodalInterpolant K ρ - ρ
  let L : ℝ≥0 := ((d + 1 : ℕ) : ℝ≥0) * Γ * C * D * H
  have hcover : P = ⋃ s, T s := physicalCellHulls_cover_convex_carrier K hfinite hP hinterior hspace
  have hdiff : Differentiable ℝ ρ := hρ.differentiable (by norm_num)
  have hcont : ContinuousOn ε P :=
    (simplicialNodalInterpolant_continuousOn K ρ hfinite hP hinterior hspace).sub
      hρ.continuous.continuousOn
  have hvertexDist (s : simplicialTopCells K) {x : E d} (hx : x ∈ T s) (i : ↥s.val) :
      ‖b s i - x‖ ≤ diam (T s) := by
    have hv : b s i ∈ T s := subset_convexHull ℝ _ i.property
    simpa only [dist_eq_norm] using
      Metric.dist_le_diam_of_mem (simplicialTopCellHull_isBounded K s) hv hx
  have hcellDeriv : ∀ s x, x ∈ T s → ∃ A : E d →L[ℝ] ℝ,
      HasFDerivWithinAt ε A (T s) x ∧ ‖A‖ ≤ (L : ℝ) := by
    intro s x hx
    let p := nodal (b s) (ρ ∘ b s)
    have hp : HasFDerivAt (p : E d → ℝ) (fderiv ℝ p x) x :=
      (nodal_hasFDerivAt (b s) (ρ ∘ b s) x).differentiableAt.hasFDerivAt
    refine ⟨fderiv ℝ p x - fderiv ℝ ρ x, ?_, ?_⟩
    · apply ((hp.sub (hdiff x).hasFDerivAt).hasFDerivWithinAt (s := T s)).congr' _ hx
      intro y hy
      change simplicialNodalInterpolant K ρ y - ρ y = p y - ρ y
      rw [simplicialNodalInterpolant_on_cell K ρ s hy]
    · have hT : convexHull ℝ (range (b s)) = T s := by
        rw [show range (b s) = (s.val : Set (E d)) from fullPhysicalCellBasis_range K s]
        rfl
      have hg := hshape s.val s.property.1 s.property.2
      have hcoord : (∑ i, ‖coordDerivative (b s) i‖) * diam (T s) ≤
          ((d + 1 : ℕ) : ℝ) * (Γ : ℝ) := by
        have ht := sum_coordDerivative_mul_diam_le_of_shape (b s) (Γ := (Γ : ℝ))
          (by rw [hT]; exact hg.1) (by rw [hT]; exact hg.2)
        simpa only [hT, Fintype.card_coe, s.property.2] using ht
      have hlocal := nodal_fderiv_error_le_linear_scale (S := Set.univ)
        (convex_univ : Convex ℝ (Set.univ : Set (E d))) (fun y _ => hdiff y)
        hρ'.lipschitzOnWith (b s) (fun _ => mem_univ _)
        (by rwa [hT]) Metric.diam_nonneg (hvertexDist s hx) hcoord
      calc
        ‖fderiv ℝ p x - fderiv ℝ ρ x‖ ≤
            (((d + 1 : ℕ) : ℝ) * (Γ : ℝ)) * (C : ℝ) * diam (T s) := hlocal
        _ ≤ (((d + 1 : ℕ) : ℝ) * (Γ : ℝ)) * (C : ℝ) * ((D : ℝ) * (H : ℝ)) :=
          mul_le_mul_of_nonneg_left (hdiam s.val s.property.1 s.property.2) (by positivity)
        _ = (L : ℝ) := by
          dsimp [L]
          push_cast
          ring
  refine ⟨LipschitzOnWith.of_dist_le_mul ?_, ?_⟩
  · intro x hx y hy
    exact dist_image_le_of_closed_piece_derivatives_on_segment T ε
      (fun s => (simplicialTopCellHull_isCompact K s).isClosed) hcover.subset hcont hcellDeriv
      (hP.segment_subset hx hy)
  · intro x hx
    rw [hcover] at hx
    obtain ⟨s, hs⟩ := mem_iUnion.mp hx
    rw [simplicialNodalInterpolant_on_cell K ρ s hs, ← Real.norm_eq_abs]
    have hb : x ∈ convexHull ℝ (range (b s)) := by
      rwa [show range (b s) = (s.val : Set (E d)) from fullPhysicalCellBasis_range K s]
    calc
      _ ≤ (C : ℝ) * diam (T s) ^ 2 :=
        nodal_error_le_quadratic (S := Set.univ)
          (convex_univ : Convex ℝ (Set.univ : Set (E d))) (fun y _ => hdiff y)
          hρ'.lipschitzOnWith (b s) (fun _ => mem_univ _) hb
          Metric.diam_nonneg (hvertexDist s hs)
      _ ≤ (C : ℝ) * ((D : ℝ) * (H : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ Metric.diam_nonneg (by positivity)).2
          (hdiam s.val s.property.1 s.property.2)) C.coe_nonneg
      _ = (↑(C * D ^ 2 * H ^ 2) : ℝ) := by push_cast; ring

end
end RitzMain.Geometry
