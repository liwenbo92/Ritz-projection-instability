import RitzPk.CompactInterpolationAssembly
import RitzPk.CompactInterpolationLattice

/-!
# The ambient error on a finite mixed mesh

A segment can meet curved inactive cells infinitely often. The finite
closed-cover derivative theorem gives an ambient Lipschitz estimate
without requiring a finite list of crossings. On every inactive cell the
error is exactly zero and has zero within-cell derivative.
-/

noncomputable section
set_option autoImplicit false

namespace RitzPk.CompactInterpolation
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open Set Metric Filter Completion Completion.Public
open scoped Classical Topology NNReal

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {M : MappedMesh Ω} {f : E d → ℝ} {K : Set (E d)} {κ C : ℝ}

theorem max_nonneg (M : MappedMesh Ω) : 0 ≤ M.maxDiameter :=
  diam_nonneg.trans (IntrinsicHost.cell_diameter_le_maximum M ⟨0,M.nPos⟩)

theorem active_error (hl : LocalAffine M K κ) (hC : 0 ≤ C)
    (he : CellEstimate k f κ C) (i : Fin M.n) (hi : ((M.T i).cell ∩ K).Nonempty)
    {x : E d} (hx : x ∈ (M.T i).cell) :
    ‖f x - (piece M k f i).val x‖ ≤ C * M.maxDiameter ^ (k+1) ∧
    ‖fderiv ℝ f x - fderiv ℝ (piece M k f i).val x‖ ≤ C * M.maxDiameter ^ k := by
  have ha := hl.affine i hi
  have hshape := hl.shape i hi
  have h := he (AvailableHost.physicalBasis M i ha) (M.T i).cell
    (AvailableHost.physicalBasis_hull M i ha) (M.T i).compactCell.isBounded
    hshape.1 hshape.2 x hx
  have hdiam (n : ℕ) : C * diam (M.T i).cell ^ n ≤ C * M.maxDiameter ^ n :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ diam_nonneg (IntrinsicHost.cell_diameter_le_maximum M i) n) hC
  rw [piece_affine M k f i ha]
  exact ⟨h.1.trans (hdiam _), h.2.trans (hdiam _)⟩

theorem error_uniform (hk : 1 ≤ k) (hl : LocalAffine M K κ) (hs : Protected M f K)
    (hfK : tsupport f ⊆ K) (hKΩ : K ⊆ (Ω : Set (E d))) (hC : 0 ≤ C)
    (he : CellEstimate k f κ C) (x : E d) :
    ‖(f - interpolant M k f) x‖ ≤ C * M.maxDiameter ^ (k+1) := by
  by_cases hx : x ∈ K
  · obtain ⟨i,hi⟩ := IntrinsicHost.cell_through_point M (hKΩ hx)
    rw [Pi.sub_apply,interpolant_on_cell hk hl hs i hi]
    exact (active_error hl hC he i ⟨x,hi,hx⟩ hi).1
  · rw [error_zero_outside hk hs hfK hx,Pi.zero_apply,norm_zero]
    exact mul_nonneg hC (pow_nonneg (max_nonneg M) _)

theorem error_lipschitz (hk : 1 ≤ k) (hf : Differentiable ℝ f)
    (hl : LocalAffine M K κ) (hs : Protected M f K)
    (hfK : tsupport f ⊆ K) (hKΩ : K ⊆ (Ω : Set (E d))) (hC : 0 ≤ C)
    (he : CellEstimate k f κ C) :
    LipschitzWith (⟨C * M.maxDiameter ^ k, mul_nonneg hC (pow_nonneg (max_nonneg M) _)⟩ : ℝ≥0)
      (f - interpolant M k f) := by
  let err := f - interpolant M k f
  let L : ℝ≥0 := ⟨C * M.maxDiameter ^ k, mul_nonneg hC (pow_nonneg (max_nonneg M) _)⟩
  let cells : Option (Fin M.n) → Set (E d)
    | none => (Ω : Set (E d))ᶜ
    | some i => (M.T i).cell
  have hclosed : ∀ i, IsClosed (cells i) := by
    intro i
    cases i with
    | none => exact Ω.isOpen.isClosed_compl
    | some i => exact (M.T i).compactCell.isClosed
  have hcover : (univ : Set (E d)) ⊆ ⋃ i, cells i := by
    intro x _
    by_cases hx : x ∈ (Ω : Set (E d))
    · obtain ⟨i,hi⟩ := IntrinsicHost.cell_through_point M hx
      exact mem_iUnion.mpr ⟨some i,hi⟩
    · exact mem_iUnion.mpr ⟨none,hx⟩
  have hcont : Continuous err := hf.continuous.sub (interpolant_continuous hk hl hs hKΩ)
  have hderiv : ∀ i x, x ∈ cells i → ∃ A : E d →L[ℝ] ℝ,
      HasFDerivWithinAt err A (cells i) x ∧ ‖A‖ ≤ (L : ℝ) := by
    intro i x hx
    by_cases ha : (cells i ∩ K).Nonempty
    · cases i with
      | none =>
        obtain ⟨y,hy,hyK⟩ := ha
        exact (hy (hKΩ hyK)).elim
      | some i =>
        let p := (piece M k f i).val
        have hp : DifferentiableAt ℝ p x :=
          (PolynomialNodal.top_polynomial (piece M k f i).property).differentiable (by simp) x
        refine ⟨fderiv ℝ f x - fderiv ℝ p x,?_,(active_error hl hC he i ha hx).2⟩
        apply (((hf x).hasFDerivAt.sub hp.hasFDerivAt).hasFDerivWithinAt
          (s := (M.T i).cell)).congr' _ hx
        intro y hy
        change f y - interpolant M k f y = f y - p y
        rw [interpolant_on_cell hk hl hs i hy]
    · refine ⟨0,?_,by simpa only [norm_zero] using L.coe_nonneg⟩
      apply (hasFDerivWithinAt_const (0 : ℝ) x (cells i)).congr' _ hx
      intro y hy
      exact error_zero_outside hk hs hfK (show y ∉ K from fun hyK => ha ⟨y,hy,hyK⟩)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact dist_image_le_of_closed_piece_derivatives_on_segment cells err hclosed hcover
    hcont.continuousOn hderiv (subset_univ _)

end RitzPk.CompactInterpolation
