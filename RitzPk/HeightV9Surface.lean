import RitzPk.HeightV9Local
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace RitzPk.FitV9.Tube.Fold
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter MeasureTheory
open RitzMain.Geometry.AffineInterpolation
open Completion Completion.Geometry Completion.Public Completion.Geometry.Prism
open QualitativeFlow.OriginalTiles
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {O Ω : TopologicalSpace.Opens (E d)}

open QualitativeFlow PersistentReference PersistentFixed
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
variable {R : FixedRealization Ω}

open PolynomialHistory
variable {n m : ℕ} {D O' : TopologicalSpace.Opens (E (n+1))}
  {M : BoundaryFittedMesh O'} {L : Layer D O' M m} {A : Batch D L.G}

open P18 GaugeLevel Presentation Steps
open PolynomialHistory PolynomialHistory.NodalImage PolynomialHistory.V09
variable {q N : ℕ}

namespace Inter
open FullMappedNodal PolynomialNodal
variable (P : Order R.mesh)

variable {f : E d → ℝ} {K : ℝ≥0}

theorem surface (hd : 2 ≤ d) (hq : 0 < q)
    (hl : HasOneSidedLipschitzBoundary (Ω : Set (E d))) (hf : LipschitzWith K f) :
    ∃ (C : ℝ) (U : ℝ≥0), 0 < C ∧ ∀ j,
      LipschitzOnWith U (approx P q j f) (frontier (Ω : Set (E d))) ∧
      ∀ x ∈ frontier (Ω : Set (E d)), ‖approx P q j f x - f x‖ ≤ C * dyadic j := by
  obtain ⟨C,V,hC,h⟩ := local_bounds P (by omega) hq hf
  have hc : IsCompact (frontier (Ω : Set (E d))) :=
    R.mesh.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨U,hU⟩ := SurfaceChart.uniform_selection hl hc V ⟨C+|B|,by positivity⟩
  refine ⟨C,U,hC,?_⟩
  intro j
  let M := (stage P j).mesh
  have cover : frontier (Ω : Set (E d)) ⊆ ⋃ i, (M.T i).cell := by
    rw [← M.cover]; exact frontier_subset_closure
  have err : ∀ x ∈ frontier (Ω : Set (E d)), ‖approx P q j f x - f x‖ ≤ C * dyadic j := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cover hx)
    exact (h j i).2 x hi
  choose g hg he using fun i => (h j i).1.extend_real
  refine ⟨hU M.n _ g ?_ ?_ hg ?_,err⟩
  · exact ((locallyFinite_of_finite (fun i => (M.T i).cell)).continuousOn_iUnion
      (fun i => (M.T i).compactCell.isClosed) (fun i => (h j i).1.continuousOn)).mono cover
  · intro x hx
    change _ ≤ C + |B|
    have hv := (err x hx).trans (mul_le_of_le_one_right hC.le (show dyadic j ≤ 1 by
      unfold dyadic
      exact pow_le_one₀ (by norm_num) (by norm_num)))
    exact (norm_le_norm_sub_add _ (f x)).trans (add_le_add hv ((hB x hx).trans (le_abs_self B)))
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (cover hx)
  exact ⟨i,he i hi⟩

end Inter
end RitzPk.FitV9.Tube.Fold
end
