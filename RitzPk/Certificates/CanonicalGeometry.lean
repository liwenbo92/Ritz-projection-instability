import RitzPk.Geometry.CoreMetrics
import RitzPk.Certificates.Calibration
import RitzPk.Certificates.CopiedEnergy

noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set
variable {d : ℕ}

namespace PhysicalFrameGeometry
variable (G : PhysicalFrameGeometry d)

def completedTrialStage (k n : ℕ) : TrialStage d :=
  affineTrialStage G.outer G.outerBounded k (G.completedMesh n)

theorem parentClosure_compact : IsCompact (closure (G.parent : Set (E d))) := by
  exact (G.outerBounded.subset (subset_closure.trans G.parentCompactInOuter)).isCompact_closure

/-- This record is constructed rather than accepted as a canonical
geometry premise. The trace template is the complete depth-zero mesh
boundary, which equals the full collar boundary at every later depth. -/
theorem canonicalAffineGeometry_exists (hd : 0 < d) (k : ℕ) :
    ∃ κ cm τ : ℝ, 0 < κ ∧ 0 < cm ∧ 0 < τ ∧ τ < 1 ∧
      (∀ i, τ ≤ (G.child i).ratio) ∧
      Nonempty (CanonicalAffineGeometry G.outer G.outerBounded k
        (G.completedTrialStage k) κ cm τ) ∧
      ∀ n, (G.completedMesh n).minDiameter ≤ τ^n*G.capMesh.minDiameter := by
  obtain ⟨κ,hκ,hf,hc,hl⟩ := G.fixedMesh_shape_exists hd
  obtain ⟨cm,hcm,hdf,hdc,hdl⟩ := G.fixedCell_diameter_lower_exists hd
  obtain ⟨τ,i₀,hτ,hτone,hi₀,hratio⟩ := G.child_ratio_minimum
  refine ⟨κ,cm,τ,hκ,hcm,hτ,hτone,hratio,?_,?_⟩
  · refine ⟨{
      template := G.completedMesh 0
      mesh := G.completedMesh
      stageEq := fun _ => rfl
      shape := G.completedMesh_shape hd κ hf hc hl
      fixedBoundary := fun n => G.completedMesh_boundary_eq n 0
      minBound := G.completedMesh_minDiameter_lower cm τ hcm.le hτ.le hτone.le hratio hdf hdc hdl }⟩
  · intro n
    obtain ⟨t,ht⟩ := (G.capMesh.minDiameter_isLeast G.parentNonempty).1
    have h := G.completedMesh_min_le_terminal n (fun _ => i₀) t
    simpa only [wordWeight,hi₀,Finset.prod_const,Finset.card_univ,Fintype.card_fin,ht] using h

end PhysicalFrameGeometry
end RitzPk
