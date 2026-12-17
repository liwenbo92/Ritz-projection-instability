import RitzPk.Completion.Core.CompleteNodalFaces
import RitzPk.Completion.Geometry.FixedChartTopology
import RitzPk.Completion.Inputs.FixedRealizationCatalogueProducer
import RitzPk.Completion.Geometry.CellwiseLift
import RitzPk.Completion.Core.PersistentFixedFamily
import RitzPk.Polynomial.AffineSubstitution

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzPk.Completion.Inputs Set
open scoped Topology NNReal Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem identity_fixed_realization (M : BoundaryFittedMesh Ω)
    (hne : (Ω : Set (E d)).Nonempty) :
    ∃ R : FixedRealization Ω, ∀ i, (R.mesh.T i).forward = id := by
  let F := Homeomorph.refl (E d)
  have hF : F '' (Ω : Set (E d)) = (Ω : Set (E d)) := by
    change id '' (Ω : Set (E d)) = _
    simp
  have hK : LipschitzWith 1 F := LipschitzWith.id
  have hJ : LipschitzWith 1 F.symm := LipschitzWith.id
  let P : ∀ s : simplicialTopCells M.complex,
      Geometry.CellwiseLift.Chart 1 F (simplicialTopCellHull M.complex s) :=
    fun _ => ⟨id,Set.univ,isOpen_univ,Set.subset_univ _,contDiff_id.contDiffOn,
      fun _ _ => rfl⟩
  exact ⟨Geometry.CellwiseLift.fixed M hne F hF hK hJ P, fun _ => rfl⟩

theorem identity_refinement_affine {R : FixedRealization Ω}
    (hid : ∀ i, (R.mesh.T i).forward = id) {N : MappedMesh Ω}
    (S : FixedRefinement R N) : ∀ i, N.WholeMapAffine i := by
  intro i
  have h := S.forwardIdentity i
  rw [hid (S.parent i)] at h
  exact ⟨S.reference i,h⟩

end RitzPk.Completion.Public
