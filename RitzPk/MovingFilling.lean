import RitzPk.MovingBack
import RitzPk.MovingPatch

/-!
# The physical filling and the actual fixed-host replacement agree

Every top cell of the physical filling is identified by its original
vertex set. The returned triangulation only reparametrizes that cell.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularPhysical.Moving
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement Geometry Geometry.PersistentFixed
open Geometry.PersistentFrozen Geometry.SuppliedFamily AvailableHost
open Set Metric MeasureTheory
open scoped Classical

namespace Back
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} (R : FixedRealization Ω)
  {i : Fin R.mesh.n} (ha : R.mesh.WholeMapAffine i) (N : BoundaryFittedMesh (hostOpen R.mesh i))

def place (s : simplicialTopCells N.complex) : Fin (FixedHost.mesh R i (mesh ha N)).n :=
  FixedHost.insertedIndex R i (mesh ha N) (Host.referenceAffineTopCell (back ha) N s)

theorem place_affine (s : simplicialTopCells N.complex) :
    (FixedHost.mesh R i (mesh ha N)).WholeMapAffine (place R ha N s) := by
  let t := Host.referenceAffineTopCell (back ha) N s
  refine ⟨(chartEquiv R.mesh i ha).toAffineMap,?_⟩
  have heq : (FixedHost.mesh R i (mesh ha N)).T (place R ha N s) =
      FixedHost.insertedCell R i (mesh ha N) t := FixedHost.inserted_cell _ _ _ _
  rw [heq]
  exact (chartEquiv_forward R.mesh i ha).mono (FixedHost.referenceCarrier_subset R i (mesh ha N) t)

theorem place_cell (s : simplicialTopCells N.complex) :
    ((FixedHost.mesh R i (mesh ha N)).T (place R ha N s)).cell =
      simplicialTopCellHull N.complex s := by
  let t := Host.referenceAffineTopCell (back ha) N s
  have heq : (FixedHost.mesh R i (mesh ha N)).T (place R ha N s) =
      FixedHost.insertedCell R i (mesh ha N) t := FixedHost.inserted_cell _ _ _ _
  rw [heq]
  change (R.mesh.T i).forward '' simplicialTopCellHull
    (Host.referenceAffineMesh (back ha) N).complex (Host.referenceAffineTopCell (back ha) N s) = _
  rw [Host.referenceAffineTopCell_hull,← Set.image_comp]
  have hh : simplicialTopCellHull N.complex s ⊆ (R.mesh.T i).cell :=
    ((N.complex.convexHull_subset_space s.property.1).trans_eq N.carrier_eq).trans
      (closure_minimal interior_subset (R.mesh.T i).compactCell.isClosed)
  have hc : EqOn ((R.mesh.T i).forward ∘ back ha) id (simplicialTopCellHull N.complex s) := by
    intro x hx
    rw [Function.comp_apply,back,← chartEquiv_inverse R.mesh i ha (hh hx)]
    exact (R.mesh.T i).rightInverse (hh hx)
  exact hc.image_eq.trans (image_id _)
end Back

variable {n k : ℕ} {Ω : TopologicalSpace.Opens (E (n+1))}
  {S : EnclosedSeed (n+1) k} {hk : 0 < k} {I : S.CanonicalInputs hk} {R : FixedRealization Ω}
  {i : Fin R.mesh.n} {ha : R.mesh.WholeMapAffine i} {c : E (n+1)}
  {ρ a b κ : ℝ} {hρ : 0 < ρ} {N : ℕ} {hH : 0 < diam (R.mesh.T i).cell}
  (F : S.AvailableHostFilling hk I R.mesh i ha c ρ a b κ hρ N hH)

def returnedCopy (j : ℕ) :
    Copy I j (FixedHost.mesh R i (Back.mesh ha (F.mesh (j+1)))) where
  center := F.placement
  radius := F.scale
  pos := F.scale_pos
  index t := Back.place R ha (F.mesh (j+1)) ⟨t.val,F.placed_complex_le _ t.property.1,t.property.2⟩
  cell t := Back.place_cell R ha (F.mesh (j+1)) ⟨t.val,F.placed_complex_le _ t.property.1,t.property.2⟩
  affine t := Back.place_affine R ha (F.mesh (j+1)) ⟨t.val,F.placed_complex_le _ t.property.1,t.property.2⟩

theorem returned_body (j : ℕ) : (returnedCopy F j).body ⊆ (R.mesh.T i).cell :=
  F.placed_body_inside.trans interior_subset

theorem returned_boundary (j : ℕ) :
    simplexBoundaryComplex (FixedChart.referenceBasis R.mesh i) ≤
      (Back.mesh ha (F.mesh (j+1))).complex := by
  apply Back.boundary
  intro s hs
  rw [← F.outer (j+1)] at hs
  exact hs.1

end RitzPk.Completion.Public.RegularPhysical.Moving
