import RitzPk.Completion.Geometry.HostLowNormalization
import RitzPk.Completion.Geometry.HostAffineMesh
import RitzPk.Completion.Geometry.HostSubdivision

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory
open scoped Classical ENNReal

variable {d : ℕ} {Q : TopologicalSpace.Opens (E d)}
local instance (priority := high) decEqLowMesh : DecidableEq (E d) := fun a b => Classical.propDecidable (a=b)

local instance lowMeshTopFintype {U : TopologicalSpace.Opens (E d)} (R : BoundaryFittedMesh U) :
    Fintype (simplicialTopCells R.complex) :=
  (simplicialTopCells_finite R.complex R.finite_faces).fintype

section Core
variable (H : NormalizedHost d) (R : BoundaryFittedMesh Q)
  (F : BoundaryFittedMesh H.refDomain) (a : E d) (A : E d ≃L[ℝ] E d)
  (σ : ℝ) (hσ : 0<σ)
  (hcore : ∀ s∈R.complex.faces,
    s.image (lowAffineInsertion a A σ hσ).toAffineMap∈F.complex.faces)

def lowMeshCoreTopCell (j : simplicialTopCells R.complex) :
    simplicialTopCells F.complex :=
  ⟨j.val.image (lowAffineInsertion a A σ hσ).toAffineMap,hcore _ j.property.1,
    (Finset.card_image_of_injective _ (lowAffineInsertion a A σ hσ).injective).trans j.property.2⟩

def lowMeshCoreIndex (j : simplicialTopCells R.complex) :
    Fin (Fintype.card (simplicialTopCells F.complex)) :=
  (subdivisionEnumeration F).symm (lowMeshCoreTopCell H R F a A σ hσ hcore j)

theorem lowMeshCoreIndex_injective :
    Function.Injective (lowMeshCoreIndex H R F a A σ hσ hcore) := by
  intro j k h
  have ht := (subdivisionEnumeration F).symm.injective h
  apply Subtype.ext
  exact Finset.image_injective (lowAffineInsertion a A σ hσ).injective
    (congrArg Subtype.val ht)

variable
  (hQ : (H.refDomain : Set (E d))=interior H.chart.refCell)
  (hU : (H.U : Set (E d))=interior H.chart.cell)
  (hF : MapsTo H.chart.forward (interior H.chart.refCell) (interior H.chart.cell))

theorem lowMeshCore_reference (j : simplicialTopCells R.complex) :
    ((subdivisionMesh H F hQ hU hF).T
      (lowMeshCoreIndex H R F a A σ hσ hcore j)).refCell=
        lowAffineInsertion a A σ hσ '' simplicialTopCellHull R.complex j := by
  change simplicialTopCellHull F.complex
    (subdivisionEnumeration F ((subdivisionEnumeration F).symm
      (lowMeshCoreTopCell H R F a A σ hσ hcore j)))=_
  rw [(subdivisionEnumeration F).apply_symm_apply]
  exact convexHull_finset_affineImage (lowAffineInsertion a A σ hσ).toAffineMap j.val

/-- The coordinate map is a whole-space affine equivalence, restricted
bijectively to the whole canonical cell, not just its interior or nodes. -/
theorem lowMeshCore_bijOn (j : simplicialTopCells R.complex) :
    BijOn (lowAffineInsertion a A σ hσ) (simplicialTopCellHull R.complex j)
      ((subdivisionMesh H F hQ hU hF).T
        (lowMeshCoreIndex H R F a A σ hσ hcore j)).refCell := by
  rw [lowMeshCore_reference H R F a A σ hσ hcore hQ hU hF]
  exact ⟨mapsTo_image _ _,(lowAffineInsertion a A σ hσ).injective.injOn,
    surjOn_image _ _⟩

/-- Every final cell uses the original chart literally. In particular
the entire retained canonical core uses the actual derivative insertion. -/
theorem lowMeshCore_forward (j : simplicialTopCells R.complex) :
    EqOn
      (((subdivisionMesh H F hQ hU hF).T
        (lowMeshCoreIndex H R F a A σ hσ hcore j)).forward ∘ lowAffineInsertion a A σ hσ)
      (H.chart.forward ∘ lowAffineInsertion a A σ hσ)
      (simplicialTopCellHull R.complex j) := by
  intro ξ hξ
  rfl

theorem lowMeshCore_physical (j : simplicialTopCells R.complex) :
    ((subdivisionMesh H F hQ hU hF).T
      (lowMeshCoreIndex H R F a A σ hσ hcore j)).cell=
        (H.chart.forward ∘ lowAffineInsertion a A σ hσ) ''
          simplicialTopCellHull R.complex j := by
  change H.chart.forward ''
    (simplicialTopCellHull F.complex
      (subdivisionEnumeration F (lowMeshCoreIndex H R F a A σ hσ hcore j)))=_
  have he := lowMeshCore_reference H R F a A σ hσ hcore hQ hU hF j
  change simplicialTopCellHull F.complex
    (subdivisionEnumeration F (lowMeshCoreIndex H R F a A σ hσ hcore j))=_ at he
  rw [he,Set.image_image] <;> rfl

/-- The original host metric constants apply to the actual closed
reference cells. These bounds are not substituted for mesh-shape control. -/
theorem lowMeshCell_biLipschitz (i : Fin (subdivisionMesh H F hQ hU hF).n) :
    ClosedCellBiLipschitz ((subdivisionMesh H F hQ hU hF).T i) H.L := by
  refine ⟨H.Lpos,?_⟩
  intro x hx y hy
  exact H.biLip x (subdivisionCarrier_subset H F _ hx)
    y (subdivisionCarrier_subset H F _ hy)

variable
  (hexterior : ∀ s∈F.complex.faces,
    (∃ t∈R.complex.faces,s=t.image (lowAffineInsertion a A σ hσ).toAffineMap) ∨
      Disjoint (convexHull ℝ (s : Set (E d)))
        (lowAffineInsertion a A σ hσ '' (Q : Set (E d))))
  (hpatch : lowAffineInsertion a A σ hσ '' closure (Q : Set (E d))⊆H.chart.refCell)

include hexterior hpatch

/-- The geometric face dichotomy gives the corresponding whole physical
cell dichotomy under the original injective host chart. -/
theorem lowMeshCore_dichotomy (i : Fin (subdivisionMesh H F hQ hU hF).n) :
    (∃ j,lowMeshCoreIndex H R F a A σ hσ hcore j=i) ∨
      Disjoint ((subdivisionMesh H F hQ hU hF).T i).cell
        ((H.chart.forward ∘ lowAffineInsertion a A σ hσ) '' (Q : Set (E d))) := by
  let t := subdivisionEnumeration F i
  rcases hexterior t.val t.property.1 with ⟨s,hs,he⟩ | hmiss
  · have hcard : s.card=d+1 := by
      have ht := t.property.2
      rw [he] at ht
      exact (Finset.card_image_of_injective s (lowAffineInsertion a A σ hσ).injective).symm.trans ht
    refine Or.inl ⟨⟨s,hs,hcard⟩,?_⟩
    apply (subdivisionEnumeration F).injective
    unfold lowMeshCoreIndex
    rw [(subdivisionEnumeration F).apply_symm_apply]
    exact Subtype.ext he.symm
  · apply Or.inr
    apply Set.disjoint_left.mpr
    rintro x ⟨y,hy,hyx⟩ ⟨ξ,hξ,hξx⟩
    have hyr := subdivisionCarrier_subset H F t hy
    have hξr := hpatch ⟨ξ,subset_closure hξ,rfl⟩
    have he := chart_forward_injOn H.chart hyr hξr (hyx.trans hξx.symm)
    exact Set.disjoint_left.mp hmiss hy ⟨ξ,hξ,he.symm⟩

end Core
end RitzPk.Completion.Geometry.Host
