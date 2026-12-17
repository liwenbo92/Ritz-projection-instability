import RitzPk.Completion.Geometry.HostReferencePadding
import RitzPk.Completion.Geometry.HostSubdivision
import RitzPk.Completion.Geometry.HostReparametrizedProbe

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory
open scoped Classical ENNReal Distributions

variable {d : ℕ}
local instance (priority := high) decEqHostPadMesh : DecidableEq (E d) := fun a b => Classical.propDecidable (a=b)

local instance paddingTopFintype {Q : TopologicalSpace.Opens (E d)} (R : BoundaryFittedMesh Q) :
    Fintype (simplicialTopCells R.complex) :=
  (simplicialTopCells_finite R.complex R.finite_faces).fintype

section Core
variable (H : NormalizedHost d)
  (hQ : (H.refDomain:Set (E d))=interior H.chart.refCell)
  (hU : (H.U:Set (E d))=interior H.chart.cell)
  (hF : MapsTo H.chart.forward (interior H.chart.refCell) (interior H.chart.cell))
  (p : E d) (hp : p∈interior H.chart.refCell)
  (δ : ℝ) (hδ : 0<δ) (hδ1 : δ<1)

variable (S : UnchangedHostSubdivision (contractedHost H hQ hF p hp δ hδ hδ1)) (F : BoundaryFittedMesh H.refDomain)
  (hcore : ∀ s∈S.refMesh.complex.faces, s.image (innerHomothety p δ hδ).toAffineMap∈F.complex.faces)

def paddingCoreTopCell (j : Fin S.mapped.n) : simplicialTopCells F.complex :=
  ⟨(S.referenceCell j).val.image (innerHomothety p δ hδ).toAffineMap,
    hcore _ (S.referenceCell j).property.1,
    (Finset.card_image_of_injective _ (show Function.Injective (innerHomothety p δ hδ).toAffineMap from (innerHomothety p δ hδ).injective)).trans (S.referenceCell j).property.2⟩

def paddingCoreIndex (j : Fin S.mapped.n) :
    Fin (Fintype.card (simplicialTopCells F.complex)) :=
  (subdivisionEnumeration F).symm
    (paddingCoreTopCell H hQ hF p hp δ hδ hδ1 S F hcore j)

def paddingCoordinate (j : Fin S.mapped.n) : E d ≃ᵃ[ℝ] E d :=
  (Classical.choose (unchanged_subChart_equivalence (contractedHost H hQ hF p hp δ hδ hδ1) S j)).trans (innerHomothety p δ hδ)

theorem paddingCore_reference (j : Fin S.mapped.n) :
    ((subdivisionMesh H F hQ hU hF).T
      (paddingCoreIndex H hQ hF p hp δ hδ hδ1 S F hcore j)).refCell=
      (innerHomothety p δ hδ) '' simplicialTopCellHull S.refMesh.complex (S.referenceCell j) := by
  change simplicialTopCellHull F.complex
    (subdivisionEnumeration F ((subdivisionEnumeration F).symm
      (paddingCoreTopCell H hQ hF p hp δ hδ hδ1 S F hcore j)))=_
  rw [(subdivisionEnumeration F).apply_symm_apply]
  exact convexHull_finset_affineImage _ _

/-- The actual complete fine reference cell maps bijectively onto the
literal corresponding final reference cell. -/
theorem paddingCoordinate_bijOn (j : Fin S.mapped.n) :
    BijOn (paddingCoordinate H hQ hF p hp δ hδ hδ1 S j)
      (S.mapped.T j).refCell
      ((subdivisionMesh H F hQ hU hF).T
        (paddingCoreIndex H hQ hF p hp δ hδ hδ1 S F hcore j)).refCell := by
  rw [paddingCore_reference H hQ hU hF p hp δ hδ hδ1 S F hcore]
  let e := Classical.choose (unchanged_subChart_equivalence (contractedHost H hQ hF p hp δ hδ hδ1) S j)
  have he := (Classical.choose_spec (unchanged_subChart_equivalence (contractedHost H hQ hF p hp δ hδ hδ1) S j)).1
  refine ⟨?_,(paddingCoordinate H hQ hF p hp δ hδ hδ1 S j).injective.injOn,?_⟩
  · intro x hx
    exact ⟨e x,he.1 hx,rfl⟩
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,heq⟩ := he.2.2 hy
    refine ⟨x,hx,?_⟩
    change (innerHomothety p δ hδ) (e x)=(innerHomothety p δ hδ) y
    rw [heq]

/-- Literal forward charts agree on the entire fine reference cell;
no derivative replacement or carrier-only transport occurs. -/
theorem paddingCoordinate_forward (j : Fin S.mapped.n) :
    EqOn (S.mapped.T j).forward
      (((subdivisionMesh H F hQ hU hF).T
        (paddingCoreIndex H hQ hF p hp δ hδ hδ1 S F hcore j)).forward ∘
          paddingCoordinate H hQ hF p hp δ hδ hδ1 S j)
      (S.mapped.T j).refCell := by
  intro x hx
  exact (Classical.choose_spec (unchanged_subChart_equivalence (contractedHost H hQ hF p hp δ hδ hδ1) S j)).2 hx

theorem paddingCore_physical (j : Fin S.mapped.n) :
    (S.mapped.T j).cell=
      ((subdivisionMesh H F hQ hU hF).T
        (paddingCoreIndex H hQ hF p hp δ hδ hδ1 S F hcore j)).cell :=
  cell_eq_of_unchanged_bijOn _ _
    (paddingCoordinate H hQ hF p hp δ hδ hδ1 S j).toAffineMap
    (paddingCoordinate_bijOn H hQ hU hF p hp δ hδ hδ1 S F hcore j)
    (paddingCoordinate_forward H hQ hU hF p hp δ hδ hδ1 S F hcore j)

variable
  (hexterior : ∀ s∈F.complex.faces,
    (∃ t∈S.refMesh.complex.faces,s=t.image (innerHomothety p δ hδ).toAffineMap) ∨
      Disjoint (convexHull ℝ (s:Set (E d))) ((innerHomothety p δ hδ) '' (H.refDomain:Set (E d))))

include hexterior in
/-- Every actual final cell is either one entire retained physical core
cell or is disjoint from the actual open physical core. -/
theorem paddingCore_dichotomy (i : Fin (subdivisionMesh H F hQ hU hF).n) :
    (∃ j, paddingCoreIndex H hQ hF p hp δ hδ hδ1 S F hcore j=i) ∨
      Disjoint ((subdivisionMesh H F hQ hU hF).T i).cell ((contractedHost H hQ hF p hp δ hδ hδ1).U:Set (E d)) := by
  let t := subdivisionEnumeration F i
  rcases hexterior t.val t.property.1 with ⟨s,hs,he⟩ | hmiss
  · have hcard : s.card=d+1 := by
      have hc := t.property.2
      rw [he,Finset.card_image_of_injective _ (show Function.Injective (innerHomothety p δ hδ).toAffineMap from (innerHomothety p δ hδ).injective)] at hc
      exact hc
    let s' : simplicialTopCells S.refMesh.complex := ⟨s,hs,hcard⟩
    let j := S.referenceCell.symm s'
    apply Or.inl
    refine ⟨j,?_⟩
    apply (subdivisionEnumeration F).injective
    unfold paddingCoreIndex
    rw [(subdivisionEnumeration F).apply_symm_apply]
    apply Subtype.ext
    change (S.referenceCell (S.referenceCell.symm s')).val.image (innerHomothety p δ hδ).toAffineMap=t.val
    rw [S.referenceCell.apply_symm_apply]
    exact he.symm
  · apply Or.inr
    apply Set.disjoint_left.mpr
    rintro x ⟨y,hy,hyx⟩ ⟨z,hz,hzx⟩
    have hyr := subdivisionCarrier_subset H F t hy
    have hzr : z∈H.chart.refCell :=
      interior_subset (innerHomothety_inside H hp hδ hδ1
        (Set.image_mono (by rw [hQ]; exact interior_subset) hz))
    have he := chart_forward_injOn H.chart hyr hzr (hyx.trans hzx.symm)
    exact Set.disjoint_left.mp hmiss hy (he.symm ▸ hz)

include hU in
theorem paddingCore_inside : (contractedHost H hQ hF p hp δ hδ hδ1).U≤H.U := by
  intro x hx
  apply affineCore_compact_inside H hF (innerHomothety p δ hδ) (innerHomothety_inside H hp hδ hδ1) hU
  rw [affineCoreCell_closure H hQ hF (innerHomothety p δ hδ) (innerHomothety_inside H hp hδ hδ1)]
  exact subset_closure hx

include hcore hexterior in
/-- The complete actual local H01 dual is a member of the full final Pk
space on the actual padded mesh. -/
theorem paddingCore_dual_mem (k : ℕ) (z : (S.mapped.pkStage k).V) :
    H01_inclusion (paddingCore_inside H hQ hU hF p hp δ hδ hδ1) z.val ∈
      ((subdivisionMesh H F hQ hU hF).pkStage k).V :=
  reparametrized_dual_mem (paddingCore_inside H hQ hU hF p hp δ hδ hδ1)
    (subdivisionMesh H F hQ hU hF) S.mapped
    (paddingCoreIndex H hQ hF p hp δ hδ hδ1 S F hcore)
    (paddingCoordinate H hQ hF p hp δ hδ hδ1 S)
    (paddingCoordinate_bijOn H hQ hU hF p hp δ hδ hδ1 S F hcore)
    (paddingCoordinate_forward H hQ hU hF p hp δ hδ hδ1 S F hcore)
    (paddingCore_dichotomy H hQ hU hF p hp δ hδ hδ1 S F hcore hexterior) k z

include hcore in
/-- All arbitrary-trace free probes are tested against the same
zero-extended physical dual, with the original reaction constant. -/
theorem paddingCore_reaction (k : ℕ) (z : H01 (contractedHost H hQ hF p hp δ hδ hδ1).U) {C : ℝ} (hC : 0≤C)
    (hreact : ∀ v : FreeMappedProbe S.mapped (fun _=>k), freeMappedSup v≠⊤ →
      |freeMappedPair v z|≤C*(freeMappedSup v).toReal) :
    ∀ v : FreeMappedProbe (subdivisionMesh H F hQ hU hF) (fun _=>k), freeMappedSup v≠⊤ →
      |freeMappedPair v
        (H01_inclusion (paddingCore_inside H hQ hU hF p hp δ hδ hδ1) z)|≤
          C*(freeMappedSup v).toReal :=
  reparametrized_reaction (paddingCore_inside H hQ hU hF p hp δ hδ hδ1)
    (subdivisionMesh H F hQ hU hF) S.mapped
    (paddingCoreIndex H hQ hF p hp δ hδ hδ1 S F hcore)
    (fun j => (paddingCoordinate H hQ hF p hp δ hδ hδ1 S j).toAffineMap)
    (fun j => (paddingCoordinate_bijOn H hQ hU hF p hp δ hδ hδ1 S F hcore j).1)
    (paddingCoordinate_forward H hQ hU hF p hp δ hδ hδ1 S F hcore) k z hC hreact

end Core
end RitzPk.Completion.Geometry.Host
