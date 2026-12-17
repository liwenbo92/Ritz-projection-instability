import RitzPk.Completion.Public.ProxyIncidentData
import RitzPk.Completion.Public.AvailableHostReplacementFacts
import RitzPk.Completion.Public.AvailableHostFaceRestriction
import RitzPk.Completion.Geometry.FixedChartTopology

/-!
# The boundary layer survives an affine host replacement

Use equality of the two finite sets of nonaffine mapped cells.
Almost-everywhere disjointness and positive interior volume exclude
duplicates. Recover the physical boundary vertices by extremality in
the reference simplex, even when an exterior cell has been relabelled.
The whole-facet maximum theorem keeps the original constant exactly.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzPk.Completion.Geometry Set Filter Metric MeasureTheory
open scoped Classical Topology ENNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

namespace IncidentLayer

theorem mem_nonaffine {M : MappedMesh Ω} {i : Fin M.n} :
    i ∈ nonaffineCells M ↔ ¬ M.WholeMapAffine i := by
  simp [nonaffineCells]

/-- The same mapped cell cannot occur twice in one mesh. -/
theorem cell_injective (M : MappedMesh Ω) : Function.Injective M.T := by
  intro i j hij
  by_contra h
  have hnull : volume ((M.T i).cell ∩ (M.T j).cell) = 0 := M.aeDisjoint h
  rw [hij,inter_self] at hnull
  exact ((isOpen_interior.measure_pos volume (M.interiorsNonempty j)).trans_le
    (measure_mono interior_subset)).ne' hnull

theorem same_affinity {M N : MappedMesh Ω} {i : Fin M.n} {j : Fin N.n}
    (he : M.T i = N.T j) : M.WholeMapAffine i ↔ N.WholeMapAffine j := by
  unfold MappedMesh.WholeMapAffine
  rw [he]

/-- Vertex numbering is outside the MappedCell record. Equality of
closed reference hulls and the extreme point property recover it. -/
theorem same_vertex {M N : MappedMesh Ω} {i : Fin M.n} {j : Fin N.n}
    (he : M.T i = N.T j) (a : Fin (d+1)) :
    ∃ b : Fin (d+1), (N.T j).forward (N.vertices j b) = (M.T i).forward (M.vertices i a) := by
  have h : M.vertices i a ∈ Set.extremePoints ℝ (convexHull ℝ (range (N.vertices j))) := by
    rw [← N.refSimplex j,← he,M.refSimplex i]
    have hv := AvailableHost.basis_vertex_extreme_in_face (FixedChart.referenceBasis M i)
      Finset.univ a (Finset.mem_univ a)
    rw [Finset.coe_univ,image_univ] at hv
    exact hv
  obtain ⟨b,hb⟩ := extremePoints_convexHull_subset h
  exact ⟨b,by rw [hb,he]⟩

variable {M : MappedMesh Ω} (R : OneHostReplacement M)

/-- Composition with the affine reference inclusion preserves whole
chart affinity on a closed child, including all of its faces. -/
theorem affine_child (j : Fin R.mesh.n) (hp : M.WholeMapAffine (R.parent j)) :
    R.mesh.WholeMapAffine j := by
  obtain ⟨A,hA⟩ := hp
  refine ⟨A.comp (R.reference j),?_⟩
  intro x hx
  exact (R.unchanged j hx).trans (hA (R.referenceInto j hx))

/-- A nonaffine child belongs to the unchanged exterior. -/
theorem retained (ha : M.WholeMapAffine R.host) {j : Fin R.mesh.n}
    (hj : ¬ R.mesh.WholeMapAffine j) :
    ¬ M.WholeMapAffine (R.parent j) ∧ R.mesh.T j = M.T (R.parent j) := by
  have hp : ¬ M.WholeMapAffine (R.parent j) := fun h => hj (affine_child R j h)
  have hne : R.parent j ≠ R.host := fun h => hp (h.symm ▸ ha)
  exact ⟨hp,R.noExtraExterior j hne⟩

/-- Conversely every original nonaffine cell survives. This identity
compares mapped cells and does not identify their index types. -/
theorem same_nonaffine (ha : M.WholeMapAffine R.host) :
    (nonaffineCells R.mesh).image R.mesh.T = (nonaffineCells M).image M.T := by
  apply Finset.ext
  intro T
  constructor
  · intro hT
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨hp,he⟩ := retained R ha (mem_nonaffine.mp hj)
    exact Finset.mem_image.mpr ⟨R.parent j,mem_nonaffine.mpr hp,he.symm⟩
  · intro hT
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hT
    have hn := mem_nonaffine.mp hi
    obtain ⟨j,he⟩ := R.everyExterior i (fun h => hn (h.symm ▸ ha))
    have hj : ¬ R.mesh.WholeMapAffine j := fun h => hn ((same_affinity he).mp h)
    exact Finset.mem_image.mpr ⟨j,mem_nonaffine.mpr hj,he⟩

theorem count_eq (ha : M.WholeMapAffine R.host) :
    (nonaffineCells R.mesh).card = (nonaffineCells M).card := by
  have h := congrArg Finset.card (same_nonaffine R ha)
  rwa [Finset.card_image_of_injective _ (cell_injective R.mesh),
    Finset.card_image_of_injective _ (cell_injective M)] at h

private theorem union_image (N : MappedMesh Ω) :
    (⋃ i ∈ nonaffineCells N, (N.T i).cell) =
      ⋃ T ∈ (nonaffineCells N).image N.T, T.cell := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨N.T i,Finset.mem_image.mpr ⟨i,hi,rfl⟩,hx⟩
  · intro hx
    obtain ⟨T,hT,hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hT
    exact mem_iUnion₂.mpr ⟨i,hi,hx⟩

theorem union_eq (ha : M.WholeMapAffine R.host) :
    (⋃ j ∈ nonaffineCells R.mesh, (R.mesh.T j).cell) =
      ⋃ i ∈ nonaffineCells M, (M.T i).cell := by
  rw [union_image R.mesh,union_image M,same_nonaffine R ha]

end IncidentLayer

/-- The only dimensional restriction here comes from the exact
maximum theorem. Cofinality is only used for eventual affinity. -/
def BoundaryLayerGeometry.replacement {M : ℕ → MappedMesh Ω}
    (L : BoundaryLayerGeometry M) (hd : 2 ≤ d) (index : ℕ → ℕ)
    (hco : Tendsto index atTop atTop) (hpos : ∀ J, 1 ≤ index J)
    (R : ∀ J, OneHostReplacement (M (index J)))
    (ha : ∀ J, (M (index J)).WholeMapAffine (R J).host) :
    BoundaryLayerGeometry (fun J => (R J).mesh) where
  constant := L.constant
  positive := L.positive
  boundaryVertex := by
    intro J j hj
    obtain ⟨hp,he⟩ := IncidentLayer.retained (R J) (ha J) hj
    obtain ⟨a,hb⟩ := L.boundaryVertex (index J) ((R J).parent j) hp
    obtain ⟨b,hv⟩ := IncidentLayer.same_vertex he.symm a
    exact ⟨b,hv.symm ▸ hb⟩
  ownDiameterLayer := by
    intro J j hj
    obtain ⟨hp,he⟩ := IncidentLayer.retained (R J) (ha J) hj
    rw [he]
    exact L.ownDiameterLayer (index J) ((R J).parent j) hp
  countBound := by
    intro J _
    rw [IncidentLayer.count_eq (R J) (ha J),(R J).maximum_eq_of_affine_host hd (ha J)]
    exact L.countBound (index J) (hpos J)
  volumeBound := by
    intro J _
    rw [IncidentLayer.union_eq (R J) (ha J),(R J).maximum_eq_of_affine_host hd (ha J)]
    exact L.volumeBound (index J) (hpos J)
  eventuallyAffine := by
    intro K hK hsub
    filter_upwards [hco.eventually (L.eventuallyAffine K hK hsub)] with J hJ j hj
    by_contra hn
    obtain ⟨hp,he⟩ := IncidentLayer.retained (R J) (ha J) hn
    apply hp
    apply hJ ((R J).parent j)
    rw [← he]
    exact hj

namespace ProxyIncidentHierarchy

def replacementLayer (Q : ProxyIncidentHierarchy Ω) (hd : 2 ≤ d)
    (index : ℕ → ℕ) (hco : Tendsto index atTop atTop) (hpos : ∀ J, 1 ≤ index J)
    (R : ∀ J, OneHostReplacement (Q.mesh (index J)))
    (ha : ∀ J, (Q.mesh (index J)).WholeMapAffine (R J).host) :
    BoundaryLayerGeometry (fun J => (R J).mesh) :=
  Q.layer.replacement hd index hco hpos R ha

theorem replacementLayer_constant (Q : ProxyIncidentHierarchy Ω) (hd : 2 ≤ d)
    (index : ℕ → ℕ) (hco : Tendsto index atTop atTop) (hpos : ∀ J, 1 ≤ index J)
    (R : ∀ J, OneHostReplacement (Q.mesh (index J)))
    (ha : ∀ J, (Q.mesh (index J)).WholeMapAffine (R J).host) :
    (Q.replacementLayer hd index hco hpos R ha).constant = Q.layer.constant := rfl

end ProxyIncidentHierarchy
end RitzPk.Completion.Public
