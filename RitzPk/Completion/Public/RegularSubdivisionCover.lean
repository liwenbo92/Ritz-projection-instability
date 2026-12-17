import RitzPk.Completion.Public.RegularTransportAlgebra
import RitzPk.Completion.Geometry.FixedChartTopology

/-!
# Exact parent covers without a parent-by-parent gluing hypothesis

The two meshes cover the closure of the actual open set. If every fine
cell is contained in its assigned transported parent, no part of that
parent can be missing. This uses reference interiors, so it also applies
to a cracked domain and to nonlinear volume maps. No boundary chart,
Jacobian estimate, approximate cover or polynomial degree is involved.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.TransportedMeshRefinement
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Set RitzPk.Completion.Geometry
open scoped Topology Classical
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {M N : MappedMesh Ω}

theorem cover_of_containment (hf : M.FaceToFace)
    (e : E d ≃ₜ E d) (he : e '' (Ω : Set (E d)) = (Ω : Set (E d)))
    (p : Fin N.n → Fin M.n)
    (hs : ∀ i, (N.T i).cell ⊆ e '' (M.T (p i)).cell) (j : Fin M.n) :
    e '' (M.T j).cell = ⋃ i, ⋃ (_ : p i = j), (N.T i).cell := by
  have hdense : (M.T j).cell ⊆ closure ((M.T j).forward '' interior (M.T j).refCell) := by
    have h : closure (interior (M.T j).refCell) = (M.T j).refCell := by
      rw [← FixedChart.referenceBasis_hull]
      exact Set.Subset.antisymm
        ((closure_mono interior_subset).trans_eq
          (affineBasisHull_isCompact (FixedChart.referenceBasis M j)).isClosed.closure_eq)
        (affineBasisHull_subset_closure_interior (FixedChart.referenceBasis M j))
    have hc := ((M.T j).forwardCont.mono h.subset).image_closure
    rw [h,FixedChart.forward_image] at hc
    exact hc
  apply Set.Subset.antisymm
  · have him : e '' (M.T j).cell ⊆ e '' closure ((M.T j).forward '' interior (M.T j).refCell) :=
      Set.image_mono hdense
    apply him.trans
    rw [e.image_closure]
    apply closure_minimal
    · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
      have hx : (M.T j).forward z ∈ closure (Ω : Set (E d)) := by
        rw [M.cover]
        exact mem_iUnion.mpr ⟨j,(M.T j).mapsForward (interior_subset hz)⟩
      have hy := mem_image_of_mem e hx
      rw [e.image_closure,he,N.cover] at hy
      obtain ⟨i,hi⟩ := mem_iUnion.mp hy
      obtain ⟨w,hw,hwe⟩ := hs i hi
      have hp : p i = j := by
        by_contra hne
        exact FixedChart.referenceInterior_misses_other M hf j (p i) (Ne.symm hne) hz
          ((e.injective hwe) ▸ hw)
      exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hp,hi⟩⟩
    · apply isClosed_iUnion_of_finite
      intro i
      apply isClosed_iUnion_of_finite
      intro _
      exact (N.T i).compactCell.isClosed
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨hp,hxi⟩ := mem_iUnion.mp hi
    rw [← hp]
    exact hs i hxi

/-- On a fitted physical mesh the forward chart restrictions suffice.
The cover is a theorem about the specified parent function itself. -/
def ofForward (hf : M.FaceToFace)
    (e : E d ≃ₜ E d) (he : e '' (Ω : Set (E d)) = (Ω : Set (E d)))
    (p : Fin N.n → Fin M.n) (B : Fin N.n → E d →ᵃ[ℝ] E d)
    (hi : ∀ i, MapsTo (B i) (N.T i).refCell (M.T (p i)).refCell)
    (h : ∀ i, EqOn (N.T i).forward
      (e ∘ (M.T (p i)).forward ∘ B i) (N.T i).refCell) :
    TransportedMeshRefinement M N e where
  parent := p
  reference := B
  referenceInto := hi
  forwardIdentity := h
  parentCover := cover_of_containment (N := N) hf e he p (by
    intro i x hx
    have hz := (N.T i).mapsInverse hx
    exact ⟨_,(M.T (p i)).mapsForward (hi i hz),
      (h i hz).symm.trans ((N.T i).rightInverse hx)⟩)

/-- Even a subdivision originally produced in inverse coordinates has
an exact closed parent cover. The degrees need not be constant. -/
def ofMapped (hf : M.FaceToFace) {u : Fin M.n → ℕ} {v : Fin N.n → ℕ}
    (S : MappedSubdivision u M.T v N.T) : TransportedMeshRefinement M N id :=
  ofForward (N := N) hf (Homeomorph.refl _) (by simp) S.parent S.reference
    (by
      intro i z hz
      have hx := (N.T i).mapsForward hz
      have h := (M.T (S.parent i)).mapsInverse (S.subset i hx)
      rw [S.coordinate i _ hx,(N.T i).leftInverse hz] at h
      exact h)
    (by
      intro i z hz
      have hx := (N.T i).mapsForward hz
      have h := (M.T (S.parent i)).rightInverse (S.subset i hx)
      rw [S.coordinate i _ hx,(N.T i).leftInverse hz] at h
      exact h.symm)

end RitzPk.Completion.Public.TransportedMeshRefinement
