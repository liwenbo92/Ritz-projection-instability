import RitzPk.Completion.Core.FacetRelations
import RitzPk.Geometry.InteriorFacetPrisms
import RitzMain.Realization.StageFacetTraceRealization
import RitzMain.Realization.PhysicalSupportedCellEnergy

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set

variable {m : ℕ}

/-- A point anywhere on the common facet inside the actual open domain
suffices. A nearby relative-interior point supplies all strict tangential
coordinates while remaining in that same domain. -/
theorem interiorFacetLink_of_shared_bases_at_facet_point {ι : Type*}
    (Ω : TopologicalSpace.Opens (E (m+1))) (cells : ι → Set (E (m+1)))
    (i j : ι) (hij : i ≠ j)
    (B B' : AffineBasis (Option (Fin (m+1))) ℝ (E (m+1)))
    (hi : cells i = convexHull ℝ (range B))
    (hj : cells j = convexHull ℝ (range B'))
    (he : ∀ a, B (some a) = B' (some a))
    (hdisj : Disjoint (interior (cells i)) (interior (cells j)))
    {x : E (m+1)}
    (hx : x ∈ convexHull ℝ (range (fun a : Fin (m+1) => B (some a))))
    (hxΩ : x ∈ Ω) : InteriorFacetLink Ω cells i j := by
  let p : Fin (m+1) → E (m+1) := fun a => B (some a)
  have hp : AffineIndependent ℝ p :=
    B.ind.comp_embedding (⟨some, Option.some_injective _⟩ : Fin (m+1) ↪ Option (Fin (m+1)))
  let Q := orthogonalFacetChart p hp
  let C : FlatFacetChart m := ⟨Q.orthogonal, p 0⟩
  have hv (a : Fin (m+1)) : B (some a) = C.point (Q.tangential a) 0 := by
    change p a = p 0 + Q.orthogonal (WithLp.toLp 2 (Q.tangential a, (0 : ℝ)))
    rw [Q.vertex_offset]
    abel
  have hv' (a : Fin (m+1)) : B' (some a) = C.point (Q.tangential a) 0 :=
    (he a).symm.trans (hv a)
  let L := facetParamAffine Q.orthogonal (p 0) 1
  have hL (z : FacetBase m) : L z = C.point z 0 := by
    rw [facetParamAffine_apply, facetParam]
    simp [C, FlatFacetChart.point]
  have hcom : (L : FacetBase m → E (m+1)) ∘ Q.tangential = p := by
    funext a
    exact (hL _).trans (hv a).symm
  have hImage : (L : FacetBase m → E (m+1)) ''
      convexHull ℝ (range Q.tangential) = convexHull ℝ (range p) := by
    rw [AffineMap.image_convexHull, ← range_comp, hcom]
  have hxImage : x ∈ (L : FacetBase m → E (m+1)) ''
      convexHull ℝ (range Q.tangential) := by
    rw [hImage]
    exact hx
  obtain ⟨y, hy, hxy⟩ := hxImage
  have hclosure : y ∈ closure (interior (convexHull ℝ (range Q.tangential))) := by
    rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior
      ⟨Finset.univ.centroid ℝ Q.tangential,
        Q.tangential.centroid_mem_interior_convexHull⟩]
    exact subset_closure hy
  let V : Set (FacetBase m) := (fun z => C.point z 0) ⁻¹' (Ω : Set (E (m+1)))
  have hV : IsOpen V := Ω.isOpen.preimage (C.point_slice_smooth 0).continuous
  have hyV : y ∈ V := by
    change C.point y 0 ∈ Ω
    rw [← hL y, hxy]
    exact hxΩ
  obtain ⟨z, hzV, hzInterior⟩ := mem_closure_iff.mp hclosure V hV hyV
  have hz : ∀ a, 0 < Q.tangential.coord a z := by
    rw [Q.tangential.interior_convexHull] at hzInterior
    exact hzInterior
  have hb : Disjoint (interior (convexHull ℝ (range B)))
      (interior (convexHull ℝ (range B'))) := by
    simpa only [hi, hj] using hdisj
  obtain ⟨D, U, δ, hzU, hδ, hminus, hplus, hopen⟩ :=
    C.exists_two_sided_cylinder_of_matching_bases Q.tangential B B' hv hv' hb Ω z hz hzV
  exact ⟨hij, D, U, δ, ⟨z, hzU⟩, hδ,
    hi.symm ▸ hminus, hj.symm ▸ hplus, hopen⟩

/-- A complete common physical facet with one point in the named open
region gives an analytic link. The physical complex supplies the genuine
whole simplex bases and disjoint full-cell interiors. -/
theorem interiorFacetLink_of_common_facet_point
    {D : TopologicalSpace.Opens (E (m+1))} (M : BoundaryFittedMesh D)
    (U : TopologicalSpace.Opens (E (m+1)))
    {s t : simplicialTopCells M.complex} (hne : s ≠ t)
    (f : Finset (E (m+1))) (hf : f ∈ M.complex.faces) (hcard : f.card = m+1)
    (hfs : f ⊆ s.val) (hft : f ⊆ t.val) (x : E (m+1))
    (hxf : x ∈ convexHull ℝ (f : Set (E (m+1)))) (hxU : x ∈ U) :
    InteriorFacetLink U (simplicialTopCellHull M.complex) s t := by
  classical
  let e : Fin (m+1) ≃ ↥f :=
    (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hcard)).symm
  let p : Fin (m+1) → E (m+1) := fun a => e a
  have hp : AffineIndependent ℝ p := (M.complex.indep hf).comp_embedding e.toEmbedding
  have hpf : range p = (f : Set (E (m+1))) := by
    change range (fun a => (e a : E (m+1))) = (f : Set (E (m+1)))
    rw [← show ((↑) : ↥f → E (m+1)) ∘ e = (fun a => (e a : E (m+1))) from rfl,
      range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe]
  obtain ⟨B, hB, hBp⟩ := exists_topCellFacetBasis M.complex s p hp.injective
    (fun a => hfs (e a).property)
  obtain ⟨B', hB', hBp'⟩ := exists_topCellFacetBasis M.complex t p hp.injective
    (fun a => hft (e a).property)
  apply interiorFacetLink_of_shared_bases_at_facet_point U
    (simplicialTopCellHull M.complex) s t hne B B'
    (by rw [hB] <;> rfl) (by rw [hB'] <;> rfl)
    (fun a => (hBp a).trans (hBp' a).symm)
    (physicalTopCellInteriors_pairwise_disjoint M.complex hne) (x := x)
  · have he : (fun a : Fin (m+1) => B (some a)) = p := funext hBp
    rw [he, hpf]
    exact hxf
  · exact hxU

/-- The original adjacency relation supplies the complete common facet
and an actual-domain point. Its two-cell ball is stronger than needed
for this local adapter: simplex incidence and disjoint interiors already
force the opposite apex signs. The original relation is unchanged. -/
theorem interiorFacetLink_of_interiorFacetAdjacentOn
    {D : TopologicalSpace.Opens (E (m+1))} (M : BoundaryFittedMesh D)
    (U : TopologicalSpace.Opens (E (m+1)))
    {s t : simplicialTopCells M.complex} (hadj : InteriorFacetAdjacentOn M U s t) :
    InteriorFacetLink U (simplicialTopCellHull M.complex) s t := by
  obtain ⟨hne, f, hf, hcard, hfs, hft, x, r, hr, hxf, hball, _⟩ := hadj
  exact interiorFacetLink_of_common_facet_point M U hne f hf hcard hfs hft x hxf
    (hball (by simpa only [Metric.mem_ball, dist_self] using hr))

/-- Specialization to the original whole-frame adjacency relation. -/
theorem interiorFacetLink_of_interiorFacetAdjacent
    {D : TopologicalSpace.Opens (E (m+1))} (M : BoundaryFittedMesh D)
    {s t : simplicialTopCells M.complex} (hadj : InteriorFacetAdjacent M s t) :
    InteriorFacetLink D (simplicialTopCellHull M.complex) s t :=
  interiorFacetLink_of_interiorFacetAdjacentOn M D hadj

end RitzPk.Completion
