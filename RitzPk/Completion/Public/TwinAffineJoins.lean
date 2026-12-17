import RitzPk.Completion.Geometry.MatchedFacetNormal
import RitzPk.Completion.Geometry.PieceNormalDomainAgreement

/-!
# Selecting every original proper face

The normal is only required off the selected faces. On a neighborhood
of each remaining point all frontier points lie in a single original
facet. There the chosen domain normal agrees with the continuous
closed-facet field.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Twin
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzPk.Completion.Geometry Set Filter
open scoped Topology Classical

theorem skeleton_joins {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}
    (hd : 2 ≤ d) (hq : 1 ≤ q) (P : BoundaryPresentation Ω q)
    (he : P.exactOn q P.originalSkeleton) :
    ∃ J : P.MixedJoins q, J.selected = P.originalSkeleton := by
  let S := frontier (Ω : Set (E d)) \ P.originalSkeleton
  have hex : ∀ x : E d, ∃ n : E d, x ∈ S → IsOutwardNormal Ω x n := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨n,hn⟩ := Matched.outwardNormal_off_originalSkeleton hd hq P x hx.1 hx.2
      exact ⟨n,fun _ => hn⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose ν hν using hex
  have hc : ContinuousOn ν S := by
    intro x hx
    have hxF : x ∈ ⋃ i, P.realization.mesh.physicalFace (P.cell i) (P.face i) := by
      rw [P.cover]
      exact hx.1
    obtain ⟨i,hxi⟩ := mem_iUnion.mp hxF
    obtain ⟨N,hN,hxN,hf⟩ := Matched.exists_frontier_neighborhood_in_facet P hx.2 i hxi
    have hsub : S ∩ N ⊆ P.realization.mesh.physicalFace (P.cell i) (P.face i) :=
      fun _ hy => hf ⟨hy.1.1,hy.2⟩
    have heq : EqOn ν (PieceNormal.closedPieceNormal P i) (S ∩ N) := by
      intro y hy
      exact (PieceNormal.closedPieceNormal_eq_of_isOutwardNormal P i
        (hsub hy) (hν y hy.1)).symm
    have hn : ContinuousOn ν (S ∩ N) :=
      ((PieceNormal.closedPieceNormal_continuous (by omega) P i).mono hsub).congr heq
    have hle : 𝓝[S] x ≤ 𝓝[S ∩ N] x := by
      refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
      exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hN.mem_nhds hxN))
    exact (show Tendsto ν (𝓝[S ∩ N] x) (𝓝 (ν x)) from hn x ⟨hx,hxN⟩).mono_left hle
  have hclosed : IsClosed P.originalSkeleton := by
    unfold BoundaryPresentation.originalSkeleton
    apply isClosed_iUnion_of_finite
    intro i
    apply isClosed_iUnion_of_finite
    intro s
    apply isClosed_iUnion_of_finite
    intro _
    have href : IsCompact (P.realization.mesh.referenceFace (P.cell i) s) := by
      unfold MappedMesh.referenceFace
      exact (s.finite_toSet.image (P.realization.mesh.vertices (P.cell i))).isCompact_convexHull ℝ
    exact (href.image_of_continuousOn
      ((P.realization.mesh.T (P.cell i)).forwardCont.mono
        (FixedChart.referenceFace_subset _ _ _))).isClosed
  refine ⟨{
    selected := P.originalSkeleton, closed := hclosed, original := ?_,
    exact := he, normal := ν, normalValid := hν, normalContinuous := hc },rfl⟩
  let A : Finset (Fin P.count × Finset (Fin (d+1))) :=
    Finset.univ.filter (fun a => a.2 ⊂ P.face a.1)
  refine ⟨A,fun _ h => (Finset.mem_filter.mp h).2,?_⟩
  ext x
  simp only [BoundaryPresentation.originalSkeleton,mem_iUnion]
  constructor
  · rintro ⟨i,s,hs,hx⟩
    exact ⟨(i,s),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩,hx⟩
  · rintro ⟨a,ha,hx⟩
    exact ⟨a.1,a.2,(Finset.mem_filter.mp ha).2,hx⟩

end RitzPk.Completion.Public.PolynomialHistory.Twin
