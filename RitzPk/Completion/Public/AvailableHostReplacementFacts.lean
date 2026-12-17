import RitzPk.Completion.Public.AvailableHostCertificates
import RitzPk.Completion.Public.OneHostInterface

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open scoped Classical

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

theorem mappedPhysicalFace_subset (M : MappedMesh D) (i : Fin M.n)
    (s : Finset (Fin (d+1))) : M.physicalFace i s ⊆ (M.T i).cell := by
  rintro _ ⟨x,hx,rfl⟩
  apply (M.T i).mapsForward
  rw [M.refSimplex i]
  apply convexHull_mono _ hx
  rintro _ ⟨j,hj,rfl⟩
  exact mem_range_self j

namespace OneHostReplacement
variable {old : MappedMesh D} (R : OneHostReplacement old)

/-- The actual old-parent frontier statement needs only the unchanged
chart restriction and fitted cell interiors. It remains valid for cracks
and arbitrary nonregular computational opens. -/
theorem parent_boundary (j : Fin R.mesh.n) (x : E d)
    (hx : x ∈ frontier (R.mesh.T j).cell)
    (hD : x ∈ frontier (D : Set (E d))) :
    x ∈ frontier (old.T (R.parent j)).cell := by
  have hxnew : x ∈ (R.mesh.T j).cell := by
    simpa only [(R.mesh.T j).compactCell.isClosed.closure_eq] using frontier_subset_closure hx
  have hxold := cell_subset_of_unchanged_map (old.T (R.parent j)) (R.mesh.T j)
    (R.reference j) (R.referenceInto j) (R.unchanged j) hxnew
  refine ⟨subset_closure hxold,?_⟩
  intro hxInt
  exact hD.2 (by simpa only [D.isOpen.interior_eq] using old.interiorsFit (R.parent j) hxInt)

/-- Whole original facets preserve a longest host edge; every other old
cell is retained literally. The resulting global maximum is exact. -/
theorem maximum_eq_of_affine_host (hd : 2≤d) (haffine : old.WholeMapAffine R.host) :
    R.mesh.maxDiameter=old.maxDiameter := by
  obtain ⟨r,hr⟩ := old.diameterValues_finite.isCompact.exists_isGreatest old.diameterValues_nonempty
  obtain ⟨i,hi⟩ := hr.1
  have hiMax : Metric.diam (old.T i).cell=old.maxDiameter := hi.trans hr.csSup_eq.symm
  have hupper (j : Fin R.mesh.n) : Metric.diam (R.mesh.T j).cell ≤ R.mesh.maxDiameter :=
    le_csSup R.mesh.diameterValues_finite.bddAbove ⟨j,rfl⟩
  apply le_antisymm R.maximumUpper
  by_cases he : i=R.host
  · let b := AvailableHost.physicalBasis old R.host haffine
    obtain ⟨u,v,huv⟩ := AvailableHost.basis_diameter_edge b
    have hcard : ({u,v} : Finset (Fin (d+1))).card ≤ 2 := by
      by_cases huv' : u=v
      · simp [huv']
      · simp [huv']
    have hmissing : ∃ w : Fin (d+1), w ∉ ({u,v} : Finset (Fin (d+1))) := by
      by_contra hn
      push_neg at hn
      have hsub : (Finset.univ : Finset (Fin (d+1))) ⊆ {u,v} := fun w _ => hn w
      have hc := (Finset.card_le_card hsub).trans hcard
      simp only [Finset.card_univ,Fintype.card_fin] at hc
      omega
    obtain ⟨w,hw⟩ := hmissing
    have huw : u≠w := by
      intro huw
      apply hw
      simp only [← huw,Finset.mem_insert_self]
    have hvw : v≠w := by
      intro hvw
      apply hw
      simp [← hvw]
    let facet : Finset (Fin (d+1)) := Finset.univ.erase w
    have hfacet : facet.card=d := by
      simp [facet,Finset.card_erase_of_mem]
    obtain ⟨j,t,hsubset,hface⟩ := R.wholeOuterFacets facet hfacet
    have hvertex (q : Fin (d+1)) (hq : q≠w) : b q ∈ (R.mesh.T j).cell := by
      apply mappedPhysicalFace_subset R.mesh j t
      rw [hface,← AvailableHost.physicalBasis_face old R.host haffine facet]
      exact subset_convexHull ℝ _ ⟨q,by simp [facet,hq],rfl⟩
    have hdist := Metric.dist_le_diam_of_mem (R.mesh.T j).compactCell.isBounded
      (hvertex u huw) (hvertex v hvw)
    have hhost : Metric.diam (old.T R.host).cell=dist (b u) (b v) := by
      rw [← AvailableHost.physicalBasis_hull old R.host haffine]
      exact huv
    rw [← hiMax,he,hhost]
    exact hdist.trans (hupper j)
  · obtain ⟨j,hj⟩ := R.everyExterior i he
    rw [← hiMax,← hj]
    exact hupper j

/-- A lower bound on the genuinely inserted cells combines with the
old minimum through the literal parent dichotomy. No uniformity or
coarse-host assumption is used to discard that old term. -/
theorem minimum_lower_of_inserted (lo : ℝ)
    (hnew : ∀ j : Fin R.mesh.n, R.parent j=R.host → lo ≤ Metric.diam (R.mesh.T j).cell) :
    min old.minDiameter lo ≤ R.mesh.minDiameter := by
  obtain ⟨r,hr⟩ := R.mesh.diameterValues_finite.isCompact.exists_isLeast R.mesh.diameterValues_nonempty
  obtain ⟨j,hj⟩ := hr.1
  change min old.minDiameter lo ≤ sInf R.mesh.diameterValues
  rw [hr.csInf_eq,← hj]
  by_cases he : R.parent j=R.host
  · exact (min_le_right _ _).trans (hnew j he)
  · dsimp only
    rw [R.noExtraExterior j he]
    exact (min_le_left _ _).trans (csInf_le old.diameterValues_finite.bddBelow ⟨R.parent j,rfl⟩)

theorem shape_of_inserted {κold κnew : ℝ} (hold : old.ShapeBound κold)
    (hnew : ∀ j : Fin R.mesh.n, R.parent j=R.host →
      0<physicalInradius (R.mesh.T j).cell ∧
        Metric.diam (R.mesh.T j).cell/physicalInradius (R.mesh.T j).cell ≤ κnew) :
    R.mesh.ShapeBound (max κold κnew) := by
  intro j
  by_cases he : R.parent j=R.host
  · exact ⟨(hnew j he).1,(hnew j he).2.trans (le_max_right _ _)⟩
  · rw [R.noExtraExterior j he]
    exact ⟨(hold (R.parent j)).1,(hold (R.parent j)).2.trans (le_max_left _ _)⟩

end OneHostReplacement
end RitzPk.Completion.Public
