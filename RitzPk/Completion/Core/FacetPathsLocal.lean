import RitzPk.Completion.Core.FacetChartAdapters

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set Metric
open scoped Classical

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

/-- Distinct full simplices share at most a codimension-one vertex face. -/
theorem topCell_inter_card_le (M : BoundaryFittedMesh D)
    {s t : simplicialTopCells M.complex} (hne : s ≠ t) :
    (s.val ∩ t.val).card ≤ d := by
  classical
  by_contra hcard
  have hsle : s.val.card ≤ (s.val ∩ t.val).card := by
    rw [s.property.2]
    omega
  have heq : s.val ∩ t.val = s.val :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left hsle
  have hst : s.val ⊆ t.val := by
    intro x hx
    exact (Finset.mem_inter.mp (heq.symm ▸ hx)).2
  exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hst
    (by rw [s.property.2, t.property.2])))

/-- A complete common facet is the entire common vertex face. -/
theorem commonFacet_eq_inter (M : BoundaryFittedMesh D)
    {s t : simplicialTopCells M.complex} (hne : s ≠ t)
    {f : Finset (E d)} (hcard : f.card = d) (hfs : f ⊆ s.val) (hft : f ⊆ t.val) :
    f = s.val ∩ t.val := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    exact Finset.mem_inter.mpr ⟨hfs hx, hft hx⟩
  · rw [hcard]
    exact topCell_inter_card_le M hne

/-- An analytic two-sided cylinder contains an actual open two-cell
ball.  The common-face axiom locates its center on the complete facet. -/
theorem interiorFacetAdjacentOn_of_link {m : ℕ}
    {D : TopologicalSpace.Opens (E (m+1))} (M : BoundaryFittedMesh D)
    (U : TopologicalSpace.Opens (E (m+1)))
    {s t : simplicialTopCells M.complex}
    (f : Finset (E (m+1))) (hf : f ∈ M.complex.faces) (hcard : f.card = m+1)
    (hfs : f ⊆ s.val) (hft : f ⊆ t.val)
    (hlink : InteriorFacetLink U (simplicialTopCellHull M.complex) s t) :
    InteriorFacetAdjacentOn M U s t := by
  classical
  obtain ⟨hne, C, V, δ, hVne, hδ, hminus, hplus, hU⟩ := hlink
  obtain ⟨y, hy⟩ := hVne
  let x : E (m+1) := C.point y 0
  let W : Set (E (m+1)) :=
    C.inversePair ⁻¹' ((V : Set (FacetBase m)) ×ˢ Ioo (-δ) δ)
  have hW : IsOpen W :=
    (V.isOpen.prod isOpen_Ioo).preimage C.inversePair_smooth.continuous
  have hxW : x ∈ W := by
    change C.inversePair (C.point y 0) ∈ (V : Set (FacetBase m)) ×ˢ Ioo (-δ) δ
    rw [C.inversePair_point]
    exact ⟨hy, neg_lt_zero.mpr hδ, hδ⟩
  have hWc : W ⊆ C.cylinder (V : Set (FacetBase m)) (-δ) δ := by
    intro z hz
    exact ⟨C.inversePair z, ⟨hz.1, hz.2.1.le, hz.2.2.le⟩,
      C.point_inversePair z⟩
  have hxminus : x ∈ C.cylinder (V : Set (FacetBase m)) (-δ) 0 :=
    ⟨(y, 0), ⟨hy, neg_nonpos.mpr hδ.le, le_rfl⟩, rfl⟩
  have hxplus : x ∈ C.cylinder (V : Set (FacetBase m)) 0 δ :=
    ⟨(y, 0), ⟨hy, le_rfl, hδ.le⟩, rfl⟩
  have hxf : x ∈ convexHull ℝ (f : Set (E (m+1))) := by
    rw [commonFacet_eq_inter M hne hcard hfs hft, Finset.coe_inter]
    exact M.complex.inter_subset_convexHull s.property.1 t.property.1
      ⟨hminus hxminus, hplus hxplus⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW x hxW
  refine ⟨hne, f, hf, hcard, hfs, hft, x, r, hr, hxf,
    fun z hz => hU (hWc (hball hz)), ?_⟩
  intro z hz
  have hzc := hWc (hball hz)
  rw [C.cylinder_split hδ.le] at hzc
  exact hzc.elim (fun hm => Or.inl (hminus hm)) (fun hp => Or.inr (hplus hp))

/-- A complete common facet meeting the actual open region already
provides the original strong adjacency, including its two-cell ball. -/
theorem interiorFacetAdjacentOn_of_common_facet_point (hd : 0 < d)
    (M : BoundaryFittedMesh D) (U : TopologicalSpace.Opens (E d))
    {s t : simplicialTopCells M.complex} (hne : s ≠ t)
    (f : Finset (E d)) (hf : f ∈ M.complex.faces) (hcard : f.card = d)
    (hfs : f ⊆ s.val) (hft : f ⊆ t.val) (x : E d)
    (hxf : x ∈ convexHull ℝ (f : Set (E d))) (hxU : x ∈ U) :
    InteriorFacetAdjacentOn M U s t := by
  cases d with
  | zero => omega
  | succ m =>
      exact interiorFacetAdjacentOn_of_link M U f hf hcard hfs hft
        (interiorFacetLink_of_common_facet_point M U hne f hf hcard hfs hft x hxf hxU)

end RitzPk.Completion
