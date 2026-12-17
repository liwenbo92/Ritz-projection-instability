import RitzPk.Completion.Geometry.HostChartTransport

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped Topology

variable {d : ℕ}

theorem open_forward_image (T : MappedCell d)
    (hF : MapsTo T.forward (interior T.refCell) (interior T.cell))
    {S : Set (E d)} (hS : IsOpen S) (hsub : S ⊆ interior T.refCell) :
    IsOpen (T.forward '' S) := by
  have he : T.forward '' S = interior T.cell ∩ T.inverse ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hF (hsub hx),by simpa only [mem_preimage,T.leftInverse (interior_subset (hsub hx))] using hx⟩
    · rintro ⟨hy,hinv⟩
      exact ⟨T.inverse y,hinv,T.rightInverse (interior_subset hy)⟩
  rw [he]
  exact (T.inverseCont.mono interior_subset).isOpen_inter_preimage isOpen_interior hS

theorem image_interior_subset (T : MappedCell d)
    (hF : MapsTo T.forward (interior T.refCell) (interior T.cell))
    {S : Set (E d)} (hsub : S ⊆ T.refCell) :
    T.forward '' interior S ⊆ interior (T.forward '' S) :=
  interior_maximal (Set.image_mono interior_subset)
    (open_forward_image T hF isOpen_interior (interior_mono hsub))

theorem image_interior_nonempty (T : MappedCell d)
    (hF : MapsTo T.forward (interior T.refCell) (interior T.cell))
    {S : Set (E d)} (hsub : S ⊆ T.refCell) (hne : (interior S).Nonempty) :
    (interior (T.forward '' S)).Nonempty :=
  (hne.image _).mono (image_interior_subset T hF hsub)

/-- The reverse interior inclusion is available on a strictly interior
reference set. It follows from ordinary relative continuity and the
actual chart inverse; no ambient extension of the chart is used. -/
theorem image_interior_of_inside (T : MappedCell d)
    (hF : MapsTo T.forward (interior T.refCell) (interior T.cell))
    {S : Set (E d)} (hS : S ⊆ interior T.refCell) :
    T.forward '' interior S = interior (T.forward '' S) := by
  apply Set.Subset.antisymm
  · exact image_interior_subset T hF (hS.trans interior_subset)
  · intro y hy
    obtain ⟨x,hxS,hxy⟩ := interior_subset hy
    have hopen : IsOpen (interior T.refCell ∩
        T.forward ⁻¹' interior (T.forward '' S)) :=
      (T.forwardCont.mono interior_subset).isOpen_inter_preimage
        isOpen_interior isOpen_interior
    have hsub : interior T.refCell ∩
        T.forward ⁻¹' interior (T.forward '' S) ⊆ S := by
      intro z hz
      obtain ⟨w,hw,he⟩ := interior_subset hz.2
      exact (chart_forward_injOn T (interior_subset (hS hw))
        (interior_subset hz.1) he) ▸ hw
    refine ⟨x,interior_maximal hsub hopen ⟨hS hxS,?_⟩,hxy⟩
    simpa only [mem_preimage,hxy] using hy

/-- Compactness of the original closed reference cell makes the actual
image of every contained closure closed. Thus closure commutes with the
original chart on that set, without a global homeomorphism. -/
theorem image_closure (T : MappedCell d) {S : Set (E d)}
    (hS : closure S ⊆ T.refCell) :
    T.forward '' closure S = closure (T.forward '' S) := by
  apply Set.Subset.antisymm
  · exact (T.forwardCont.mono hS).image_closure
  · apply closure_minimal (Set.image_mono subset_closure)
    exact (((chart_ref_compact T).of_isClosed_subset isClosed_closure hS).image_of_continuousOn (T.forwardCont.mono hS)).isClosed

theorem image_frontier_subset (T : MappedCell d)
    (hF : MapsTo T.forward (interior T.refCell) (interior T.cell))
    {S : Set (E d)} (hsub : S ⊆ T.refCell) (hc : IsCompact S) :
    frontier (T.forward '' S) ⊆ T.forward '' frontier S := by
  intro y hy
  have hclosed : IsClosed (T.forward '' S) :=
    (hc.image_of_continuousOn (T.forwardCont.mono hsub)).isClosed
  have hyS : y ∈ T.forward '' S := by
    have hh := frontier_subset_closure hy
    rwa [hclosed.closure_eq] at hh
  obtain ⟨x,hx,rfl⟩ := hyS
  refine ⟨x,?_,rfl⟩
  rw [frontier,hc.isClosed.closure_eq]
  refine ⟨hx,?_⟩
  intro hxInt
  exact hy.2 (image_interior_subset T hF hsub (mem_image_of_mem T.forward hxInt))

theorem chart_image_eq_of_image_eq (T : MappedCell d)
    {S K : Set (E d)} (hS : S ⊆ T.refCell) (hK : K ⊆ T.refCell)
    (he : T.forward '' S=T.forward '' K) : S=K := by
  have hsub {A B : Set (E d)} (hA : A ⊆ T.refCell) (hB : B ⊆ T.refCell)
      (hAB : T.forward '' A=T.forward '' B) : A ⊆ B := by
    intro x hx
    have hf : T.forward x ∈ T.forward '' B := hAB ▸ mem_image_of_mem T.forward hx
    obtain ⟨y,hy,hyx⟩ := hf
    have heq := chart_forward_injOn T (hB hy) (hA hx) hyx
    exact heq ▸ hy
  exact Set.Subset.antisymm (hsub hS hK he) (hsub hK hS he.symm)

end RitzPk.Completion.Geometry.Host
