import RitzPk.Completion.Geometry.IntrinsicPresentation
import RitzPk.Completion.Public.PolynomialSuppliedVolume

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.P18
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter InnerProductSpace
open scoped Topology NNReal Classical

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Restrict only on the closed facet, retaining the given neighborhood extension. -/
theorem local_presentation (hd : 2 ≤ d) (hq : 1 ≤ q)
    (U : BoundaryRegularRealization Ω 1)
    (hne : (Ω : Set (E d)).Nonempty)
    (hr : HasOneSidedRegularBoundary (Ω : Set (E d)) q)
    (reg : ∀ i, RegularCellExtension (U.mesh.T i) q) :
    ∃ P : BoundaryPresentation Ω q, P.realization = U ∧ ∃ J : P.MixedJoins q, J.selected = ∅ := by
  have hlip := regular_lipschitz (Ω := Ω) hq hr
  obtain ⟨A⟩ := roughGauge_exists (by omega : 0 < d) U.mesh.bounded hne hlip
  obtain ⟨B⟩ := A.level_exists
  obtain ⟨hn,hc⟩ := B.direction_spec ((B.level_regular hq hr).of_le (by exact_mod_cast hq))
  have hd' : 0 < d := by omega
  let N := U.mesh
  have hl : ∀ i, ∃ K : ℝ≥0, LipschitzOnWith K (N.T i).forward (N.T i).refCell := by
    intro i
    obtain ⟨hp,hh⟩ := U.chartBiLipschitz i
    exact ⟨⟨_,hp.le⟩,LipschitzOnWith.of_dist_le_mul (fun x hx y hy => (hh x hx y hy).2)⟩
  let I := {a : Fin N.n × Finset (Fin (d+1)) //
    a.2.card = d ∧ N.physicalFace a.1 a.2 ⊆ frontier (Ω : Set (E d))}
  have hcover : ∀ x ∈ frontier (Ω : Set (E d)), ∃ a : I, x ∈ N.physicalFace a.val.1 a.val.2 := by
    intro x hx
    obtain ⟨i,s,hs,ht,hx'⟩ := SurfaceChart.actual_boundary_facet hd hlip N U.boundaryFitted hl x hx
    exact ⟨⟨(i,s),hs,ht⟩,hx'⟩
  obtain ⟨z,hz⟩ := bounded_open_frontier_nonempty hd' Ω U.mesh.bounded hne
  obtain ⟨j,_⟩ := hcover z hz
  letI : Fintype I := Fintype.ofFinite I
  let e := (Fintype.equivFin I).symm
  let P : BoundaryPresentation Ω q :=
    { realization := U
      oneSided := hlip
      count := Fintype.card I
      count_pos := Fintype.card_pos_iff.mpr ⟨j⟩
      cell := fun i => (e i).val.1
      face := fun i => (e i).val.2
      facet := fun i => (e i).property.1
      cover := by
        ext x
        constructor
        · intro hx
          obtain ⟨i,hi⟩ := mem_iUnion.mp hx
          exact (e i).property.2 hi
        · intro hx
          obtain ⟨i,hi⟩ := hcover x hx
          refine mem_iUnion.mpr ⟨e.symm i,?_⟩
          simpa only [Equiv.apply_symm_apply] using hi
      extension := fun i =>
        { map := (N.T (e i).val.1).forward
          neighborhood := (reg (e i).val.1).neighborhood
          neighborhood_open := (reg (e i).val.1).neighborhood_open
          contains := (FixedChart.referenceFace_subset N _ _).trans (reg (e i).val.1).contains
          regular := (reg (e i).val.1).regular
          agrees := fun x _ => rfl } }
  refine ⟨P,rfl,?_⟩
  · let J : P.MixedJoins q :=
      { selected := ∅
        closed := isClosed_empty
        original := ⟨∅,by simp,by simp⟩
        exact := by
          intro i s hs hem j
          refine ⟨0,Submodule.zero_mem _,?_⟩
          intro x hx
          exact (hem ⟨x,hx,rfl⟩).elim
        normal := B.direction
        normalValid := fun x hx => hn x hx.1
        normalContinuous := hc.mono sdiff_subset }
    exact ⟨J,rfl⟩

end RitzPk.Completion.Geometry.P18
end
