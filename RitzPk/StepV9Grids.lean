import RitzPk.StepV9Copy
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Centered
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar RitzMain.Geometry.SmoothCut
open RitzPk.Completion.Geometry PersistentReference Set Metric
open RitzPk.FitV8.Step (full hull target site Subdivision lemma_G1_frame)
open scoped Classical
variable {d m a b : ℕ} {Ω : TopologicalSpace.Opens (E d)} {R : FixedRealization Ω}
    {I : Grid.InitialReservoir R}

set_option maxHeartbeats 3000000 in
theorem local_grids (hd : 0 < d) (I : Grid.InitialReservoir R) :
    Nonempty (LocalGrids I) := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  letI : Nontrivial (E d) := inferInstance
  obtain ⟨A,L,M,hL,hM,hgrid⟩ := lemma_G1_frame hd (macroLinearEquiv I.basis)
  refine ⟨{
    lo := M⁻¹, up := M, κ := M^2, lo_pos := inv_pos.mpr hM, up_pos := hM,
    κ_pos := pow_pos hM 2, gap := A+1, gap_pos := by positivity, jump := ?_ }⟩
  intro m X a b ha hab
  obtain ⟨K,hK,hm⟩ := hgrid a b (by omega) hab
  let T := X.subdivision.realization
  let hn := Transition.count_pos b
  let G := ReturnTransport.mixed T.mesh X.order X.active (2^b) hn K hK.finite hK.space hK.boundary
  have he : G.complex X.active = ReturnTransport.push X.current K :=
    ReturnTransport.central T.mesh X.order X.active (2^b) hn K hK.finite hK.space hK.boundary
  let S := ReturnTransport.subgrid T G
  let O := ReturnOrder.order X.order S
  have hz (t : Bool) := hK.sites (if t then 2 else 0) (by split <;> decide)
  choose s hs hc hh using hz
  let ix := fun t => ReturnTransport.index (R := T) G (s t) (hs t) (hc t) he
  have hp (t : Bool) : S.parent (ix t) = X.active :=
    ReturnTransport.index_parent (R := T) G he (hs t) (hc t)
  have hpos (t : Bool) : ∀ j, orderedReferenceBasis S.mesh O (ix t) j =
      shiftAt I (m+a) t + dyadic (m+a) • I.basis j := by
    apply ReturnOrder.sorted_copy X.order S (ix t) (points I (m+a) t)
    · exact (index_cell (R := T) G he (hs t) (hc t)).trans
        (by rw [hh t]; exact copy_hull X t)
    · rw [hp]
      exact copy_order X t
  have hne : ix false ≠ ix true := by
    intro eq
    have hv := hpos false 0
    rw [eq,hpos true] at hv
    exact shift_ne hd I (m+a) (add_right_cancel hv.symm)
  let x := shiftAt I (m+a) false
  let y := shiftAt I (m+a) true
  have hx := hpos false
  have hy := hpos true
  refine ⟨{
    grid := S, order := O, kept := ix false, host := ix true,
    kept_parent := hp false, host_parent := hp true, different := hne,
    offset := x, basis_eq := hx, shift := y,
    kept_aligned := rfl, host_aligned := rfl, host_eq := ?_,
    realized := ?_, local_bounds := ?_, exterior := ?_ }⟩
  · exact (orderedReferenceBasis_hull S.mesh O (ix true)).symm.trans
      (Twin.translated_hull _ I.basis y (m+a) hy)
  · refine ⟨K,L,hL,hK,?_⟩
    intro Q
    constructor
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨u,hu,hcard,hcell⟩ := ReturnTransport.active_cell (R := T) G he t ht
      exact ⟨u,⟨hu,hcard⟩,hcell.symm⟩
    · rintro ⟨u,⟨hu,hcard⟩,rfl⟩
      exact ⟨_,ReturnTransport.index_parent (R := T) G he hu hcard,
        index_cell (R := T) G he hu hcard⟩
  · intro t ht
    obtain ⟨u,hu,hcard,hcell⟩ := ReturnTransport.active_cell (R := T) G he t ht
    exact measured_cell X hd hM hm hu hcard hcell
  · intro t ht
    exact ReturnTransport.exterior_basis (R := T) G t
      (ReturnTransport.exterior T.mesh X.order X.active (2^b) hn K
        hK.finite hK.space hK.boundary (S.parent t) ht)

end RitzPk.Completion.Public.PolynomialHistory.Centered
