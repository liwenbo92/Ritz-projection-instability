import RitzPk.Completion.Geometry.ChamberConstruction
import RitzPk.Completion.Public.ReturnMetric

/-! Construct a complete order-preserving two-level return on the
actual closed mesh. The fresh patch is inserted in the second slot by
TwinInsertion. No existence hypothesis for a raw family is used. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Twin
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
open RitzPk.Completion.Geometry PersistentReference Set Metric
open scoped Classical
variable {d m a b : ℕ} {Ω : TopologicalSpace.Opens (E d)} {R : FixedRealization Ω}
    {I : Grid.InitialReservoir R}

theorem slot_card (v : Transition.Addr d a) :
    (basisCellVertices (Transition.basis v (Equiv.refl (Fin d)))).card = d+1 := by
  letI : DecidableEq (Fin d → ℝ) := fun a b => Classical.propDecidable (a = b)
  unfold basisCellVertices
  refine (Finset.card_image_of_injective _
    (Transition.basis v (Equiv.refl (Fin d))).ind.injective).trans ?_
  simp

set_option maxHeartbeats 2800000 in
theorem jump_exists (hd : 0 < d) (X : Active I m) {M : ℝ}
    (hM : 0 < M) (hm : Measured I M) (ha : d+5 ≤ a) (hab : a ≤ b) :
    Nonempty (Jump X a b M⁻¹ M (M^2)) := by
  obtain ⟨K,hK⟩ := Chamber.exists_filling d hab
  let T := X.subdivision.realization
  let hn := Transition.count_pos b
  let G := ReturnTransport.mixed T.mesh X.order X.active (2^b) hn K hK.finite hK.space hK.rim
  have he : G.complex X.active = ReturnTransport.push X.current K :=
    ReturnTransport.central T.mesh X.order X.active (2^b) hn K hK.finite hK.space hK.rim
  let S := ReturnTransport.subgrid T G
  let O := ReturnOrder.order X.order S
  let v := Chamber.Digits.address d m ha
  let B := fun t => Transition.basis (v t) (Equiv.refl (Fin d))
  let s := fun t => basisCellVertices (B t)
  have hs (t : Bool) : s t ∈ K.faces := hK.deep (v t) (Chamber.Digits.deep d m ha t) (Equiv.refl _)
  have hc (t : Bool) : (s t).card = d+1 := slot_card (v t)
  let ix := fun t => ReturnTransport.index (R := T) G (s t) (hs t) (hc t) he
  have hp (t : Bool) : S.parent (ix t) = X.active :=
    ReturnTransport.index_parent (R := T) G he (hs t) (hc t)
  have hne : ix false ≠ ix true :=
    ReturnTransport.index_ne (R := T) G he (hs false) (hc false)
      (hs true) (hc true) (Chamber.Digits.distinct m hd ha)
  have hpos (t : Bool) : ∀ j, orderedReferenceBasis S.mesh O (ix t) j =
      shiftAt I (m+a) t + dyadic (m+a) • I.basis j := by
    have h : orderedReferenceBasis S.mesh O (ix t) =
        macroGridCellBasis X.current (2^a) (Transition.count_pos a) (v t)
          (Equiv.refl (Fin d)) :=
      ReturnTransport.slot_chain (R := T) G he (hs t) (hc t) (v t) (Equiv.refl _) rfl
    rw [h]
    exact X.position_step ha t
  let x := shiftAt I (m+a) false
  let y := shiftAt I (m+a) true
  have hx := hpos false
  have hy := hpos true
  refine ⟨{
    grid := S, order := O, kept := ix false, host := ix true,
    kept_parent := hp false, host_parent := hp true, different := hne,
    offset := x, basis_eq := hx, shift := y,
    kept_aligned := rfl, host_aligned := rfl, host_eq := ?_,
    local_bounds := ?_, exterior := ?_ }⟩
  · exact (orderedReferenceBasis_hull S.mesh O (ix true)).symm.trans
      (translated_hull _ I.basis y (m+a) hy)
  · intro t ht
    obtain ⟨u,hu,hcard,hcell⟩ := ReturnTransport.active_cell (R := T) G he t ht
    exact measured_cell X hd hM hm hK.centers hu hcard hcell
  · intro t ht
    exact ReturnTransport.exterior_basis (R := T) G t
      (ReturnTransport.exterior T.mesh X.order X.active (2^b) hn K
        hK.finite hK.space hK.rim (S.parent t) ht)

/-- Every initial reservoir admits a uniform geometric step before
the clock, the seed depth and any external grading are chosen. -/
theorem local_grids (hd : 0 < d) (I : Grid.InitialReservoir R) :
    Nonempty (LocalGrids I) := by
  obtain ⟨M,hM,hm⟩ := measured_exists hd I
  refine ⟨{
    lo := M⁻¹, up := M, κ := M^2, lo_pos := inv_pos.mpr hM, up_pos := hM,
    κ_pos := pow_pos hM 2, gap := d+5, gap_pos := by positivity, jump := ?_ }⟩
  intro m X a b ha hab
  exact jump_exists hd X hM hm ha hab

end RitzPk.Completion.Public.PolynomialHistory.Twin
