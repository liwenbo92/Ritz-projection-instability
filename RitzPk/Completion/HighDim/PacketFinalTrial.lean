import RitzPk.Completion.HighDim.PacketTraceGeometry
import RitzPk.Completion.Core.PiecewiseAffineFields

/-!
# The same scalar trial in the complete final polynomial space

Each source polynomial is pulled through the inverse of the actual
cell affine equivalence.  The literal top-cell image equivalence then
reindexes these polynomials onto the final physical frame.  Whole-cell
values agree with the already constructed scalar trial because that
trial is invariant under the same localized shear.  One root anchor is
subtracted once, retaining all raw child constants.

This is an all-degree field construction for k >= 1, not an embedding of
a P1 Ritz equation into a higher-degree minimization problem.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim
open Set RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzPk.PacketPacking RitzPk.Completion
open scoped Classical

namespace PreparedPacketShear
variable {n k : ℕ} {p : PacketParameters (n+2) k} {G : PacketGeometry p}
  (S : PreparedPacketShear G) (C : CompletedPacketCollar S.mesh)

/-- The actual final top cells carry matched degree-at-most-k
polynomials reproducing the same complete scalar trial. -/
theorem final_matched_field :
    ∃ u : (S.physicalGeometry C).Fields k,
      ∀ i x, x ∈ (S.physicalGeometry C).cells i →
        (u.val i).val x=S.patches.physicalFull x := by
  obtain ⟨u,hu⟩ := S.mesh.physical_matched_field p.degree
  let A : simplicialTopCells S.sourceFrameMesh.complex →
      E (n+2) ≃ᵃ[ℝ] E (n+2) := fun i => (S.frameAffineEquivalences i).choose
  have hA : ∀ i, EqOn S.map (A i) (simplicialTopCellHull S.sourceFrameMesh.complex i) :=
    fun i => (S.frameAffineEquivalences i).choose_spec
  let v := piecewiseAffineMatchedEquiv S.map S.map.injective
    (fun _ : simplicialTopCells S.sourceFrameMesh.complex => k)
    (simplicialTopCellHull S.sourceFrameMesh.complex) A hA u
  let e := piecewiseAffineMeshTopCellEquiv S.sourceFrameMesh S.map S.frameAffineEquivalences
  have hcell (i : (S.physicalGeometry C).Cell) :
      S.map '' simplicialTopCellHull S.sourceFrameMesh.complex (e.symm i)=
        (S.physicalGeometry C).cells i := by
    have h := piecewiseAffineMeshTopCellEquiv_hull
      S.sourceFrameMesh S.map S.frameAffineEquivalences (e.symm i)
    change (S.physicalGeometry C).cells (e (e.symm i))=
      S.map '' simplicialTopCellHull S.sourceFrameMesh.complex (e.symm i) at h
    simpa only [e.apply_symm_apply] using h.symm
  have hvalue (i : (S.physicalGeometry C).Cell) (x : E (n+2))
      (hx : x ∈ (S.physicalGeometry C).cells i) :
      (v.val (e.symm i)).val x=S.patches.physicalFull x := by
    rw [← hcell i] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    calc
      _ = (u.val (e.symm i)).val y :=
        piecewiseAffineMatchedEquiv_value S.map S.map.injective
          (fun _ : simplicialTopCells S.sourceFrameMesh.complex => k)
          (simplicialTopCellHull S.sourceFrameMesh.complex) A hA u (e.symm i) hy
      _ = S.patches.physicalFull y := hu (e.symm i) y hy
      _ = S.patches.physicalFull (S.map y) :=
        (congrFun S.trialInvariant.1 y).symm
  exact ⟨⟨fun i => v.val (e.symm i),fun i j x hi hj =>
    (hvalue i x hi).trans (hvalue j x hj).symm⟩,hvalue⟩

def finalMatchedField : (S.physicalGeometry C).Fields k :=
  (S.final_matched_field C).choose

theorem finalMatchedField_value (i : (S.physicalGeometry C).Cell)
    {x : E (n+2)} (hx : x ∈ (S.physicalGeometry C).cells i) :
    ((S.finalMatchedField C).val i).val x=S.patches.physicalFull x :=
  (S.final_matched_field C).choose_spec i x hx

/-- A single physical root anchor fixes the gauge on all final cells. -/
def finalTrial : (S.physicalGeometry C).Gauge (S.traceGeometry C) k :=
  gaugeSplit (fun _ : (S.physicalGeometry C).Cell => k)
    (S.physicalGeometry C).cells
    ((S.traceGeometry C).rootCell (S.traceGeometry C).anchor)
    (S.traceGeometry C).anchor.val (S.finalMatchedField C)

theorem finalTrial_value (i : (S.physicalGeometry C).Cell)
    {x : E (n+2)} (hx : x ∈ (S.physicalGeometry C).cells i) :
    ((S.finalTrial C).val.val i).val x=
      S.patches.physicalFull x-S.patches.physicalFull (S.traceGeometry C).anchor.val := by
  change ((S.finalMatchedField C).val i).val x-
    ((S.finalMatchedField C).val
      ((S.traceGeometry C).rootCell (S.traceGeometry C).anchor)).val
        (S.traceGeometry C).anchor.val=_
  rw [S.finalMatchedField_value C i hx,
    S.finalMatchedField_value C _ ((S.traceGeometry C).rootIncident (S.traceGeometry C).anchor)]

def finalTrialProfile (z : E ((n+2)-1)) : ℝ :=
  S.patches.physicalProfile z-S.patches.physicalFull (S.traceGeometry C).anchor.val

theorem finalTrial_tangential (i : (S.physicalGeometry C).Cell)
    {x : E (n+2)} (hx : x ∈ (S.physicalGeometry C).cells i)
    (hs : |p.normalCoordinate x| ≤ 2*routingSlabWidth p.M) :
    ((S.finalTrial C).val.val i).val x=S.finalTrialProfile C (p.tangentialProjection x) := by
  rw [S.finalTrial_value C i hx]
  have hwidth : routingSlabWidth p.M ≤ p.ratio := by
    have hw : routingSlabWidth p.M < p.ratio/4 :=
      (routingSlabWidth_bounds p.packing_dimension p.packing_large).2
    have hr := p.ratio_pos
    linarith
  rw [PacketGeometry.constantNetworkTrial_moving_slab (p := p) S.patches hwidth hs]
  rfl

theorem finalTrial_root (x : (S.physicalGeometry C).Boundary) :
    (S.physicalGeometry C).rawRoot (S.traceGeometry C) k (S.finalTrial C) x=
      PacketParameters.ridge (x.val (0 : Fin (n+2)))-
      PacketParameters.ridge ((S.traceGeometry C).anchor.val (0 : Fin (n+2))) := by
  change ((S.finalTrial C).val.val ((S.traceGeometry C).rootCell x)).val x.val=_
  rw [S.finalTrial_value C _ ((S.traceGeometry C).rootIncident x),
    G.constantNetworkTrial_root S.patches x.property,
    G.constantNetworkTrial_root S.patches (S.traceGeometry C).anchor.property]

/-- Raw child constants are kept.  Only the common root anchor has been
subtracted, so this is stronger than a quotient-trace statement. -/
theorem finalTrial_children (i : Fin p.childCount)
    (x : (S.physicalGeometry C).Boundary) :
    (S.physicalGeometry C).rawChild (S.traceGeometry C) k i (S.finalTrial C) x=
      (1/2 : ℝ)*PacketParameters.ridge (x.val (0 : Fin (n+2)))+
        (if p.stage i then 1/2 else 0)-
      PacketParameters.ridge ((S.traceGeometry C).anchor.val (0 : Fin (n+2))) := by
  change ((S.finalTrial C).val.val ((S.traceGeometry C).childCell i x)).val
    ((G.child i).apply x.val)=_
  rw [S.finalTrial_value C _ (x := (G.child i).apply x.val) ((S.traceGeometry C).childIncident i x),
    G.constantNetworkTrial_child S.patches i x.property,
    G.constantNetworkTrial_root S.patches (S.traceGeometry C).anchor.property]

end PreparedPacketShear
end RitzPk.Completion.HighDim
