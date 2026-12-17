import RitzPk.Seeds.PhysicalFrame
import RitzPk.Response.TreePairing

/-! Common-constant reconstruction for recursive physical fields. Raw
trace values are used at actual shared boundaries; the quotient is used
only for response and energy. No independent resetting of children. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory
variable {d : ℕ}
namespace PhysicalFrameGeometry
variable (G : PhysicalFrameGeometry d) (g : G.TraceGeometry) (k : ℕ)

def restoreFrame (u : G.Gauge g k) (c : ℝ) : G.Fields k :=
  u.val+constantMatched (fun _ : G.Cell => k) G.cells c

theorem restoreFrame_root (u : G.Gauge g k) (c : ℝ) (x : G.Boundary) :
    ((G.restoreFrame g k u c).val (g.rootCell x)).val x.val = G.rawRoot g k u x+c := rfl

theorem restoreFrame_child (u : G.Gauge g k) (c : ℝ) (i : Fin G.count) (x : G.Boundary) :
    ((G.restoreFrame g k u c).val (g.childCell i x)).val ((G.child i).apply x.val) = G.rawChild g k i u x+c := rfl

/-- Child constant is inherited from the full parent-child trace at the
anchor; the quotient transfer retains all other coordinates. -/
def inheritedChildConstant (u : G.Gauge g k) (c : ℝ) (i : Fin G.count) : ℝ :=
  G.rawChild g k i u g.anchor+c

theorem restoreFrame_child_trace (u v : G.Gauge g k) (c : ℝ) (i : Fin G.count)
    (hmatch : G.rawRoot g k v = G.quotientChild g k i u) (x : G.Boundary) :
    ((G.restoreFrame g k v (G.inheritedChildConstant g k u c i)).val (g.rootCell x)).val x.val =
      ((G.restoreFrame g k u c).val (g.childCell i x)).val ((G.child i).apply x.val) := by
  rw [G.restoreFrame_root,G.restoreFrame_child,hmatch]
  change G.rawChild g k i u x-G.rawChild g k i u g.anchor+(G.rawChild g k i u g.anchor+c) = _
  ring

/-- Adding the actual common constant leaves the physical polynomial
cell derivatives unchanged. This includes both sides of every pairing. -/
theorem restoreFrame_gradient (u : G.Gauge g k) (c : ℝ) (i : G.Cell) (x : E d) :
    gradient ((G.restoreFrame g k u c).val i).val x = gradient (u.val.val i).val x := by
  change gradient (fun y => (u.val.val i).val y+c) x = _
  have hp := (totalDegree_contDiff (u.val.val i).property).differentiable (by simp) x
  unfold gradient
  rw [(hp.hasFDerivAt.add_const c).fderiv]

theorem restoreFrame_energy (u v : G.Gauge g k) (a b : ℝ) :
    matchedEnergy (G.restoreFrame g k u a) (G.restoreFrame g k v b) = matchedEnergy u.val v.val := by
  unfold matchedEnergy
  apply Finset.sum_congr rfl
  intro i hi
  apply integral_congr_ae
  filter_upwards [] with x
  rw [G.restoreFrame_gradient,G.restoreFrame_gradient]
end PhysicalFrameGeometry
end RitzPk
