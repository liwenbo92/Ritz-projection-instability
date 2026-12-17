import RitzPk.Completion.Core.PiecewiseAffineFields
import RitzPk.Seeds.PhysicalTraceSection

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set

variable {d : ℕ}

/-- A bijection of literal cells reindexes every polynomial coefficient.
Unlike a general covering index, no full-dimensional uniqueness lemma is
needed for this exact inverse. -/
def reindexMatchedCellsEquiv {ι τ : Type*} (k : ℕ)
    (S : ι → Set (E d)) (T : τ → Set (E d)) (e : ι ≃ τ)
    (he : ∀ i, S i = T (e i)) :
    matchedLocalPk (fun _ : ι => k) S ≃ₗ[ℝ]
      matchedLocalPk (fun _ : τ => k) T where
  toFun u := ⟨fun j => u.val (e.symm j), by
    intro i j x hi hj
    apply u.property (e.symm i) (e.symm j) x
    · simpa only [he, e.apply_symm_apply] using hi
    · simpa only [he, e.apply_symm_apply] using hj⟩
  invFun u := ⟨fun i => u.val (e i), by
    intro i j x hi hj
    exact u.property (e i) (e j) x (he i ▸ hi) (he j ▸ hj)⟩
  left_inv u := by
    apply Subtype.ext
    funext i
    exact congrArg u.val (e.symm_apply_apply i)
  right_inv u := by
    apply Subtype.ext
    funext j
    exact congrArg u.val (e.apply_symm_apply j)
  map_add' u v := by ext j x; rfl
  map_smul' r u := by ext j x; rfl

@[simp] theorem reindexMatchedCellsEquiv_value {ι τ : Type*} (k : ℕ)
    (S : ι → Set (E d)) (T : τ → Set (E d)) (e : ι ≃ τ)
    (he : ∀ i, S i = T (e i))
    (u : matchedLocalPk (fun _ : ι => k) S) (i : ι) (x : E d) :
    ((reindexMatchedCellsEquiv k S T e he u).val (e i)).val x = (u.val i).val x := by
  change (u.val (e.symm (e i))).val x = _
  rw [e.symm_apply_apply]

/-- Geometry-only inputs for physical transport. There are no fields
asserting a field/gauge/trace equivalence, finite-dimensional surrogate,
energy comparison or stationary-response identification. -/
structure PhysicalTraceTransportData (G G' : PhysicalFrameGeometry d)
    (g : G.TraceGeometry) (g' : G'.TraceGeometry) where
  map : E d ≃ₜ E d
  cellIndex : G.Cell ≃ G'.Cell
  cellImage : ∀ i, map '' G.cells i = G'.cells (cellIndex i)
  cellAffine : ∀ i, ∃ A : E d ≃ᵃ[ℝ] E d, EqOn map A (G.cells i)
  boundary : G.Boundary ≃ G'.Boundary
  boundaryValue : ∀ x, (boundary x).val = map x.val
  anchor : boundary g.anchor = g'.anchor
  childIndex : Fin G.count ≃ Fin G'.count
  childConjugacy : ∀ i (x : G.Boundary),
    map ((G.child i).apply x.val) =
      (G'.child (childIndex i)).apply (boundary x).val

namespace PhysicalTraceTransportData
variable {G G' : PhysicalFrameGeometry d} {g : G.TraceGeometry} {g' : G'.TraceGeometry}
variable (D : PhysicalTraceTransportData G G' g g') (k : ℕ)

/-- Full fields, with a polynomial inverse on every actual cell. -/
def fields : G.Fields k ≃ₗ[ℝ] G'.Fields k :=
  (piecewiseAffineMatchedEquiv D.map D.map.injective (fun _ : G.Cell => k)
    G.cells (fun i => (D.cellAffine i).choose)
    (fun i => (D.cellAffine i).choose_spec)).trans
      (reindexMatchedCellsEquiv k (fun i => D.map '' G.cells i)
        G'.cells D.cellIndex D.cellImage)

theorem fields_value (u : G.Fields k) (i : G.Cell) {x : E d}
    (hx : x ∈ G.cells i) :
    ((D.fields k u).val (D.cellIndex i)).val (D.map x) = (u.val i).val x := by
  change ((reindexMatchedCellsEquiv k (fun i => D.map '' G.cells i)
    G'.cells D.cellIndex D.cellImage
    (piecewiseAffineMatchedEquiv D.map D.map.injective (fun _ : G.Cell => k)
      G.cells (fun i => (D.cellAffine i).choose)
      (fun i => (D.cellAffine i).choose_spec) u)).val (D.cellIndex i)).val (D.map x) = _
  rw [reindexMatchedCellsEquiv_value]
  exact piecewiseAffineMatchedEquiv_value _ _ _ _ _ _ u i hx

/-- A trace selector may choose any incident cell. Its value agrees with
the image of the old selected cell by actual whole-face matching. -/
theorem fields_value_at_incident (u : G.Fields k) (i : G.Cell) (j : G'.Cell)
    {x : E d} (hx : x ∈ G.cells i) (hx' : D.map x ∈ G'.cells j) :
    ((D.fields k u).val j).val (D.map x) = (u.val i).val x := by
  calc
    _ = ((D.fields k u).val (D.cellIndex i)).val (D.map x) :=
      (D.fields k u).property j (D.cellIndex i) (D.map x) hx'
        (D.cellImage i ▸ mem_image_of_mem D.map hx)
    _ = _ := D.fields_value k u i hx

theorem map_anchor : D.map g.anchor.val = g'.anchor.val := by
  rw [← D.boundaryValue g.anchor, D.anchor]

theorem fields_anchor (u : G.Fields k) :
    ((D.fields k u).val (g'.rootCell g'.anchor)).val g'.anchor.val =
      (u.val (g.rootCell g.anchor)).val g.anchor.val := by
  rw [← D.map_anchor]
  exact D.fields_value_at_incident k u (g.rootCell g.anchor)
    (g'.rootCell g'.anchor) (g.rootIncident g.anchor)
    (by rw [D.map_anchor]; exact g'.rootIncident g'.anchor)

/-- Exactly the same one-anchor gauge is transported. Raw values on all
child boundaries are retained until the original quotient operation. -/
def gauge : G.Gauge g k ≃ₗ[ℝ] G'.Gauge g' k where
  toFun u := ⟨D.fields k u.val, by
    change ((D.fields k u.val).val (g'.rootCell g'.anchor)).val g'.anchor.val = 0
    rw [D.fields_anchor k u.val]
    exact u.property⟩
  invFun u := ⟨(D.fields k).symm u.val, by
    change (((D.fields k).symm u.val).val (g.rootCell g.anchor)).val g.anchor.val = 0
    rw [← D.fields_anchor k ((D.fields k).symm u.val), (D.fields k).apply_symm_apply]
    exact u.property⟩
  left_inv u := by apply Subtype.ext; exact (D.fields k).symm_apply_apply u.val
  right_inv u := by apply Subtype.ext; exact (D.fields k).apply_symm_apply u.val
  map_add' u v := by apply Subtype.ext; exact (D.fields k).map_add u.val v.val
  map_smul' r u := by apply Subtype.ext; exact (D.fields k).map_smul r u.val

theorem gauge_value (u : G.Gauge g k) (i : G.Cell) {x : E d}
    (hx : x ∈ G.cells i) :
    ((D.gauge k u).val.val (D.cellIndex i)).val (D.map x) =
      (u.val.val i).val x := D.fields_value k u.val i hx

theorem rawRoot_value (u : G.Gauge g k) (x : G.Boundary) :
    G'.rawRoot g' k (D.gauge k u) (D.boundary x) = G.rawRoot g k u x := by
  change ((D.fields k u.val).val (g'.rootCell (D.boundary x))).val
    (D.boundary x).val = (u.val.val (g.rootCell x)).val x.val
  rw [D.boundaryValue]
  exact D.fields_value_at_incident k u.val (g.rootCell x)
    (g'.rootCell (D.boundary x)) (g.rootIncident x)
    (by rw [← D.boundaryValue]; exact g'.rootIncident (D.boundary x))

theorem rawChild_value (u : G.Gauge g k) (i : Fin G.count) (x : G.Boundary) :
    G'.rawChild g' k (D.childIndex i) (D.gauge k u) (D.boundary x) =
      G.rawChild g k i u x := by
  change ((D.fields k u.val).val (g'.childCell (D.childIndex i) (D.boundary x))).val
    ((G'.child (D.childIndex i)).apply (D.boundary x).val) =
      (u.val.val (g.childCell i x)).val ((G.child i).apply x.val)
  rw [← D.childConjugacy i x]
  exact D.fields_value_at_incident k u.val (g.childCell i x)
    (g'.childCell (D.childIndex i) (D.boundary x)) (g.childIncident i x)
    (by rw [D.childConjugacy]; exact g'.childIncident (D.childIndex i) (D.boundary x))

theorem quotientChild_value (u : G.Gauge g k) (i : Fin G.count) (x : G.Boundary) :
    G'.quotientChild g' k (D.childIndex i) (D.gauge k u) (D.boundary x) =
      G.quotientChild g k i u x := by
  change G'.rawChild g' k (D.childIndex i) (D.gauge k u) (D.boundary x) -
    G'.rawChild g' k (D.childIndex i) (D.gauge k u) g'.anchor =
      G.rawChild g k i u x - G.rawChild g k i u g.anchor
  rw [← D.anchor, D.rawChild_value, D.rawChild_value]

/-- The trace spaces are the actual ranges of root restriction. Both
directions use the full physical gauge equivalence, so no trace-range
surjectivity or dimension equality is postulated. -/
def trace : G.Trace g k ≃ₗ[ℝ] G'.Trace g' k where
  toFun x := ⟨fun y => x.val (D.boundary.symm y), by
    obtain ⟨u, hu⟩ := x.property
    refine ⟨D.gauge k u, ?_⟩
    funext y
    have hy := D.rawRoot_value k u (D.boundary.symm y)
    rw [D.boundary.apply_symm_apply, hu] at hy
    exact hy⟩
  invFun x := ⟨fun y => x.val (D.boundary y), by
    obtain ⟨u, hu⟩ := x.property
    refine ⟨(D.gauge k).symm u, ?_⟩
    funext y
    have hy := D.rawRoot_value k ((D.gauge k).symm u) y
    rw [(D.gauge k).apply_symm_apply, hu] at hy
    exact hy.symm⟩
  left_inv x := by
    apply Subtype.ext
    funext y
    change x.val (D.boundary.symm (D.boundary y)) = x.val y
    rw [D.boundary.symm_apply_apply]
  right_inv x := by
    apply Subtype.ext
    funext y
    change x.val (D.boundary (D.boundary.symm y)) = x.val y
    rw [D.boundary.apply_symm_apply]
  map_add' x y := by apply Subtype.ext; rfl
  map_smul' r x := by apply Subtype.ext; rfl

theorem trace_value (x : G.Trace g k) (y : G.Boundary) :
    (D.trace k x).val (D.boundary y) = x.val y := by
  change x.val (D.boundary.symm (D.boundary y)) = x.val y
  rw [D.boundary.symm_apply_apply]

theorem root_commutes (u : G.Gauge g k) :
    G'.root g' k (D.gauge k u) = D.trace k (G.root g k u) := by
  apply Subtype.ext
  funext y
  obtain ⟨x, rfl⟩ := D.boundary.surjective y
  exact (D.rawRoot_value k u x).trans (D.trace_value k (G.root g k u) x).symm

/-- Complete quotient-child commutation for the original physical
response frames. The cap/trace gate is used only to codomain-restrict an
already proved equality of whole boundary functions. -/
theorem child_commutes
    (hc : ∀ i : G.Cell, IsCompact (G.cells i)) (gate : G.FullTraceGate g k)
    (hc' : ∀ i : G'.Cell, IsCompact (G'.cells i)) (gate' : G'.FullTraceGate g' k)
    (i : Fin G.count) (u : G.Gauge g k) :
    (G'.responseFrame g' k hc' gate').child (D.childIndex i) (D.gauge k u) =
      D.trace k ((G.responseFrame g k hc gate).child i u) := by
  apply Subtype.ext
  funext y
  obtain ⟨x, rfl⟩ := D.boundary.surjective y
  exact (D.quotientChild_value k u i x).trans
    (D.trace_value k ((G.responseFrame g k hc gate).child i u) x).symm

end PhysicalTraceTransportData
end RitzPk.Completion
