import RitzPk.Completion.Planar.TraceAdaptersGeometry
import RitzPk.Completion.Planar.StripAdapters

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open scoped Classical

variable {alpha : ℝ} {p : Parameters} {k : ℕ}

def edgePolynomial (t : PlanarFullTrace k alpha) (e : Fin 4) : totalDegreeSpace 1 k :=
  ![t.F,t.U,t.V,t.B] e

theorem fullTrace_ext {q r : PlanarFullTrace k alpha}
    (hF : q.F = r.F) (hU : q.U = r.U) (hV : q.V = r.V) (hB : q.B = r.B) : q = r := by
  apply (planarTraceTupleEquiv k alpha).injective
  apply Subtype.ext
  exact Prod.ext hF (Prod.ext hU (Prod.ext hV hB))

theorem edgePolynomial_ext {q r : PlanarFullTrace k alpha}
    (h : ∀ e, edgePolynomial q e = edgePolynomial r e) : q = r :=
  fullTrace_ext (h 0) (h 1) (h 2) (h 3)

/-- Equality on the whole edge determines every coefficient. -/
theorem linePolynomial_eq_of_Icc {q r : totalDegreeSpace 1 k}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, lineValue q t = lineValue r t) : q = r := by
  apply linePolynomialOf_injective
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).mono
  intro t ht
  simpa only [Set.mem_setOf_eq, linePolynomialOf_eval] using h t ⟨ht.1.le, ht.2.le⟩

def traceCoordinate {d : ℕ} (i : Fin d) : E d →ₗ[ℝ] ℝ :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).toLinearMap

def edgePathAffine (p : Parameters) (e : Fin 4) : E 1 →ᵃ[ℝ] E 2 :=
  (AffineMap.lineMap
    (ofPoint (RitzPk.PlanarGeometry.parent p.u (edgeVertices e 0)))
    (ofPoint (RitzPk.PlanarGeometry.parent p.u (edgeVertices e 1)))).comp
      (traceCoordinate (0 : Fin 1)).toAffineMap

@[simp] theorem edgePathAffine_linePoint (p : Parameters) (e : Fin 4) (t : ℝ) :
    edgePathAffine p e (linePoint t) = edgePoint p e t := by
  simp [edgePathAffine, traceCoordinate, linePoint, edgePoint, AffineMap.lineMap_apply]
  module

def restrictPolynomialToEdge (p : Parameters) (e : Fin 4) :
    totalDegreeSpace 2 k →ₗ[ℝ] totalDegreeSpace 1 k where
  toFun q := ⟨fun x => q.val (edgePathAffine p e x),
    totalDegree_comp_affine q.property (edgePathAffine p e)⟩
  map_add' q r := rfl
  map_smul' c q := rfl

@[simp] theorem restrictPolynomialToEdge_value (q : totalDegreeSpace 2 k)
    (e : Fin 4) (t : ℝ) :
    lineValue (restrictPolynomialToEdge p e q) t = q.val (edgePoint p e t) := by
  change q.val (edgePathAffine p e (linePoint t)) = _
  rw [edgePathAffine_linePoint]

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

def traceEdgeOwner (e : Fin 4) : R.geometry.Cell :=
  Classical.choose (R.traceEdge_owner_exists e)

theorem traceEdgeOwner_contains (e : Fin 4) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    edgePoint p e t ∈ R.geometry.cells (R.traceEdgeOwner e) :=
  Classical.choose_spec (R.traceEdge_owner_exists e) (traceEdgePoint_mem_hull p e t ht)

def edgeRestriction (e : Fin 4) :
    R.geometry.Trace R.traceGeometry k →ₗ[ℝ] totalDegreeSpace 1 k where
  toFun x := restrictPolynomialToEdge p e
    (((R.geometry.fullTraceGateFromMesh R.traceGeometry k hk).section x).val.val
      (R.traceEdgeOwner e))
  map_add' x y := by
    apply Subtype.ext
    funext t
    simp only [map_add] <;> rfl
  map_smul' c x := by
    apply Subtype.ext
    funext t
    simp only [map_smul] <;> rfl

/-- This is a literal evaluation identity on every point of the edge. -/
theorem edgeRestriction_value (x : R.geometry.Trace R.traceGeometry k)
    (e : Fin 4) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    lineValue (R.edgeRestriction hk e x) t =
      x.val ⟨edgePoint p e t, R.edge_mem e t ht⟩ := by
  let u := (R.geometry.fullTraceGateFromMesh R.traceGeometry k hk).section x
  let y : R.geometry.Boundary := ⟨edgePoint p e t, R.edge_mem e t ht⟩
  have he : R.geometry.root R.traceGeometry k u = x :=
    (R.geometry.fullTraceGateFromMesh R.traceGeometry k hk).rootSection x
  calc
    lineValue (R.edgeRestriction hk e x) t =
        (u.val.val (R.traceEdgeOwner e)).val y.val :=
      restrictPolynomialToEdge_value _ e t
    _ = (u.val.val (R.traceGeometry.rootCell y)).val y.val :=
      u.val.property _ _ _ (R.traceEdgeOwner_contains e t ht) (R.traceGeometry.rootIncident y)
    _ = x.val y := congrArg (fun v : R.geometry.Trace R.traceGeometry k => v.val y) he

theorem trace_value_anchor_zero (x : R.geometry.Trace R.traceGeometry k) :
    x.val R.traceGeometry.anchor = 0 := by
  obtain ⟨u, hu⟩ := x.property
  rw [← hu]
  exact u.property

include R in
theorem alpha_mem_unit : alpha ∈ Icc (0 : ℝ) 1 :=
  ⟨R.positive.alpha_pos.le, by linarith [R.positive.alpha_lt]⟩

/-- F,U,V,B are the complete four polynomial restrictions, with their
actual vertex matching and the inherited anchor F(alpha)=0. -/
def physicalTraceToFull :
    R.geometry.Trace R.traceGeometry k →ₗ[ℝ] PlanarFullTrace k alpha where
  toFun x := {
    F := R.edgeRestriction hk 0 x
    U := R.edgeRestriction hk 1 x
    V := R.edgeRestriction hk 2 x
    B := R.edgeRestriction hk 3 x
    anchor := by
      rw [R.edgeRestriction_value hk x 0 alpha R.alpha_mem_unit]
      have ha : (⟨edgePoint p 0 alpha, R.edge_mem 0 alpha R.alpha_mem_unit⟩ :
          R.geometry.Boundary) = R.traceGeometry.anchor := Subtype.ext R.anchor_eq.symm
      rw [ha]
      exact R.trace_value_anchor_zero x
    r_match := by
      rw [R.edgeRestriction_value hk x 1 0 (by simp),
        R.edgeRestriction_value hk x 0 0 (by simp)]
      exact congrArg x.val (Subtype.ext (by simp [edgePoint, edgeVertices]))
    a_match := by
      rw [R.edgeRestriction_value hk x 1 1 (by simp),
        R.edgeRestriction_value hk x 2 1 (by simp)]
      exact congrArg x.val (Subtype.ext (by simp [edgePoint, edgeVertices]))
    v_match := by
      rw [R.edgeRestriction_value hk x 3 0 (by simp),
        R.edgeRestriction_value hk x 0 1 (by simp)]
      exact congrArg x.val (Subtype.ext (by simp [edgePoint, edgeVertices]))
    p_match := by
      rw [R.edgeRestriction_value hk x 3 1 (by simp),
        R.edgeRestriction_value hk x 2 0 (by simp)]
      exact congrArg x.val (Subtype.ext (by simp [edgePoint, edgeVertices])) }
  map_add' x y := by
    apply fullTrace_ext <;> change R.edgeRestriction hk _ (x+y) = _ <;> exact map_add _ x y
  map_smul' c x := by
    apply fullTrace_ext <;> change R.edgeRestriction hk _ (c • x) = _ <;> exact map_smul _ c x

theorem physicalTraceToFull_edge (x : R.geometry.Trace R.traceGeometry k)
    (e : Fin 4) :
    edgePolynomial (R.physicalTraceToFull hk x) e = R.edgeRestriction hk e x := by
  fin_cases e <;> rfl

theorem physicalTraceToFull_wholeEdge (x : R.geometry.Trace R.traceGeometry k)
    (e : Fin 4) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    lineValue (edgePolynomial (R.physicalTraceToFull hk x) e) t =
      x.val ⟨edgePoint p e t, R.edge_mem e t ht⟩ := by
  rw [R.physicalTraceToFull_edge]
  exact R.edgeRestriction_value hk x e t ht

theorem physicalTraceToFull_injective : Function.Injective (R.physicalTraceToFull hk) := by
  intro x y h
  apply Subtype.ext
  funext a
  obtain ⟨e, t, ht, he⟩ := R.edge_cover a
  have hp := congrArg (fun z => lineValue (edgePolynomial z e) t) h
  rw [R.physicalTraceToFull_wholeEdge hk x e t ht,
    R.physicalTraceToFull_wholeEdge hk y e t ht] at hp
  have ha : (⟨edgePoint p e t, R.edge_mem e t ht⟩ : R.geometry.Boundary) = a := Subtype.ext he
  simpa only [ha] using hp

end PhysicalModel
end RitzPk.Completion.Planar
