import RitzPk.Completion.Planar.TraceAdaptersRestriction

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open scoped Classical

variable {alpha : ℝ} {p : Parameters} {k : ℕ}

theorem edgePoint_F (p : Parameters) (t : ℝ) :
    edgePoint p 0 t = ofPoint (0, RitzPk.PlanarGeometry.s p.u+p.u-p.u*t) := by
  ext i
  fin_cases i <;>
    simp [edgePoint, edgeVertices, RitzPk.PlanarGeometry.parent, ofPoint,
      PiLp.add_apply, PiLp.smul_apply] <;> ring

theorem edgePoint_U (p : Parameters) (t : ℝ) :
    edgePoint p 1 t = ofPoint (t, (RitzPk.PlanarGeometry.s p.u+p.u)*(1-t)) := by
  ext i
  fin_cases i <;>
    simp [edgePoint, edgeVertices, RitzPk.PlanarGeometry.parent, ofPoint,
      PiLp.add_apply, PiLp.smul_apply] <;> ring

theorem edgePoint_V (p : Parameters) (t : ℝ) :
    edgePoint p 2 t = ofPoint (p.u+(1-p.u)*t, RitzPk.PlanarGeometry.s p.u*(1-t)) := by
  ext i
  fin_cases i <;>
    simp [edgePoint, edgeVertices, RitzPk.PlanarGeometry.parent, ofPoint,
      PiLp.add_apply, PiLp.smul_apply] <;> ring

theorem edgePoint_B (p : Parameters) (t : ℝ) :
    edgePoint p 3 t = ofPoint (p.u*t, RitzPk.PlanarGeometry.s p.u) := by
  ext i
  fin_cases i <;>
    simp [edgePoint, edgeVertices, RitzPk.PlanarGeometry.parent, ofPoint,
      PiLp.add_apply, PiLp.smul_apply] <;> ring

/-- The fixed geometric branch choices are independent of the polynomial
data; shared vertices are reconciled by the four compatibility equations. -/
def traceBoundaryValueXY (p : Parameters) (q : PlanarFullTrace k alpha) (x y : ℝ) : ℝ :=
  if x = 0 then lineValue q.F ((RitzPk.PlanarGeometry.s p.u+p.u-y)/p.u)
  else if y = (RitzPk.PlanarGeometry.s p.u+p.u)*(1-x) then lineValue q.U x
  else if y = RitzPk.PlanarGeometry.s p.u then lineValue q.B (x/p.u)
  else lineValue q.V ((x-p.u)/(1-p.u))

def traceBoundaryValue (p : Parameters) (q : PlanarFullTrace k alpha) (x : E 2) : ℝ :=
  traceBoundaryValueXY p q (x 0) (x 1)

theorem traceBoundaryValue_F (q : PlanarFullTrace k alpha) (hu : 0 < p.u) (t : ℝ) :
    traceBoundaryValue p q (edgePoint p 0 t) = lineValue q.F t := by
  rw [edgePoint_F]
  change traceBoundaryValueXY p q 0 (RitzPk.PlanarGeometry.s p.u+p.u-p.u*t) = _
  rw [traceBoundaryValueXY, if_pos rfl]
  congr 1
  field_simp [ne_of_gt hu] <;> ring

theorem traceBoundaryValue_U (q : PlanarFullTrace k alpha) (t : ℝ) :
    traceBoundaryValue p q (edgePoint p 1 t) = lineValue q.U t := by
  rw [edgePoint_U]
  change traceBoundaryValueXY p q t ((RitzPk.PlanarGeometry.s p.u+p.u)*(1-t)) = _
  by_cases h0 : t = 0
  · subst t
    simpa [traceBoundaryValueXY] using q.r_match.symm
  · simp [traceBoundaryValueXY, h0]

theorem traceBoundaryValue_B (q : PlanarFullTrace k alpha)
    (hu : 0 < p.u) (hu1 : p.u < 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    traceBoundaryValue p q (edgePoint p 3 t) = lineValue q.B t := by
  rw [edgePoint_B]
  change traceBoundaryValueXY p q (p.u*t) (RitzPk.PlanarGeometry.s p.u) = _
  have hs : 0 < RitzPk.PlanarGeometry.s p.u := by
    dsimp [RitzPk.PlanarGeometry.s]
    linarith
  have hsum : RitzPk.PlanarGeometry.s p.u+p.u < 1 := by
    dsimp [RitzPk.PlanarGeometry.s]
    linarith
  by_cases h0 : t = 0
  · subst t
    have hp : (RitzPk.PlanarGeometry.s p.u+p.u-RitzPk.PlanarGeometry.s p.u)/p.u = 1 := by
      field_simp [ne_of_gt hu] <;> ring
    simp only [mul_zero]
    rw [traceBoundaryValueXY, if_pos rfl, hp]
    exact q.v_match.symm
  · have hx : p.u*t ≠ 0 := mul_ne_zero (ne_of_gt hu) h0
    have hU : RitzPk.PlanarGeometry.s p.u ≠
        (RitzPk.PlanarGeometry.s p.u+p.u)*(1-p.u*t) := by
      intro he
      have hz : p.u*(1-(RitzPk.PlanarGeometry.s p.u+p.u)*t) = 0 := by
        calc
          _ = (RitzPk.PlanarGeometry.s p.u+p.u)*(1-p.u*t)-RitzPk.PlanarGeometry.s p.u := by ring
          _ = 0 := sub_eq_zero.mpr he.symm
      have hz' := (mul_eq_zero.mp hz).resolve_left (ne_of_gt hu)
      have hm := mul_le_of_le_one_right (le_of_lt (add_pos hs hu)) ht.2
      linarith
    have hp : p.u*t/p.u = t := by field_simp [ne_of_gt hu]
    simp [traceBoundaryValueXY, hx, hU, hp]

theorem traceBoundaryValue_V (q : PlanarFullTrace k alpha)
    (hu : 0 < p.u) (hu1 : p.u < 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    traceBoundaryValue p q (edgePoint p 2 t) = lineValue q.V t := by
  rw [edgePoint_V]
  change traceBoundaryValueXY p q (p.u+(1-p.u)*t)
    (RitzPk.PlanarGeometry.s p.u*(1-t)) = _
  have hs : 0 < RitzPk.PlanarGeometry.s p.u := by
    dsimp [RitzPk.PlanarGeometry.s]
    linarith
  have hsum : RitzPk.PlanarGeometry.s p.u+p.u < 1 := by
    dsimp [RitzPk.PlanarGeometry.s]
    linarith
  by_cases h1 : t = 1
  · subst t
    rw [show p.u+(1-p.u)*(1 : ℝ) = 1 by ring]
    simpa [traceBoundaryValueXY] using q.a_match
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 h1
  have hx : p.u+(1-p.u)*t ≠ 0 := by
    have hn : 0 ≤ (1-p.u)*t := mul_nonneg (by linarith) ht.1
    linarith
  have hU : RitzPk.PlanarGeometry.s p.u*(1-t) ≠
      (RitzPk.PlanarGeometry.s p.u+p.u)*(1-(p.u+(1-p.u)*t)) := by
    intro he
    have hz : (1-t)*p.u*(1-(RitzPk.PlanarGeometry.s p.u+p.u)) = 0 := by
      calc
        _ = (RitzPk.PlanarGeometry.s p.u+p.u)*(1-(p.u+(1-p.u)*t))-
            RitzPk.PlanarGeometry.s p.u*(1-t) := by ring
        _ = 0 := sub_eq_zero.mpr he.symm
    exact (ne_of_gt (mul_pos (mul_pos (by linarith : 0 < 1-t) hu)
      (by linarith : 0 < 1-(RitzPk.PlanarGeometry.s p.u+p.u)))) hz
  by_cases h0 : t = 0
  · subst t
    simp only [mul_zero, add_zero, sub_zero, mul_one] at hx hU ⊢
    rw [traceBoundaryValueXY, if_neg hx, if_neg hU, if_pos rfl, div_self (ne_of_gt hu)]
    exact q.p_match
  · have ht0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0)
    have hB : RitzPk.PlanarGeometry.s p.u*(1-t) ≠ RitzPk.PlanarGeometry.s p.u := by
      have hp := mul_pos hs ht0
      nlinarith
    have hp : (p.u+(1-p.u)*t-p.u)/(1-p.u) = t := by
      field_simp [show 1-p.u ≠ 0 by linarith] <;> ring
    rw [traceBoundaryValueXY, if_neg hx, if_neg hU, if_neg hB, hp]

theorem traceBoundaryValue_wholeEdge (q : PlanarFullTrace k alpha)
    (hu : 0 < p.u) (hu1 : p.u < 1)
    (e : Fin 4) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    traceBoundaryValue p q (edgePoint p e t) = lineValue (edgePolynomial q e) t := by
  fin_cases e
  · exact traceBoundaryValue_F q hu t
  · exact traceBoundaryValue_U q t
  · exact traceBoundaryValue_V q hu hu1 t ht
  · exact traceBoundaryValue_B q hu hu1 t ht

def traceLineRealize : ℝ →ₗ[ℝ] E 1 where
  toFun := linePoint
  map_add' a b := by ext i; fin_cases i; rfl
  map_smul' a b := by ext i; fin_cases i; rfl

/-- An affine ambient coordinate recovers the actual edge parameter;
no inverse is claimed away from its own edge. -/
def edgeParameterScalar (p : Parameters) (e : Fin 4) : E 2 →ᵃ[ℝ] ℝ :=
  ![p.u⁻¹ • (AffineMap.const ℝ (E 2) (RitzPk.PlanarGeometry.s p.u+p.u) -
      (traceCoordinate (1 : Fin 2)).toAffineMap),
    (traceCoordinate (0 : Fin 2)).toAffineMap,
    (1-p.u)⁻¹ • ((traceCoordinate (0 : Fin 2)).toAffineMap -
      AffineMap.const ℝ (E 2) p.u),
    p.u⁻¹ • (traceCoordinate (0 : Fin 2)).toAffineMap] e

def edgeParameterAffine (p : Parameters) (e : Fin 4) : E 2 →ᵃ[ℝ] E 1 :=
  traceLineRealize.toAffineMap.comp (edgeParameterScalar p e)

theorem edgeParameterScalar_edge (hu : 0 < p.u) (hu1 : p.u < 1)
    (e : Fin 4) (t : ℝ) : edgeParameterScalar p e (edgePoint p e t) = t := by
  have h0 := ne_of_gt hu
  have h1 : 1-p.u ≠ 0 := by linarith
  fin_cases e
  · change edgeParameterScalar p 0 (edgePoint p 0 t) = t
    rw [edgePoint_F]
    change p.u⁻¹*(RitzPk.PlanarGeometry.s p.u+p.u-
      (RitzPk.PlanarGeometry.s p.u+p.u-p.u*t)) = t
    field_simp [h0] <;> ring
  · change edgeParameterScalar p 1 (edgePoint p 1 t) = t
    rw [edgePoint_U] <;> rfl
  · change edgeParameterScalar p 2 (edgePoint p 2 t) = t
    rw [edgePoint_V]
    change (1-p.u)⁻¹*(p.u+(1-p.u)*t-p.u) = t
    field_simp [h1] <;> ring
  · change edgeParameterScalar p 3 (edgePoint p 3 t) = t
    rw [edgePoint_B]
    change p.u⁻¹*(p.u*t) = t
    field_simp [h0]

theorem edgeParameterAffine_edge (hu : 0 < p.u) (hu1 : p.u < 1)
    (e : Fin 4) (t : ℝ) : edgeParameterAffine p e (edgePoint p e t) = linePoint t := by
  change linePoint (edgeParameterScalar p e (edgePoint p e t)) = linePoint t
  rw [edgeParameterScalar_edge hu hu1]

def edgePolynomialExtension (q : totalDegreeSpace 1 k) (p : Parameters) (e : Fin 4) :
    totalDegreeSpace 2 k :=
  ⟨fun x => q.val (edgeParameterAffine p e x),
    totalDegree_comp_affine q.property (edgeParameterAffine p e)⟩

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

theorem traceBoundaryValue_facePolynomial (q : PlanarFullTrace k alpha) :
    R.geometry.RootFacePolynomial k (fun x => traceBoundaryValue p q x.val) := by
  intro s hs hB
  obtain ⟨e, he⟩ := R.rootFace_subset_original_edge s hs hB
  refine ⟨edgePolynomialExtension (edgePolynomial q e) p e, ?_⟩
  intro x hx
  rw [PhysicalFrameGeometry.rootData, dif_pos (hB hx)]
  obtain ⟨t, ht, rfl⟩ := (traceEdgeHull_parameter p e x).mp (he hx)
  rw [traceBoundaryValue_wholeEdge q R.positive.u_pos
    (by linarith [R.positive.u_lt]) e t ht]
  change lineValue (edgePolynomial q e) t =
    (edgePolynomial q e).val (edgeParameterAffine p e (edgePoint p e t))
  rw [edgeParameterAffine_edge R.positive.u_pos (by linarith [R.positive.u_lt])] <;> rfl

include hk in
/-- The actual complete nodal interpolant gives a gauge field with the
prescribed four closed-edge polynomials. Its other degrees of freedom
are unrestricted; no dimension-count surjectivity is used. -/
theorem physicalTrace_reconstruction (q : PlanarFullTrace k alpha) :
    ∃ x : R.geometry.Trace R.traceGeometry k,
      ∀ e t (ht : t ∈ Icc (0 : ℝ) 1),
        x.val ⟨edgePoint p e t, R.edge_mem e t ht⟩ = lineValue (edgePolynomial q e) t := by
  let f : R.geometry.Boundary → ℝ := fun x => traceBoundaryValue p q x.val
  have hf : R.geometry.RootFacePolynomial k f := R.traceBoundaryValue_facePolynomial q
  have ha : f R.traceGeometry.anchor = 0 := by
    dsimp [f]
    rw [R.anchor_eq, traceBoundaryValue_wholeEdge q R.positive.u_pos
      (by linarith [R.positive.u_lt]) 0 alpha R.alpha_mem_unit]
    exact q.anchor
  have hi := R.geometry.rootInterpolant_at_root R.traceGeometry k hk f hf
  have hzero := (hi R.traceGeometry.anchor).trans ha
  let u := R.geometry.anchoredInterpolant R.traceGeometry k f
  have hu : R.geometry.rawRoot R.traceGeometry k u = f := by
    funext x
    change ((R.geometry.anchoredInterpolant R.traceGeometry k f).val.val
      (R.traceGeometry.rootCell x)).val x.val = f x
    rw [R.geometry.anchoredInterpolant_eq R.traceGeometry k f hzero]
    exact hi x
  refine ⟨⟨f, ⟨u, hu⟩⟩, ?_⟩
  intro e t ht
  exact traceBoundaryValue_wholeEdge q R.positive.u_pos
    (by linarith [R.positive.u_lt]) e t ht

theorem physicalTraceToFull_surjective : Function.Surjective (R.physicalTraceToFull hk) := by
  intro q
  obtain ⟨x, hx⟩ := R.physicalTrace_reconstruction hk q
  refine ⟨x, edgePolynomial_ext ?_⟩
  intro e
  apply linePolynomial_eq_of_Icc
  intro t ht
  rw [R.physicalTraceToFull_wholeEdge hk x e t ht]
  exact hx e t ht

def physicalFullTraceEquiv :
    R.geometry.Trace R.traceGeometry k ≃ₗ[ℝ] PlanarFullTrace k alpha :=
  LinearEquiv.ofBijective (R.physicalTraceToFull hk)
    ⟨R.physicalTraceToFull_injective hk, R.physicalTraceToFull_surjective hk⟩

def physicalStateEquiv :
    R.geometry.Trace R.traceGeometry k ≃ₗ[ℝ] PlanarState k alpha :=
  (R.physicalFullTraceEquiv hk).trans (planarTraceLinearEquiv hk)

theorem physicalStateEquiv_wholeEdge (z : PlanarState k alpha)
    (e : Fin 4) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ((R.physicalStateEquiv hk).symm z).val ⟨edgePoint p e t, R.edge_mem e t ht⟩ =
      lineValue (edgePolynomial (planarTraceOfState hk z) e) t := by
  rw [← R.physicalTraceToFull_wholeEdge hk ((R.physicalStateEquiv hk).symm z) e t ht]
  have hq : R.physicalTraceToFull hk ((R.physicalStateEquiv hk).symm z) =
      planarTraceOfState hk z :=
    (R.physicalFullTraceEquiv hk).apply_symm_apply ((planarTraceLinearEquiv hk).symm z)
  rw [hq]

end PhysicalModel
end RitzPk.Completion.Planar
