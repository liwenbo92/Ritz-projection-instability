import RitzPk.Completion.Planar.PhysicalCapTrial

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def physicalEdgeVector (u : ℝ) (e : Fin 4) : RitzPk.PlanarGeometry.Point :=
  RitzPk.PlanarGeometry.parent u (edgeVertices e 1)-
    RitzPk.PlanarGeometry.parent u (edgeVertices e 0)

def physicalEdgeLengthSq (u : ℝ) (e : Fin 4) : ℝ :=
  (physicalEdgeVector u e).1^2+(physicalEdgeVector u e).2^2

def physicalEdgeSignedDet (alpha u eta : ℝ) (e : Fin 4) : ℝ :=
  RitzPk.PlanarGeometry.det
    (RitzPk.PlanarGeometry.parent u (edgeVertices e 0)-RitzPk.PlanarGeometry.center alpha u eta)
    (physicalEdgeVector u e)

def physicalEdgeTangentialNumerator (alpha u eta : ℝ) (e : Fin 4) : ℝ :=
  (RitzPk.PlanarGeometry.center alpha u eta-
      RitzPk.PlanarGeometry.parent u (edgeVertices e 0)).1*(physicalEdgeVector u e).1+
    (RitzPk.PlanarGeometry.center alpha u eta-
      RitzPk.PlanarGeometry.parent u (edgeVertices e 0)).2*(physicalEdgeVector u e).2

def physicalEdgeHeight (alpha u eta : ℝ) (e : Fin 4) : ℝ :=
  |physicalEdgeSignedDet alpha u eta e|/physicalEdgeLengthSq u e

def physicalEdgeCenter (alpha u eta : ℝ) (e : Fin 4) : ℝ :=
  physicalEdgeTangentialNumerator alpha u eta e/physicalEdgeLengthSq u e

def physicalLongHeightFactor (alpha eta : ℝ) : ℝ :=
  2/3-alpha-(2/3)*(1-alpha)*eta

section
open RitzPk.PlanarGeometry

theorem physicalEdgeLengthSq_formula (u : ℝ) (e : Fin 4) :
    physicalEdgeLengthSq u e =
      ![u^2,1+(RitzPk.PlanarGeometry.s u+u)^2,(10/9:ℝ)*(1-u)^2,u^2] e := by
  fin_cases e <;>
    norm_num [physicalEdgeLengthSq,physicalEdgeVector,edgeVertices,
      parent_coord0,parent_coord1,parent_coord2,parent_coord3,RitzPk.PlanarGeometry.s] <;> ring

theorem physicalEdgeSignedDet_formula (alpha u eta : ℝ) (e : Fin 4) :
    physicalEdgeSignedDet alpha u eta e =
      ![u^2*(1-alpha)*eta,
        -u*(alpha+(1-alpha)*eta*(1-(RitzPk.PlanarGeometry.s u+u))),
        u*(1-u)*physicalLongHeightFactor alpha eta,
        u^2*(1-alpha)*(1-eta)] e := by
  fin_cases e <;>
    norm_num [physicalEdgeSignedDet,physicalEdgeVector,edgeVertices,
      parent_coord0,parent_coord1,parent_coord2,parent_coord3,RitzPk.PlanarGeometry.center,RitzPk.PlanarGeometry.det,
      RitzPk.PlanarGeometry.s,physicalLongHeightFactor] <;> ring

theorem physicalEdgeTangentialNumerator_formula (alpha u eta : ℝ) (e : Fin 4) :
    physicalEdgeTangentialNumerator alpha u eta e =
      ![u^2*physicalTrialCenter alpha eta,
        u*((1-alpha)*eta+(RitzPk.PlanarGeometry.s u+u)*physicalTrialCenter alpha eta),
        -(u*(1-u)/3)*(4-alpha-4*(1-alpha)*eta),
        u^2*(1-alpha)*eta] e := by
  fin_cases e <;>
    norm_num [physicalEdgeTangentialNumerator,physicalEdgeVector,edgeVertices,
      parent_coord0,parent_coord1,parent_coord2,parent_coord3,RitzPk.PlanarGeometry.center,RitzPk.PlanarGeometry.s,
      physicalTrialCenter] <;> ring

end

theorem physicalEdgeLengthSq_positive (hp : Positive alpha p) (e : Fin 4) :
    0 < physicalEdgeLengthSq p.u e := by
  have hu := hp.u_pos
  have hu1 : 0 < 1-p.u := by linarith [hp.u_lt]
  rw [physicalEdgeLengthSq_formula]
  fin_cases e <;> dsimp <;> positivity

theorem physicalEdgeSignedDet_nonzero (hp : Positive alpha p) (e : Fin 4) :
    physicalEdgeSignedDet alpha p.u p.eta e ≠ 0 := by
  have hu := hp.u_pos
  have he := hp.eta_pos
  have ha := hp.alpha_pos
  have hd : 0 < 1-alpha := by linarith [hp.alpha_lt]
  have hu1 : 0 < 1-p.u := by linarith [hp.u_lt]
  have he1 : 0 < 1-p.eta := by linarith [hp.eta_lt]
  have hR : 0 < 1-(RitzPk.PlanarGeometry.s p.u+p.u) := by
    unfold RitzPk.PlanarGeometry.s
    linarith [hp.u_lt]
  have hm : 0 < physicalLongHeightFactor alpha p.eta := hp.star_margin
  rw [physicalEdgeSignedDet_formula]
  fin_cases e <;> dsimp
  · positivity
  · have h : 0 < p.u*(alpha+(1-alpha)*p.eta*(1-(RitzPk.PlanarGeometry.s p.u+p.u))) :=
      mul_pos hu (add_pos ha (mul_pos (mul_pos hd he) hR))
    simpa only [neg_mul] using (neg_ne_zero.mpr h.ne')
  · positivity
  · positivity

theorem physicalEdgeHeight_positive (hp : Positive alpha p) (e : Fin 4) :
    0 < physicalEdgeHeight alpha p.u p.eta e :=
  div_pos (abs_pos.mpr (physicalEdgeSignedDet_nonzero hp e)) (physicalEdgeLengthSq_positive hp e)

/-- In particular the characteristic and short heights have different
small-width behavior, and the reversed U orientation has a positive height. -/
theorem physicalEdgeHeight_formula (hp : Positive alpha p) (e : Fin 4) :
    physicalEdgeHeight alpha p.u p.eta e =
      ![(1-alpha)*p.eta,
        p.u*(alpha+(1-alpha)*p.eta*(1-(RitzPk.PlanarGeometry.s p.u+p.u)))/
          (1+(RitzPk.PlanarGeometry.s p.u+p.u)^2),
        9*p.u*physicalLongHeightFactor alpha p.eta/(10*(1-p.u)),
        (1-alpha)*(1-p.eta)] e := by
  have hu := hp.u_pos
  have he := hp.eta_pos
  have ha := hp.alpha_pos
  have hd : 0 < 1-alpha := by linarith [hp.alpha_lt]
  have hu1 : 0 < 1-p.u := by linarith [hp.u_lt]
  have he1 : 0 < 1-p.eta := by linarith [hp.eta_lt]
  have hR : 0 < 1-(RitzPk.PlanarGeometry.s p.u+p.u) := by
    unfold RitzPk.PlanarGeometry.s
    linarith [hp.u_lt]
  have hn : 0 < alpha+(1-alpha)*p.eta*(1-(RitzPk.PlanarGeometry.s p.u+p.u)) :=
    add_pos ha (mul_pos (mul_pos hd he) hR)
  have hm : 0 < physicalLongHeightFactor alpha p.eta := hp.star_margin
  unfold physicalEdgeHeight
  rw [physicalEdgeSignedDet_formula,physicalEdgeLengthSq_formula]
  fin_cases e <;> dsimp
  · rw [abs_of_pos (by positivity)]
    field_simp [hu.ne'] <;> ring
  · rw [show -p.u*(alpha+(1-alpha)*p.eta*(1-(RitzPk.PlanarGeometry.s p.u+p.u))) =
      -(p.u*(alpha+(1-alpha)*p.eta*(1-(RitzPk.PlanarGeometry.s p.u+p.u)))) by ring,
      abs_neg,abs_of_pos (mul_pos hu hn)]
  · rw [abs_of_pos (by positivity)]
    field_simp [hu1.ne'] <;> ring
  · rw [abs_of_pos (by positivity)]
    field_simp [hu.ne'] <;> ring

theorem physicalEdgeCenter_formula (hp : Positive alpha p) (e : Fin 4) :
    physicalEdgeCenter alpha p.u p.eta e =
      ![physicalTrialCenter alpha p.eta,
        p.u*((1-alpha)*p.eta+(RitzPk.PlanarGeometry.s p.u+p.u)*physicalTrialCenter alpha p.eta)/
          (1+(RitzPk.PlanarGeometry.s p.u+p.u)^2),
        -3*p.u*(4-alpha-4*(1-alpha)*p.eta)/(10*(1-p.u)),
        (1-alpha)*p.eta] e := by
  have hu := hp.u_pos
  have hu1 : 0 < 1-p.u := by linarith [hp.u_lt]
  unfold physicalEdgeCenter
  rw [physicalEdgeTangentialNumerator_formula,physicalEdgeLengthSq_formula]
  fin_cases e <;> dsimp
  · field_simp [hu.ne']
  · field_simp [hu1.ne'] <;> ring
  · field_simp [hu.ne']

def physicalTrialEdgeTrace (hk : 0 < k) (x : PlanarState k alpha) (e : Fin 4) :
    totalDegreeSpace 1 k := edgePolynomial (planarTraceOfState hk x) e

def physicalTrialRawEdgeVelocity (hk : 0 < k) (eta : ℝ)
    (x : PlanarState k alpha) (e : Fin 4) : totalDegreeSpace 1 k :=
  physicalTrialEdgeTrace hk (physicalTrialGenerator hk alpha eta x) e+
    lineConstant k (physicalTrialCommonVelocity alpha eta x.1.val)

def physicalTrialEdgeMismatch (hk : 0 < k) (p : Parameters)
    (x : PlanarState k alpha) (e : Fin 4) : totalDegreeSpace 1 k :=
  physicalTrialRawEdgeVelocity hk p.eta x e+lineEuler hk (physicalTrialEdgeTrace hk x e)-
    physicalEdgeCenter alpha p.u p.eta e • lineDerivative (physicalTrialEdgeTrace hk x e)

/-- The complete characteristic mismatch vanishes, including its
constant coefficient. The gauged velocity alone would not give this. -/
theorem physicalTrial_characteristic_mismatch_zero (hk : 0 < k) (hp : Positive alpha p)
    (x : PlanarState k alpha) : physicalTrialEdgeMismatch hk p x 0 = 0 := by
  change (physicalTrialGenerator hk alpha p.eta x).1.val+
    lineConstant k (physicalTrialCommonVelocity alpha p.eta x.1.val)+
    lineEuler hk x.1.val-physicalEdgeCenter alpha p.u p.eta 0 • lineDerivative x.1.val = 0
  rw [physicalTrial_raw_characteristic,physicalEdgeCenter_formula hp]
  change -(lineEuler hk x.1.val-physicalTrialCenter alpha p.eta • lineDerivative x.1.val)+
    lineEuler hk x.1.val-physicalTrialCenter alpha p.eta • lineDerivative x.1.val = 0
  abel

def physicalTrialLeadingCollarCost (hk : 0 < k) (p : Parameters)
    (x : PlanarState k alpha) : ℝ :=
  ∑ e : Fin 4,
    (physicalEdgeHeight alpha p.u p.eta e*
      lineL2Pair (lineDerivative (physicalTrialEdgeTrace hk x e))
        (lineDerivative (physicalTrialEdgeTrace hk x e))+
    (physicalEdgeHeight alpha p.u p.eta e)⁻¹*
      stripPair k (physicalTrialEdgeMismatch hk p x e) (physicalTrialEdgeMismatch hk p x e))

theorem physicalTrialLeadingCollarCost_nonnegative (hk : 0 < k) (hp : Positive alpha p)
    (x : PlanarState k alpha) : 0 ≤ physicalTrialLeadingCollarCost hk p x := by
  apply Finset.sum_nonneg
  intro e he
  exact add_nonneg
    (mul_nonneg (physicalEdgeHeight_positive hp e).le (lineL2_nonneg _))
    (mul_nonneg (inv_nonneg.mpr (physicalEdgeHeight_positive hp e).le) (stripPair_nonneg hk _))

end RitzPk.Completion.Planar
