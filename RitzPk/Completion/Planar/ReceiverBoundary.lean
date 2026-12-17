import RitzPk.Completion.Planar.CollarSourceCut

/-!
# The four complete receiver boundary polynomials

The outer receiver vertices are A,N,C,B in the source's order.  Each
whole boundary edge inherits the entire physical polynomial of its
actual retained collar owner.  The two F edges share the same polynomial,
as do the two B edges.  At A and C the two owners agree by the proved
complete radial trace identity.  Thus the exact endpoint compatibility
needed by a full-degree triangle extension is proved, rather than assumed.

The degree-k edge polynomials are not replaced by affine interpolation
of these endpoint values.  This file does not assert a matched receiver
interior, an energy bound, or an eighteen-cell physical competitor.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

/-- A=central v, N=F cut, C=root v, B=B cut. -/
def receiverSourceVertex (alpha : ℝ) (p : Parameters) : Fin 4 → E 2 :=
  ![ofPoint (RitzPk.PlanarGeometry.centralChild alpha p.u p.eta p.epsilon 2),
    ofPoint (RitzPk.PlanarGeometry.cutMinus alpha p.u p.eta p.epsilon),
    ofPoint (RitzPk.PlanarGeometry.parent p.u 2),
    ofPoint (RitzPk.PlanarGeometry.cutPlus alpha p.u p.eta p.epsilon)]

theorem receiverSourceVertex_eq_placement (alpha : ℝ) (p : Parameters) (i : Fin 4) :
    receiverSourceVertex alpha p i=
      ofPoint (RitzPk.PlanarGeometry.placement alpha p.u p.eta p.epsilon
        (RitzPk.PlanarGeometry.receiverOuter p.eta i)) := by
  obtain ⟨hA,hN,hC,hB⟩ :=
    RitzPk.PlanarGeometry.receiver_placement_vertices alpha p.u p.eta p.epsilon
  fin_cases i
  · exact congrArg ofPoint hA.symm
  · exact congrArg ofPoint hN.symm
  · exact congrArg ofPoint hC.symm
  · exact congrArg ofPoint hB.symm

@[simp] theorem receiverSourceVertex_A (alpha : ℝ) (p : Parameters) :
    receiverSourceVertex alpha p 0=literalRadialPoint alpha p 2 1 := by
  ext i
  fin_cases i <;>
    simp [receiverSourceVertex,literalRadialPoint,ofPoint,RitzPk.PlanarGeometry.centralChild,
      PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply] <;> ring

@[simp] theorem receiverSourceVertex_C (alpha : ℝ) (p : Parameters) :
    receiverSourceVertex alpha p 2=literalRadialPoint alpha p 2 0 := by
  simp [receiverSourceVertex,literalRadialPoint]

def receiverSourceEdgePoint (alpha : ℝ) (p : Parameters) (e : Fin 4) (t : ℝ) : E 2 :=
  (1-t) • receiverSourceVertex alpha p e+t • receiverSourceVertex alpha p (e+1)

def receiverSourceEdgeAffine (alpha : ℝ) (p : Parameters) (e : Fin 4) :
    E 1 →ᵃ[ℝ] E 2 :=
  (AffineMap.lineMap (receiverSourceVertex alpha p e)
    (receiverSourceVertex alpha p (e+1))).comp (traceCoordinate (0 : Fin 1)).toAffineMap

@[simp] theorem receiverSourceEdgeAffine_linePoint
    (alpha : ℝ) (p : Parameters) (e : Fin 4) (t : ℝ) :
    receiverSourceEdgeAffine alpha p e (linePoint t)=receiverSourceEdgePoint alpha p e t := by
  simp [receiverSourceEdgeAffine,receiverSourceEdgePoint,traceCoordinate,linePoint,
    AffineMap.lineMap_apply_module]

@[simp] theorem receiverSourceEdgePoint_zero (alpha : ℝ) (p : Parameters) (e : Fin 4) :
    receiverSourceEdgePoint alpha p e 0=receiverSourceVertex alpha p e := by
  simp [receiverSourceEdgePoint]

@[simp] theorem receiverSourceEdgePoint_one (alpha : ℝ) (p : Parameters) (e : Fin 4) :
    receiverSourceEdgePoint alpha p e 1=receiverSourceVertex alpha p (e+1) := by
  simp [receiverSourceEdgePoint]

/-- Exact retained owner indices for A-N, N-C, C-B, B-A. -/
def receiverBoundaryOwner : Fin 4 → Fin 10 := ![3,4,5,6]

def receiverBoundaryOwnerCorner : Fin 4 → Fin 2 → Fin 3 :=
  ![![0,2],![2,1],![0,2],![2,1]]

theorem receiverBoundaryOwner_vertex (alpha : ℝ) (p : Parameters)
    (e : Fin 4) (a : Fin 2) :
    ofPoint (RitzPk.PlanarGeometry.frameVertices alpha p.u p.eta p.zeta p.epsilon
      (RitzPk.PlanarGeometry.frameFaces (retainedFrameIndex (receiverBoundaryOwner e))
        (receiverBoundaryOwnerCorner e a)))=
      receiverSourceVertex alpha p (if a=0 then e else e+1) := by
  fin_cases e <;> fin_cases a <;> rfl

/-- Every point of each complete receiver source edge lies in its
literal retained frame cell.  The subsequent trace equality therefore
concerns a physical interface, not only an ambient polynomial formula. -/
theorem receiverSourceEdgePoint_mem_owner (alpha : ℝ) (p : Parameters)
    (e : Fin 4) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    receiverSourceEdgePoint alpha p e t ∈
      frameTriangle alpha p (retainedFrameIndex (receiverBoundaryOwner e)) := by
  have hvertex (a : Fin 2) :
      receiverSourceVertex alpha p (if a=0 then e else e+1) ∈
        frameTriangle alpha p (retainedFrameIndex (receiverBoundaryOwner e)) := by
    unfold frameTriangle
    apply subset_convexHull ℝ _
    exact ⟨receiverBoundaryOwnerCorner e a,receiverBoundaryOwner_vertex alpha p e a⟩
  have h0 := hvertex 0
  have h1 := hvertex 1
  simp only [ite_true,show (1:Fin 2) ≠ 0 by decide,ite_false] at h0 h1
  exact (convex_convexHull ℝ _) h0 h1 (by linarith [ht.2]) ht.1 (by ring)

def receiverBoundaryAmbient (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x : PlanarState k alpha) (e : Fin 4) :
    totalDegreeSpace 2 k :=
  retainedCollarPolynomial hk strip hp x (receiverBoundaryOwner e)

theorem receiverBoundaryAmbient_pairs (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x : PlanarState k alpha) :
    receiverBoundaryAmbient hk strip hp x 0=receiverBoundaryAmbient hk strip hp x 1 ∧
    receiverBoundaryAmbient hk strip hp x 2=receiverBoundaryAmbient hk strip hp x 3 :=
  retainedCollarPolynomial_cut_pairs hk strip hp x

def receiverBoundaryPolynomial (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x : PlanarState k alpha) (e : Fin 4) :
    totalDegreeSpace 1 k :=
  ⟨fun z => (receiverBoundaryAmbient hk strip hp x e).val
      (receiverSourceEdgeAffine alpha p e z),
    totalDegree_comp_affine (receiverBoundaryAmbient hk strip hp x e).property
      (receiverSourceEdgeAffine alpha p e)⟩

/-- This identity holds at every point of the complete edge, not merely
at its corner values or its interpolation nodes. -/
@[simp] theorem receiverBoundaryPolynomial_value (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x : PlanarState k alpha) (e : Fin 4) (t : ℝ) :
    lineValue (receiverBoundaryPolynomial hk strip hp x e) t=
      (receiverBoundaryAmbient hk strip hp x e).val
        (receiverSourceEdgePoint alpha p e t) := by
  change (receiverBoundaryAmbient hk strip hp x e).val
    (receiverSourceEdgeAffine alpha p e (linePoint t))=_
  rw [receiverSourceEdgeAffine_linePoint]

/-- Compatibility at the only two corners where the physical owner
changes. It uses the entire already constructed collar trial. -/
theorem receiverBoundaryAmbient_junctions (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x : PlanarState k alpha) :
    (receiverBoundaryAmbient hk strip hp x 1).val (receiverSourceVertex alpha p 2)=
      (receiverBoundaryAmbient hk strip hp x 2).val (receiverSourceVertex alpha p 2) ∧
    (receiverBoundaryAmbient hk strip hp x 3).val (receiverSourceVertex alpha p 0)=
      (receiverBoundaryAmbient hk strip hp x 0).val (receiverSourceVertex alpha p 0) := by
  have hC := (literalPhysicalCollarTrial_radial_matches hk strip hp x 0
    (by constructor <;> norm_num)).1
  have hA := (literalPhysicalCollarTrial_radial_matches hk strip hp x 1
    (by constructor <;> norm_num)).1
  rw [receiverSourceVertex_C,receiverSourceVertex_A]
  exact ⟨hC,hA.symm⟩

/-- Consecutive whole polynomial traces have exactly matching shared
endpoint restrictions. No condition on their higher coefficients is lost. -/
theorem receiverBoundaryPolynomial_compatible (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x : PlanarState k alpha) (e : Fin 4) :
    lineValue (receiverBoundaryPolynomial hk strip hp x e) 1=
      lineValue (receiverBoundaryPolynomial hk strip hp x (e+1)) 0 := by
  rw [receiverBoundaryPolynomial_value,receiverBoundaryPolynomial_value,
    receiverSourceEdgePoint_one,receiverSourceEdgePoint_zero]
  obtain ⟨hF,hB⟩ := receiverBoundaryAmbient_pairs hk strip hp x
  obtain ⟨hC,hA⟩ := receiverBoundaryAmbient_junctions hk strip hp x
  fin_cases e
  · exact congrArg (fun q : totalDegreeSpace 2 k => q.val (receiverSourceVertex alpha p 1)) hF
  · exact hC
  · exact congrArg (fun q : totalDegreeSpace 2 k => q.val (receiverSourceVertex alpha p 3)) hB
  · exact hA

/-- The constant planned on the receiver child is the actual parent
value at v. Subtracting it preserves degree and all compatibility data. -/
def receiverTrialCommonValue (x : PlanarState k alpha) : ℝ := lineValue x.1.val 1

def receiverBoundaryDeviation (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x : PlanarState k alpha) (e : Fin 4) :
    totalDegreeSpace 1 k :=
  receiverBoundaryPolynomial hk strip hp x e-lineConstant k (receiverTrialCommonValue x)

theorem receiverBoundaryDeviation_compatible (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x : PlanarState k alpha) (e : Fin 4) :
    lineValue (receiverBoundaryDeviation hk strip hp x e) 1=
      lineValue (receiverBoundaryDeviation hk strip hp x (e+1)) 0 := by
  change lineValue (receiverBoundaryPolynomial hk strip hp x e) 1-receiverTrialCommonValue x=
    lineValue (receiverBoundaryPolynomial hk strip hp x (e+1)) 0-receiverTrialCommonValue x
  rw [receiverBoundaryPolynomial_compatible]

theorem receiverBoundaryPolynomial_at_C (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x : PlanarState k alpha) :
    lineValue (receiverBoundaryPolynomial hk strip hp x 1) 1=receiverTrialCommonValue x := by
  rw [receiverBoundaryPolynomial_value,receiverSourceEdgePoint_one]
  change ((literalPhysicalCollarTrial hk strip hp x 0).val 1).val
    (receiverSourceVertex alpha p 2)=receiverTrialCommonValue x
  rw [receiverSourceVertex_C]
  have h := literalPhysicalCollarTrial_right hk strip hp x 0 0
    (by constructor <;> norm_num)
  simpa [literalCollarVertices,literalCollarTrace,literalCollarPolynomial,
    physicalTrialEdgeTrace,edgePolynomial,receiverTrialCommonValue] using! h

theorem receiverBoundaryDeviation_at_C (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x : PlanarState k alpha) :
    lineValue (receiverBoundaryDeviation hk strip hp x 1) 1=0 ∧
    lineValue (receiverBoundaryDeviation hk strip hp x 2) 0=0 := by
  have hC : lineValue (receiverBoundaryDeviation hk strip hp x 1) 1=0 := by
    change lineValue (receiverBoundaryPolynomial hk strip hp x 1) 1-receiverTrialCommonValue x=0
    rw [receiverBoundaryPolynomial_at_C,sub_self]
  refine ⟨hC,?_⟩
  exact (receiverBoundaryDeviation_compatible hk strip hp x 1).symm.trans hC

end RitzPk.Completion.Planar
