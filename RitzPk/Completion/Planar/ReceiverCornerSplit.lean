import RitzPk.Completion.Planar.ReceiverAffineTrials

/-!
# Exact complete exterior corner decomposition

Every matched receiver field has four compatible exterior corner values
in the original A,N,C,B order. Their piecewise affine exterior interpolant
is produced by actual nodal interpolation; subtracting it leaves four
whole degree-k polynomials with both endpoints zero. The remaining modes
are retained, not discarded.

The four corner values split exactly into a common constant, the two
material affine-coordinate data X,Y, and the original source datum g.
This algebra is finite and uses the actual positive eta. It does not
identify the interpolated trace with a full high-degree exterior trace,
or claim that a divided endpoint-zero remainder is small.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzMain.Geometry.AffineInterpolation
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

/-- Actual nodal interpolation is linear in all fourteen physical
vertex values. This is used only to construct boundary representatives. -/
def receiverAffineFieldLinear (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    (Fin 14 → ℝ) →ₗ[ℝ] ReceiverFields k alpha p where
  toFun := receiverAffineField hk hsg
  map_add' v w := by
    have ha (z : E 2) : receiverVertexAssignment alpha p (v+w) z=
        receiverVertexAssignment alpha p v z+receiverVertexAssignment alpha p w z := by
      unfold receiverVertexAssignment
      simp only [Pi.add_apply]
      split_ifs <;> simp
    ext i z
    change receiverAffineCell hsg (v+w) i z=
      receiverAffineCell hsg v i z+receiverAffineCell hsg w i z
    simp only [receiverAffineCell,nodal_apply,Function.comp_apply,smul_eq_mul,ha,
      mul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    have ha (z : E 2) : receiverVertexAssignment alpha p (c • v) z=
        c*receiverVertexAssignment alpha p v z := by
      unfold receiverVertexAssignment
      simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
      split_ifs <;> simp
    ext i z
    change receiverAffineCell hsg (c • v) i z=c*receiverAffineCell hsg v i z
    simp only [receiverAffineCell,nodal_apply,Function.comp_apply,smul_eq_mul,ha,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    ring

/-- Four physical source-corner values; every inner nodal value is zero.
The later minimizer still ranges over all complete receiver variables. -/
def receiverCornerNodeData : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 14 → ℝ) where
  toFun w v := if v=6 then w 0 else if v=9 then w 1
    else if v=2 then w 2 else if v=8 then w 3 else 0
  map_add' v w := by
    funext i
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split_ifs <;> simp

@[simp] theorem receiverCornerNodeData_source (w : Fin 4 → ℝ) (e : Fin 4) :
    receiverCornerNodeData w (receiverSourceLabel e)=w e := by
  fin_cases e <;> rfl

def receiverCornerRepresentative (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    (Fin 4 → ℝ) →ₗ[ℝ] ReceiverFields k alpha p :=
  (receiverAffineFieldLinear hk hsg).comp receiverCornerNodeData

theorem receiverCornerRepresentative_exterior (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (w : Fin 4 → ℝ) (e : Fin 4) :
    receiverExteriorTrace k alpha p (receiverCornerRepresentative hk hsg w) e=
      lineEndpointAffine hk (w e) (w (e+1)) := by
  change receiverExteriorTrace k alpha p (receiverAffineField hk hsg
    (receiverCornerNodeData w)) e=_
  rw [receiverAffineField_exterior,receiverCornerNodeData_source,
    receiverCornerNodeData_source]

def receiverCornerData : ReceiverFields k alpha p →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun U e := lineValue (receiverExteriorTrace k alpha p U e) 0
  map_add' U V := by
    funext e
    simp only [map_add,Pi.add_apply,lineValue_add]
  map_smul' c U := by
    funext e
    simp only [map_smul,Pi.smul_apply,lineValue_smul,smul_eq_mul,RingHom.id_apply]

theorem receiverExteriorTrace_corner
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : ReceiverFields k alpha p) (e : Fin 4) :
    lineValue (receiverExteriorTrace k alpha p U e) 1=receiverCornerData U (e+1) := by
  change lineValue (receiverExteriorTrace k alpha p U e) 1=
    lineValue (receiverExteriorTrace k alpha p U (e+1)) 0
  rw [receiverExteriorTrace_value,receiverExteriorTrace_value,
    receiverSourceEdgePoint_one,receiverSourceEdgePoint_zero]
  apply U.property
  · apply receiverExterior_owner_contains hsg e
    apply subset_convexHull
    rw [receiverBoundaryFace_endpoints]
    simp
  · apply receiverExterior_owner_contains hsg (e+1)
    apply subset_convexHull
    rw [receiverBoundaryFace_endpoints]
    simp

private def cornerComplement {H : Type*} [AddCommGroup H] [Module ℝ H]
    (T : H →ₗ[ℝ] H) : H →ₗ[ℝ] H := LinearMap.id - T

/-- The complete field remainder, with no polynomial coefficient removed. -/
def receiverCornerRemainder (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    Module.End ℝ (ReceiverFields k alpha p) :=
  cornerComplement (H := ↥(ReceiverFields k alpha p))
    ((receiverCornerRepresentative hk hsg).comp receiverCornerData)

theorem receiverCornerRemainder_exterior_zero_endpoints (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : ReceiverFields k alpha p) (e : Fin 4) :
    lineValue (receiverExteriorTrace k alpha p (receiverCornerRemainder hk hsg U) e) 0=0 ∧
    lineValue (receiverExteriorTrace k alpha p (receiverCornerRemainder hk hsg U) e) 1=0 := by
  change lineValue (receiverExteriorTrace k alpha p
      (U-receiverCornerRepresentative hk hsg (receiverCornerData U)) e) 0=0 ∧
    lineValue (receiverExteriorTrace k alpha p
      (U-receiverCornerRepresentative hk hsg (receiverCornerData U)) e) 1=0
  rw [map_sub (receiverExteriorTrace k alpha p) U _]
  simp only [Pi.sub_apply,lineValue_sub,receiverCornerRepresentative_exterior]
  constructor
  · change receiverCornerData U e-lineValue
      (lineEndpointAffine hk (receiverCornerData U e) (receiverCornerData U (e+1))) 0=0
    simp [lineEndpointAffine,lineValue,linePoint]
  · rw [receiverExteriorTrace_corner hsg]
    simp [lineEndpointAffine,lineValue,linePoint]

/-- The four scalar corner modes: constant, X, Y, and original g. -/
def receiverCornerModeValue (eta : ℝ) (i : Fin 4) : Fin 4 → ℝ :=
  ![fun _ => 1,fun e => (receiverOuter eta e).1,
    fun e => (receiverOuter eta e).2,receiverSourceCornerValue] i

/-- The literal inverse of the four-corner coordinate matrix. In
particular mode 3 is a physical corner contrast, not a variational row. -/
def receiverCornerModes (eta : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun w := ![((1+eta)*w 0-w 1+w 3)/(1+eta),
    (w 1-w 3)/(1+eta),(w 2+w 0-w 3-w 1)/(1+eta),
    (eta*w 2+(2-2*eta)*w 1+2*eta*w 3-(2+eta)*w 0)/(1+eta)]
  map_add' v w := by
    funext i
    fin_cases i <;> norm_num <;> ring!
  map_smul' c v := by
    funext i
    fin_cases i <;> norm_num <;> ring!

theorem receiverCornerModes_reconstruct {eta : ℝ} (heta : 1+eta≠0)
    (w : Fin 4 → ℝ) :
    (∑ i : Fin 4, receiverCornerModes eta w i • receiverCornerModeValue eta i)=w := by
  funext e
  fin_cases e <;>
    norm_num [Fin.sum_univ_succ,receiverCornerModes,receiverCornerModeValue,
      receiverOuter,receiverSourceCornerValue,Pi.smul_apply,smul_eq_mul]
  all_goals field_simp [heta] <;> ring!

/-- This is an exact equality of produced matched fields. It does not
say that a high-degree input equals its corner representative. -/
theorem receiverCornerRepresentative_modes (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (heta : 1+p.eta≠0) (w : Fin 4 → ℝ) :
    receiverCornerRepresentative hk hsg w=
      ∑ i : Fin 4, receiverCornerModes p.eta w i •
        receiverCornerRepresentative hk hsg (receiverCornerModeValue p.eta i) := by
  calc
    _ = receiverCornerRepresentative hk hsg
        (∑ i : Fin 4, receiverCornerModes p.eta w i • receiverCornerModeValue p.eta i) :=
      congrArg (receiverCornerRepresentative hk hsg)
        (receiverCornerModes_reconstruct heta w).symm
    _ = _ := by simp only [map_sum,map_smul]

end RitzPk.Completion.Planar
