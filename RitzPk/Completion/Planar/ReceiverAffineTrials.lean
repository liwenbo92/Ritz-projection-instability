import RitzPk.Completion.Planar.ReceiverSourceDatum

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzMain.Geometry.AffineInterpolation RitzMain.Geometry.OrderedRefinement
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def receiverVertexAssignment (alpha : ℝ) (p : Parameters)
    (values : Fin 14 → ℝ) (z : E 2) : ℝ :=
  if h : ∃ v : Fin 14,
      euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon v=z
  then values h.choose else 0

theorem receiverVertexAssignment_vertex
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (values : Fin 14 → ℝ) (v : Fin 14) :
    receiverVertexAssignment alpha p values
      (euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon v)=values v := by
  unfold receiverVertexAssignment
  rw [dif_pos ⟨v,rfl⟩]
  apply congrArg values
  apply euclideanFullVertex_injective alpha p.u p.eta p.zeta p.epsilon hsg
  exact Classical.choose_spec (show ∃ w : Fin 14,
    euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon w=
      euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon v from ⟨v,rfl⟩)

def receiverAffineCell
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (values : Fin 14 → ℝ) (i : Fin 8) : E 2 →ᵃ[ℝ] ℝ :=
  nodal (frameBasis alpha p.u p.eta p.zeta p.epsilon hsg (receiverFrameIndex i))
    (receiverVertexAssignment alpha p values ∘
      frameBasis alpha p.u p.eta p.zeta p.epsilon hsg (receiverFrameIndex i))

def receiverAffineField (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (values : Fin 14 → ℝ) : ReceiverFields k alpha p :=
  ⟨fun i => ⟨receiverAffineCell hsg values i,
    totalDegreeSpace_mono (by omega : 1 ≤ k)
      (affineMap_mem_totalDegree_one (receiverAffineCell hsg values i))⟩,by
    intro i j z hi hj
    apply nodal_eq_on_shared_vertices_hull
      (frameBasis alpha p.u p.eta p.zeta p.epsilon hsg (receiverFrameIndex i))
      (frameBasis alpha p.u p.eta p.zeta p.epsilon hsg (receiverFrameIndex j))
      (receiverVertexAssignment alpha p values)
    rw [← frameBasis_inter alpha p.u p.eta p.zeta p.epsilon hsg]
    change z ∈ convexHull ℝ (range
      (frameBasis alpha p.u p.eta p.zeta p.epsilon hsg (receiverFrameIndex i))) ∩
      convexHull ℝ (range
        (frameBasis alpha p.u p.eta p.zeta p.epsilon hsg (receiverFrameIndex j)))
    rw [receiverSource_frameBasis_hull hsg,receiverSource_frameBasis_hull hsg]
    exact ⟨hi,hj⟩⟩

theorem receiverAffineCell_vertex
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (values : Fin 14 → ℝ) (i : Fin 8) (v : Fin 14)
    (hv : v ∈ fullLabels (RitzPk.PlanarGeometry.frameIndex (receiverFrameIndex i))) :
    receiverAffineCell hsg values i
      (euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon v)=values v := by
  have hrange : euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon v ∈
      range (frameBasis alpha p.u p.eta p.zeta p.epsilon hsg (receiverFrameIndex i)) := by
    rw [frameBasis,fullFilledBasis_range]
    exact ⟨v,hv,rfl⟩
  obtain ⟨a,ha⟩ := hrange
  rw [← ha]
  change nodal _ _ _=_
  rw [nodal_vertex,Function.comp_apply,ha,receiverVertexAssignment_vertex hsg]

def receiverSourceLabel : Fin 4 → Fin 14 := ![6,9,2,8]

theorem receiverAffineCell_exterior_endpoints
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (values : Fin 14 → ℝ) (e : Fin 4) :
    receiverAffineCell hsg values (receiverInteriorEdgeOwner e)
        (receiverSourceVertex alpha p e)=values (receiverSourceLabel e) ∧
    receiverAffineCell hsg values (receiverInteriorEdgeOwner e)
        (receiverSourceVertex alpha p (e+1))=values (receiverSourceLabel (e+1)) := by
  have hv (a : Fin 4) : receiverSourceVertex alpha p a=
      euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon (receiverSourceLabel a) := by
    fin_cases a <;> rfl
  rw [hv,hv]
  constructor <;> apply receiverAffineCell_vertex <;> fin_cases e <;> decide +kernel

theorem receiverAffineField_exterior (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (values : Fin 14 → ℝ) (e : Fin 4) :
    receiverExteriorTrace k alpha p (receiverAffineField hk hsg values) e=
      lineEndpointAffine hk (values (receiverSourceLabel e))
        (values (receiverSourceLabel (e+1))) := by
  apply lineValue_injective
  funext t
  rw [receiverExteriorTrace_value]
  obtain ⟨hleft,hright⟩ := receiverAffineCell_exterior_endpoints hsg values e
  have hpoint : receiverSourceEdgePoint alpha p e t=
      AffineMap.lineMap (receiverSourceVertex alpha p e)
        (receiverSourceVertex alpha p (e+1)) t := by
    simp only [receiverSourceEdgePoint,AffineMap.lineMap_apply_module]
  change receiverAffineCell hsg values (receiverInteriorEdgeOwner e) _=_
  rw [hpoint,AffineMap.apply_lineMap,hleft,hright,AffineMap.lineMap_apply_ring]
  simp only [lineEndpointAffine,lineValue,linePoint]
  ring

def receiverContactTrialValue (X : ℝ) : ℝ := (X-1)/3

def receiverLeftTrialValue (eta Y : ℝ) : ℝ := eta*(Y+1+eta)/(2+eta)

/-- Positive-width data at all physical vertices, in their original
labels. The receiver does not use the values on absent vertices. -/
def receiverSharpVertexValue (p : Parameters) (v : Fin 14) : ℝ :=
  if v=10 then receiverContactTrialValue (receiverChild p.u p.eta p.zeta 0).1
  else if v=11 then receiverLeftTrialValue p.eta (receiverChild p.u p.eta p.zeta 1).2
  else if v=12 then receiverLeftTrialValue p.eta (receiverChild p.u p.eta p.zeta 2).2
  else if v=13 then receiverContactTrialValue (receiverChild p.u p.eta p.zeta 3).1
  else p.eta*receiverSourceVertexValue v

theorem receiverSharpVertexValue_exterior (p : Parameters) (e : Fin 4) :
    receiverSharpVertexValue p (receiverSourceLabel e)=p.eta*receiverSourceCornerValue e := by
  fin_cases e <;> rfl

/-- The common subtraction is eta*alpha, the same root gauge as the
normalized source receiver. It does not alter any physical gradient. -/
def receiverSharpTrial (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) : ReceiverFields k alpha p :=
  receiverAffineField hk hsg (fun v => receiverSharpVertexValue p v-p.eta*alpha)

theorem receiverSharpTrial_exterior (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (e : Fin 4) :
    receiverExteriorTrace k alpha p (receiverSharpTrial hk hsg) e=
      p.eta • lineEndpointAffine hk (receiverSourceCornerValue e-alpha)
        (receiverSourceCornerValue (e+1)-alpha) := by
  rw [receiverSharpTrial,receiverAffineField_exterior,
    receiverSharpVertexValue_exterior,receiverSharpVertexValue_exterior]
  rw [← lineEndpointAffine_smul]
  congr 1 <;> ring

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

theorem receiverSharpTrial_same_source_fibre
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    receiverExteriorTrace k alpha p (receiverSharpTrial hk hsg)=
      receiverExteriorTrace k alpha p
        (p.eta • R.receiverRestriction k (R.receiverSourceTrial hk hsg)) := by
  funext e
  rw [map_smul]
  change _=p.eta • receiverExteriorTrace k alpha p
    (R.receiverRestriction k (R.receiverSourceTrial hk hsg)) e
  rw [receiverSharpTrial_exterior,R.receiverSourceTrial_exterior hk hsg]

end PhysicalModel
end RitzPk.Completion.Planar
