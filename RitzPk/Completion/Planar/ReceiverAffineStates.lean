import RitzPk.Completion.Planar.ReceiverAffineTrials

/-!
# Complete child states of the actual affine receiver trials

Every whole child-edge polynomial is identified, using the physical
owners and all four child vertices. The resulting F,q,c,H state is
computed exactly. The H block is zero because this particular trial is
affine on each child edge; no H mode is removed from the receiver solve.
The common gauge subtraction cancels from all state coordinates.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzMain.Geometry.AffineInterpolation
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def receiverInnerLabel : Fin 4 → Fin 14 := ![10,11,12,13]

theorem receiverAffineCell_inner_endpoints
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (values : Fin 14 → ℝ) (e : Fin 4) :
    receiverAffineCell hsg values (receiverInnerEdgeOwner e)
        (receiverInnerVertex alpha p (edgeVertices e 0))=
      values (receiverInnerLabel (edgeVertices e 0)) ∧
    receiverAffineCell hsg values (receiverInnerEdgeOwner e)
        (receiverInnerVertex alpha p (edgeVertices e 1))=
      values (receiverInnerLabel (edgeVertices e 1)) := by
  have hv (a : Fin 4) : receiverInnerVertex alpha p a=
      euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon (receiverInnerLabel a) := by
    fin_cases a <;> rfl
  rw [hv,hv]
  constructor <;> apply receiverAffineCell_vertex <;> fin_cases e <;> decide +kernel

theorem receiverAffineField_innerRawTrace (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (values : Fin 14 → ℝ) (e : Fin 4) :
    receiverInnerRawTrace k alpha p (receiverAffineField hk hsg values) e=
      lineEndpointAffine hk (values (receiverInnerLabel (edgeVertices e 0)))
        (values (receiverInnerLabel (edgeVertices e 1))) := by
  apply lineValue_injective
  funext t
  rw [receiverInnerRawTrace_value]
  obtain ⟨hleft,hright⟩ := receiverAffineCell_inner_endpoints hsg values e
  have hpoint : trialReceiverChildPoint alpha p e t=
      AffineMap.lineMap (receiverInnerVertex alpha p (edgeVertices e 0))
        (receiverInnerVertex alpha p (edgeVertices e 1)) t := by
    simp only [trialReceiverChildPoint,receiverInnerVertex,AffineMap.lineMap_apply_module]
  change receiverAffineCell hsg values (receiverInnerEdgeOwner e) _=_
  rw [hpoint,AffineMap.apply_lineMap,hleft,hright,AffineMap.lineMap_apply_ring]
  simp only [lineEndpointAffine,lineValue,linePoint]
  ring

/-- Complete four-block state of affine child data in a,r,v,p order. -/
def receiverVertexState (hk : 0 < k) (alpha : ℝ)
    (values : Fin 4 → ℝ) : PlanarState k alpha :=
  (⟨lineEndpointAffine hk (alpha*(values 1-values 2))
      ((alpha-1)*(values 1-values 2)),by
      change lineValue (lineEndpointAffine hk (alpha*(values 1-values 2))
        ((alpha-1)*(values 1-values 2))) alpha=0
      simp only [lineEndpointAffine,lineValue,linePoint]
      ring⟩,
   ⟨lineEndpointAffine hk (values 1-values 3) 0,lineEndpointAffine_one hk _ _⟩,
   ⟨lineEndpointAffine hk 0 (values 0-values 1),lineEndpointAffine_zero hk _ _⟩,0)

theorem receiverVertexState_common_constant (hk : 0 < k) (alpha c : ℝ)
    (values : Fin 4 → ℝ) :
    receiverVertexState hk alpha (fun v => values v-c)=
      receiverVertexState hk alpha values := by
  have hd (i j : Fin 4) : (values i-c)-(values j-c)=values i-values j := by ring
  simp only [receiverVertexState,hd]

theorem receiverAffineField_innerState (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (values : Fin 14 → ℝ) :
    receiverInnerState hk hsg (receiverAffineField hk hsg values)=
      receiverVertexState hk alpha (fun v => values (receiverInnerLabel v)) := by
  have hval (e : Fin 4) (t : ℝ) :
      lineValue (receiverInnerAnchoredEdge k alpha p e (receiverAffineField hk hsg values)) t =
        lineValue (lineEndpointAffine hk (values (receiverInnerLabel (edgeVertices e 0)))
          (values (receiverInnerLabel (edgeVertices e 1)))) t -
        lineValue (lineEndpointAffine hk (values (receiverInnerLabel (edgeVertices 0 0)))
          (values (receiverInnerLabel (edgeVertices 0 1)))) alpha := by
    change lineValue (receiverInnerRawTrace k alpha p (receiverAffineField hk hsg values) e) t -
      lineValue (receiverInnerRawTrace k alpha p (receiverAffineField hk hsg values) 0) alpha = _
    rw [receiverAffineField_innerRawTrace,receiverAffineField_innerRawTrace]
  change (receiverInnerFullTrace hsg (receiverAffineField hk hsg values)).toState hk=_
  apply Prod.ext
  · apply Subtype.ext
    apply lineValue_injective
    funext t
    change lineValue (receiverInnerAnchoredEdge k alpha p 0
      (receiverAffineField hk hsg values)) t=_
    simp only [lineValue_sub,lineValue_constant,hval]
    norm_num [receiverVertexState,edgeVertices,receiverInnerLabel,
      lineEndpointAffine,lineValue,linePoint] <;> ring!
  · apply Prod.ext
    · apply Subtype.ext
      apply lineValue_injective
      funext t
      change lineValue (receiverInnerAnchoredEdge k alpha p 1
        (receiverAffineField hk hsg values)-
        receiverInnerAnchoredEdge k alpha p 2 (receiverAffineField hk hsg values)) t=_
      simp only [lineValue_sub,lineValue_constant,hval]
      norm_num [receiverVertexState,edgeVertices,receiverInnerLabel,
        lineEndpointAffine,lineValue,linePoint] <;> ring!
    · apply Prod.ext
      · apply Subtype.ext
        apply lineValue_injective
        funext t
        change lineValue (receiverInnerAnchoredEdge k alpha p 1
          (receiverAffineField hk hsg values)-lineConstant k
          (lineValue (receiverInnerAnchoredEdge k alpha p 0
            (receiverAffineField hk hsg values)) 0)) t=_
        simp only [lineValue_sub,lineValue_constant,hval]
        norm_num [receiverVertexState,edgeVertices,receiverInnerLabel,
          lineEndpointAffine,lineValue,linePoint] <;> ring!
      · apply Subtype.ext
        apply lineValue_injective
        funext t
        change lineValue (receiverInnerAnchoredEdge k alpha p 3
          (receiverAffineField hk hsg values)-lineEndpointAffine hk
          (lineValue (receiverInnerAnchoredEdge k alpha p 0
            (receiverAffineField hk hsg values)) 1)
          (lineValue (receiverInnerAnchoredEdge k alpha p 0
            (receiverAffineField hk hsg values)) 0-
            lineValue (receiverInnerAnchoredEdge k alpha p 1
              (receiverAffineField hk hsg values)-
              receiverInnerAnchoredEdge k alpha p 2
                (receiverAffineField hk hsg values)) 0)) t=0
        simp only [lineValue_sub,lineValue_constant,hval]
        norm_num [edgeVertices,receiverInnerLabel,lineEndpointAffine,lineValue,linePoint] <;> ring!

/-- Exact positive-width sharp-trial state, including H=0. The single
eta*alpha gauge subtraction has cancelled from the complete state. -/
theorem receiverSharpTrial_innerState (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    receiverInnerState hk hsg (receiverSharpTrial hk hsg)=
      receiverVertexState hk alpha
        (fun v => receiverSharpVertexValue p (receiverInnerLabel v)) := by
  rw [receiverSharpTrial,receiverAffineField_innerState,
    receiverVertexState_common_constant]

theorem receiverSharpTrial_short_bubble_zero (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    (receiverInnerState hk hsg (receiverSharpTrial hk hsg)).2.2.2=0 := by
  rw [receiverSharpTrial_innerState]
  rfl

/-- D_u changes only H. It is exactly the identity on this constructed
affine trial state. This says nothing about the H block of the minimizer. -/
theorem receiverSharpTrial_shortScale (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (u : ℝ) :
    shortScale u (receiverInnerState hk hsg (receiverSharpTrial hk hsg))=
      receiverInnerState hk hsg (receiverSharpTrial hk hsg) := by
  rw [receiverSharpTrial_innerState]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  exact smul_zero (Real.sqrt u)

/-- The explicit complete trial-state map is linear in all four child
values. Scalar coefficient functionals may therefore use the ordinary
finite-dimensional topology on these four real inputs. -/
def receiverVertexStateLinear (hk : 0 < k) (alpha : ℝ) :
    (Fin 4 → ℝ) →ₗ[ℝ] PlanarState k alpha where
  toFun := receiverVertexState hk alpha
  map_add' x y := by
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      funext z
      change alpha*((x 1+y 1)-(x 2+y 2))+
        ((alpha-1)*((x 1+y 1)-(x 2+y 2))-alpha*((x 1+y 1)-(x 2+y 2)))*z 0=
        (alpha*(x 1-x 2)+((alpha-1)*(x 1-x 2)-alpha*(x 1-x 2))*z 0)+
        (alpha*(y 1-y 2)+((alpha-1)*(y 1-y 2)-alpha*(y 1-y 2))*z 0)
      ring
    · apply Prod.ext
      · apply Subtype.ext
        apply Subtype.ext
        funext z
        change ((x 1+y 1)-(x 3+y 3))+(0-((x 1+y 1)-(x 3+y 3)))*z 0=
          ((x 1-x 3)+(0-(x 1-x 3))*z 0)+((y 1-y 3)+(0-(y 1-y 3))*z 0)
        ring
      · apply Prod.ext
        · apply Subtype.ext
          apply Subtype.ext
          funext z
          change 0+(((x 0+y 0)-(x 1+y 1))-0)*z 0=
            (0+((x 0-x 1)-0)*z 0)+(0+((y 0-y 1)-0)*z 0)
          ring
        · exact (add_zero _).symm
  map_smul' c x := by
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      funext z
      change alpha*(c*x 1-c*x 2)+
        ((alpha-1)*(c*x 1-c*x 2)-alpha*(c*x 1-c*x 2))*z 0=
        c*(alpha*(x 1-x 2)+((alpha-1)*(x 1-x 2)-alpha*(x 1-x 2))*z 0)
      ring
    · apply Prod.ext
      · apply Subtype.ext
        apply Subtype.ext
        funext z
        change (c*x 1-c*x 3)+(0-(c*x 1-c*x 3))*z 0=
          c*((x 1-x 3)+(0-(x 1-x 3))*z 0)
        ring
      · apply Prod.ext
        · apply Subtype.ext
          apply Subtype.ext
          funext z
          change 0+((c*x 0-c*x 1)-0)*z 0=c*(0+((x 0-x 1)-0)*z 0)
          ring
        · exact (smul_zero c).symm

@[simp] theorem receiverVertexStateLinear_apply (hk : 0 < k) (alpha : ℝ)
    (x : Fin 4 → ℝ) : receiverVertexStateLinear hk alpha x=receiverVertexState hk alpha x := rfl

end RitzPk.Completion.Planar
