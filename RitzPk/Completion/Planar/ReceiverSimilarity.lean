import RitzPk.Completion.Planar.ReceiverHomothety
import RitzPk.Completion.Planar.ReceiverCondensation
import RitzPk.Completion.Planar.ReceiverControl

/-!
# The complete receiver solve on a fixed reference space

At fixed u,eta,zeta, shrinking epsilon changes the eight-cell receiver
by a literal positive similarity. This module transports the entire
matched polynomial space, both complete four-edge traces, its common
anchor, every PSD-loaded energy, and its exact fibre minimizer.

In dimension two the energy factor is exactly one. Consequently the
existing fixed-geometry control constant is independent of every later
epsilon and every PSD load when measured in these material coordinates.
This does not claim uniformity as u,eta,zeta vanish.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {q p : Parameters}

namespace ReceiverSimilarity

variable (hq : 0 < q.epsilon) (hp : 0 < p.epsilon) (he : p.epsilon < q.epsilon)
  (hu : p.u=q.u) (heta : p.eta=q.eta) (hzeta : p.zeta=q.zeta)
  (hqsg : FullSigns alpha q.u q.eta q.zeta q.epsilon)
  (hpsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)

def equiv : ReceiverFields k alpha q ≃ₗ[ℝ] ReceiverFields k alpha p where
  toFun U :=
    ⟨fun i => (receiverReferenceSimilarity q p hq hp he).polynomialEquiv k (U.val i),by
      intro i j z hi hj
      let F := receiverReferenceSimilarity q p hq hp he
      have hi' : z ∈ F.apply '' frameTriangle alpha q (receiverFrameIndex i) := by
        rwa [receiverReferenceSimilarity_cellImage hq hp he hu heta hzeta hqsg hpsg]
      have hj' : z ∈ F.apply '' frameTriangle alpha q (receiverFrameIndex j) := by
        rwa [receiverReferenceSimilarity_cellImage hq hp he hu heta hzeta hqsg hpsg]
      exact (F.matchedEquiv (fun _ : Fin 8 => k)
        (fun i => frameTriangle alpha q (receiverFrameIndex i)) U).property i j z hi' hj'⟩
  invFun U :=
    ⟨fun i => ((receiverReferenceSimilarity q p hq hp he).polynomialEquiv k).symm (U.val i),by
      intro i j z hi hj
      let F := receiverReferenceSimilarity q p hq hp he
      change (U.val i).val (F.apply z)=(U.val j).val (F.apply z)
      apply U.property i j
      · dsimp only
        rw [← receiverReferenceSimilarity_cellImage hq hp he hu heta hzeta hqsg hpsg i]
        exact mem_image_of_mem F.apply hi
      · dsimp only
        rw [← receiverReferenceSimilarity_cellImage hq hp he hu heta hzeta hqsg hpsg j]
        exact mem_image_of_mem F.apply hj⟩
  left_inv U := by
    apply Subtype.ext
    funext i
    exact ((receiverReferenceSimilarity q p hq hp he).polynomialEquiv k).symm_apply_apply _
  right_inv U := by
    apply Subtype.ext
    funext i
    exact ((receiverReferenceSimilarity q p hq hp he).polynomialEquiv k).apply_symm_apply _
  map_add' U V := by
    apply Subtype.ext
    funext i
    exact map_add ((receiverReferenceSimilarity q p hq hp he).polynomialEquiv k) (U.val i) (V.val i)
  map_smul' a U := by
    apply Subtype.ext
    funext i
    exact map_smul ((receiverReferenceSimilarity q p hq hp he).polynomialEquiv k) a (U.val i)

@[simp] theorem equiv_at_map (U : ReceiverFields k alpha q) (i : Fin 8) (z : E 2) :
    ((equiv hq hp he hu heta hzeta hqsg hpsg U).val i).val
      ((receiverReferenceSimilarity q p hq hp he).apply z)=(U.val i).val z := by
  exact similarityMatchedEquiv_apply_at_map
    (receiverReferenceSimilarity q p hq hp he).rotation
    (receiverReferenceSimilarity q p hq hp he).translation
    (receiverReferenceSimilarity q p hq hp he).ratioPos.ne'
    (fun _ : Fin 8 => k) (fun i => frameTriangle alpha q (receiverFrameIndex i)) U i z

theorem energy (U V : ReceiverFields k alpha q) :
    matchedEnergy (equiv hq hp he hu heta hzeta hqsg hpsg U)
      (equiv hq hp he hu heta hzeta hqsg hpsg V)=matchedEnergy U V := by
  let F := receiverReferenceSimilarity q p hq hp he
  have h := F.matched_energy (by norm_num : 2 ≤ 2) (fun _ : Fin 8 => k)
    (fun i => frameTriangle alpha q (receiverFrameIndex i)) (receiverCell_compact hqsg) U V
  simp only [Nat.sub_self,pow_zero,one_mul] at h
  unfold matchedEnergy at h ⊢
  convert h using 1
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only [F]
  rw [receiverReferenceSimilarity_cellImage hq hp he hu heta hzeta hqsg hpsg i]
  rfl

private theorem placement_eq (hu : p.u=q.u) (heta : p.eta=q.eta) (z : Point) :
    (receiverReferenceSimilarity q p hq hp he).apply
      (ofPoint (placement alpha q.u q.eta q.epsilon z)) =
      ofPoint (placement alpha p.u p.eta p.epsilon z) := by
  rw [receiverReferenceSimilarity_apply,hu,heta]
  have hpoint (w : Point) : ofPoint w = pairPlane w := rfl
  simp only [hpoint]
  rw [← map_smul, ← map_smul, ← map_add]
  apply congrArg pairPlane
  apply Prod.ext <;>
    simp only [placement,centralChild,point_smul_fst,point_smul_snd,
      Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] <;>
    field_simp [hq.ne'] <;> ring

theorem source_vertex (hu : p.u=q.u) (heta : p.eta=q.eta) (i : Fin 4) :
    (receiverReferenceSimilarity q p hq hp he).apply (receiverSourceVertex alpha q i)=
      receiverSourceVertex alpha p i := by
  rw [receiverSourceVertex_eq_placement,receiverSourceVertex_eq_placement]
  exact (placement_eq (alpha := alpha) hq hp he hu heta _).trans
    (by rw [heta])

theorem inner_vertex (hu : p.u=q.u) (heta : p.eta=q.eta)
    (hzeta : p.zeta=q.zeta) (i : Fin 4) :
    (receiverReferenceSimilarity q p hq hp he).apply (receiverInnerVertex alpha q i)=
      receiverInnerVertex alpha p i := by
  unfold receiverInnerVertex
  exact (placement_eq (alpha := alpha) hq hp he hu heta _).trans
    (by rw [hu,heta,hzeta])

theorem source_edge (hu : p.u=q.u) (heta : p.eta=q.eta) (e : Fin 4) (t : ℝ) :
    (receiverReferenceSimilarity q p hq hp he).apply (receiverSourceEdgePoint alpha q e t)=
      receiverSourceEdgePoint alpha p e t := by
  unfold receiverSourceEdgePoint
  rw [trialSimilarity_affine_combination,source_vertex hq hp he hu heta,
    source_vertex hq hp he hu heta]

theorem inner_edge (hu : p.u=q.u) (heta : p.eta=q.eta)
    (hzeta : p.zeta=q.zeta) (e : Fin 4) (t : ℝ) :
    (receiverReferenceSimilarity q p hq hp he).apply (trialReceiverChildPoint alpha q e t)=
      trialReceiverChildPoint alpha p e t := by
  change (receiverReferenceSimilarity q p hq hp he).apply
      ((1-t) • receiverInnerVertex alpha q (edgeVertices e 0)+
        t • receiverInnerVertex alpha q (edgeVertices e 1))=
    (1-t) • receiverInnerVertex alpha p (edgeVertices e 0)+
      t • receiverInnerVertex alpha p (edgeVertices e 1)
  rw [trialSimilarity_affine_combination,inner_vertex hq hp he hu heta hzeta,
    inner_vertex hq hp he hu heta hzeta]

theorem exterior_trace (U : ReceiverFields k alpha q) :
    receiverExteriorTrace k alpha p (equiv hq hp he hu heta hzeta hqsg hpsg U)=
      receiverExteriorTrace k alpha q U := by
  funext e
  apply lineValue_injective
  funext t
  rw [receiverExteriorTrace_value,receiverExteriorTrace_value,
    ← source_edge hq hp he hu heta e t,equiv_at_map]

theorem inner_raw_trace (U : ReceiverFields k alpha q) :
    receiverInnerRawTrace k alpha p (equiv hq hp he hu heta hzeta hqsg hpsg U)=
      receiverInnerRawTrace k alpha q U := by
  funext e
  apply lineValue_injective
  funext t
  rw [receiverInnerRawTrace_value,receiverInnerRawTrace_value,
    ← inner_edge hq hp he hu heta hzeta e t,equiv_at_map]

theorem inner_state (hk : 0 < k) (U : ReceiverFields k alpha q) :
    receiverInnerState hk hpsg (equiv hq hp he hu heta hzeta hqsg hpsg U)=
      receiverInnerState hk hqsg U := by
  have hraw := inner_raw_trace hq hp he hu heta hzeta hqsg hpsg U
  have hfull : receiverInnerFullTrace hpsg (equiv hq hp he hu heta hzeta hqsg hpsg U)=
      receiverInnerFullTrace hqsg U := by
    apply edgePolynomial_ext
    intro e
    rw [receiverInnerFullTrace_edge,receiverInnerFullTrace_edge]
    change receiverInnerRawTrace k alpha p (equiv hq hp he hu heta hzeta hqsg hpsg U) e -
      lineConstant k (lineValue (receiverInnerRawTrace k alpha p
        (equiv hq hp he hu heta hzeta hqsg hpsg U) 0) alpha) = _
    rw [hraw]
    rfl
  simp only [receiverInnerState,LinearMap.comp_apply,hfull]

theorem loaded_energy (hk : 0 < k) (A : RealAction (PlanarState k alpha))
    (U V : ReceiverFields k alpha q) :
    receiverLoadedAction hk hpsg A (equiv hq hp he hu heta hzeta hqsg hpsg U)
      (equiv hq hp he hu heta hzeta hqsg hpsg V)=receiverLoadedAction hk hqsg A U V := by
  rw [receiverLoadedAction_apply,receiverLoadedAction_apply,energy,inner_state,inner_state]

/-- The entire minimizer commutes with the physical similarity, for
every PSD child load and every complete exterior polynomial datum. -/
theorem projection (hk : 0 < k) (A : RealAction (PlanarState k alpha))
    (hAs : actionSymmetric A) (hA : actionPSD A) (U : ReceiverFields k alpha q) :
    receiverFibreProjection hk hpsg A hA (equiv hq hp he hu heta hzeta hqsg hpsg U)=
      equiv hq hp he hu heta hzeta hqsg hpsg (receiverFibreProjection hk hqsg A hA U) := by
  let E := equiv (k := k) hq hp he hu heta hzeta hqsg hpsg
  symm
  apply receiverFibreProjection_unique hk hpsg A hAs hA (E U)
  constructor
  · rw [exterior_trace,exterior_trace,receiverFibreProjection_trace]
  · intro V hV
    obtain ⟨W,rfl⟩ := E.surjective V
    have htrace : receiverExteriorTrace k alpha q W=receiverExteriorTrace k alpha q U := by
      simpa only [E,exterior_trace] using hV
    simpa only [E,loaded_energy] using
      (receiverFibreProjection_minimizes hk hqsg A hAs hA U).2 W htrace

theorem exterior_anchor (U : ReceiverFields k alpha q) :
    receiverExteriorAnchor k alpha p (equiv hq hp he hu heta hzeta hqsg hpsg U)=
      receiverExteriorAnchor k alpha q U :=
  congrArg (fun t : ReceiverExterior k => lineValue (t 0) 0)
    (exterior_trace hq hp he hu heta hzeta hqsg hpsg U)

theorem anchored_energy (U : ReceiverFields k alpha q) :
    receiverAnchoredAction hpsg (equiv hq hp he hu heta hzeta hqsg hpsg U)
      (equiv hq hp he hu heta hzeta hqsg hpsg U)=receiverAnchoredAction hqsg U U := by
  rw [receiverAnchoredAction_diagonal,receiverAnchoredAction_diagonal,energy,exterior_anchor]

end ReceiverSimilarity

/-- Fixed reference geometry gives one anchored-energy constant for every
smaller epsilon and every PSD load. -/
theorem receiver_projection_final_width_control (hk : 0 < k) (q : Parameters)
    (hq : 0 < q.epsilon) (hqsg : FullSigns alpha q.u q.eta q.zeta q.epsilon) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : Parameters) (hp : 0 < p.epsilon)
      (he : p.epsilon < q.epsilon) (hu : p.u=q.u) (heta : p.eta=q.eta)
      (hzeta : p.zeta=q.zeta) (hpsg : FullSigns alpha p.u p.eta p.zeta p.epsilon),
      ∀ (A : RealAction (PlanarState k alpha)) (hAs : actionSymmetric A) (hA : actionPSD A)
      (U : ReceiverFields k alpha q),
        receiverAnchoredAction hpsg
          (receiverFibreProjection hk hpsg A hA
            (ReceiverSimilarity.equiv hq hp he hu heta hzeta hqsg hpsg U))
          (receiverFibreProjection hk hpsg A hA
            (ReceiverSimilarity.equiv hq hp he hu heta hzeta hqsg hpsg U)) ≤
          C*receiverAnchoredAction hqsg U U := by
  obtain ⟨C,hC,hcontrol⟩ := receiverFibreProjection_uniform_control hk hqsg
  refine ⟨C,hC,?_⟩
  intro p hp he hu heta hzeta hpsg A hAs hA U
  rw [ReceiverSimilarity.projection hq hp he hu heta hzeta hqsg hpsg hk A hAs hA,
    ReceiverSimilarity.anchored_energy]
  exact hcontrol A hAs hA U

/-- The same physical similarity transports all four state blocks.
The bound is uniform in the final width and in the PSD load, with
u,eta,zeta fixed before the reference constant is chosen. -/
theorem receiver_innerState_final_width_control (hk : 0 < k) (q : Parameters)
    (hq : 0 < q.epsilon) (hqsg : FullSigns alpha q.u q.eta q.zeta q.epsilon) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : Parameters) (hp : 0 < p.epsilon)
      (he : p.epsilon < q.epsilon) (hu : p.u=q.u) (heta : p.eta=q.eta)
      (hzeta : p.zeta=q.zeta) (hpsg : FullSigns alpha p.u p.eta p.zeta p.epsilon),
      ∀ (A : RealAction (PlanarState k alpha)) (hAs : actionSymmetric A) (hA : actionPSD A)
      (U : ReceiverFields k alpha q),
        stateSq (receiverInnerState hk hpsg
          (receiverFibreProjection hk hpsg A hA
            (ReceiverSimilarity.equiv hq hp he hu heta hzeta hqsg hpsg U))) ≤
          C*receiverAnchoredAction hqsg U U := by
  obtain ⟨C,hC,hcontrol⟩ := receiverFibreProjection_uniform_innerState hk hqsg
  refine ⟨C,hC,?_⟩
  intro p hp he hu heta hzeta hpsg A hAs hA U
  rw [ReceiverSimilarity.projection hq hp he hu heta hzeta hqsg hpsg hk A hAs hA,
    ReceiverSimilarity.inner_state]
  exact hcontrol A hAs hA U

end RitzPk.Completion.Planar
