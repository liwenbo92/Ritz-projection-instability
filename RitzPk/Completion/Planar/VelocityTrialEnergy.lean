import RitzPk.Completion.Planar.VelocityTrialModel

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def velocityRetainedEnergy (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x v : PlanarState k alpha) (c : ℝ) : ℝ :=
  ∑ i : Fin 10, ∫ z in frameTriangle alpha p (retainedFrameIndex i),
    ‖gradient (velocityRetainedPolynomial hk strip hp x v c i).val z‖^2

def velocityReceiverEnergy (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) : ℝ :=
  ∑ i : Fin 8, ∫ z in frameTriangle alpha p (receiverFrameIndex i),
    ‖gradient ((velocityTrialFrame hk strip hp hsg x v c).val (receiverFrameIndex i)).val z‖^2

theorem velocityReceiverEnergy_nonnegative (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) :
    0 ≤ velocityReceiverEnergy hk strip hp hsg x v c :=
  Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => sq_nonneg _))

theorem velocityTrialFrame_energy (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) :
    matchedEnergy (velocityTrialFrame hk strip hp hsg x v c)
        (velocityTrialFrame hk strip hp hsg x v c)=
      velocityRetainedEnergy hk strip hp x v c+velocityReceiverEnergy hk strip hp hsg x v c := by
  simp only [matchedEnergy,real_inner_self_eq_norm_sq]
  rw [frameCellSum_split]
  simp only [velocityTrialFrame_retained hk strip hp he] <;> rfl

theorem velocityTrialModelGauge_bare (R : PhysicalModel alpha p) (hk : 0 < k)
    (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) :
    (R.response k hk).bare (velocityTrialModelGauge R hk strip he hsg x v c)
        (velocityTrialModelGauge R hk strip he hsg x v c)=
      velocityRetainedEnergy hk strip R.positive x v c+
        velocityReceiverEnergy hk strip R.positive hsg x v c := by
  change matchedEnergy (velocityTrialModelField R hk strip hsg x v c)
    (velocityTrialModelField R hk strip hsg x v c)=_
  rw [← velocityTrialFrame_energy hk strip R.positive he hsg x v c]
  unfold matchedEnergy
  apply Fintype.sum_equiv R.frameIndex.symm
  intro i
  have hcell : R.geometry.cells i=frameTriangle alpha p (R.frameIndex.symm i) := by
    rw [← R.frameCells_eq,R.frameIndex.apply_symm_apply]
  simp only [hcell,velocityTrialModelField]

private theorem sum_velocity_pair_bound (f : Fin 10 → ℝ) (g : Fin 4 → Fin 2 → ℝ)
    (hsingle : ∀ i, f i ≤ g (retainedCollarEdgeIndex i) (retainedCollarCellIndex i))
    (hF : f 3+f 4 ≤ g 0 1) (hB : f 5+f 6 ≤ g 3 0) :
    (∑ i : Fin 10, f i) ≤ ∑ e : Fin 4, ∑ i : Fin 2, g e i := by
  have h0 : f 0 ≤ g 1 0 := hsingle 0
  have h1 : f 1 ≤ g 1 1 := hsingle 1
  have h2 : f 2 ≤ g 0 0 := hsingle 2
  have h7 : f 7 ≤ g 3 1 := hsingle 7
  have h8 : f 8 ≤ g 2 0 := hsingle 8
  have h9 : f 9 ≤ g 2 1 := hsingle 9
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change f 0+(f 1+(f 2+(f 3+(f 4+(f 5+(f 6+(f 7+(f 8+f 9)))))))) ≤
    (g 0 0+g 0 1)+((g 1 0+g 1 1)+((g 2 0+g 2 1)+(g 3 0+g 3 1)))
  linarith only [h0,h1,h2,h7,h8,h9,hF,hB]

/-- The original ten-to-eight source-cut multiplicity, for the actual
constructed arbitrary-velocity field. The two repeated cut pieces are
not counted twice as whole uncut triangles. -/
theorem velocityRetainedEnergy_le_uncut (R : PhysicalModel alpha p) (hk : 0 < k)
    (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (x v : PlanarState k alpha) (c : ℝ) :
    velocityRetainedEnergy hk strip R.positive x v c ≤
      ∑ e : Fin 4, matchedEnergy (velocityPhysicalCollar hk strip R.positive x v c e)
        (velocityPhysicalCollar hk strip R.positive x v c e) := by
  let f (i : Fin 10) := ∫ z in frameTriangle alpha p (retainedFrameIndex i),
    ‖gradient (velocityRetainedPolynomial hk strip R.positive x v c i).val z‖^2
  let g (e : Fin 4) (i : Fin 2) :=
    ∫ z in physicalCollarCell (literalCollarStart p e) (literalCollarEdge p e)
      (literalCollarDisplacement alpha p e) p.epsilon i,
      ‖gradient ((velocityPhysicalCollar hk strip R.positive x v c e).val i).val z‖^2
  have hsingle (i : Fin 10) : f i ≤ g (retainedCollarEdgeIndex i) (retainedCollarCellIndex i) := by
    apply setIntegral_mono_set
      (polynomialGradNormSq_integrableOn
        (velocityRetainedPolynomial hk strip R.positive x v c i).property
        (physicalCollarCell_isCompact _ _ _ _ _))
    · exact Filter.Eventually.of_forall (fun _ => sq_nonneg _)
    · exact Filter.Eventually.of_forall (fun z hz => retainedFrameCell_subset R.positive he i hz)
  have hpair (i j : Fin 10) (hij : i ≠ j)
      (hedge : retainedCollarEdgeIndex i=retainedCollarEdgeIndex j)
      (hcell : retainedCollarCellIndex i=retainedCollarCellIndex j) :
      f i+f j ≤ g (retainedCollarEdgeIndex i) (retainedCollarCellIndex i) := by
    have hneq : retainedFrameIndex i ≠ retainedFrameIndex j := by
      intro h
      apply hij
      apply Fin.ext
      exact congrArg (@Fin.val 18) h
    have hc (a : Fin 10) : IsCompact (frameTriangle alpha p (retainedFrameIndex a)) := by
      rw [← R.frameCells_eq]
      exact R.compactCells _
    have hpoly : velocityRetainedPolynomial hk strip R.positive x v c i=
        velocityRetainedPolynomial hk strip R.positive x v c j := by
      unfold velocityRetainedPolynomial
      rw [hedge,hcell]
    have hsubj : frameTriangle alpha p (retainedFrameIndex j) ⊆
        physicalCollarCell (literalCollarStart p (retainedCollarEdgeIndex i))
          (literalCollarEdge p (retainedCollarEdgeIndex i))
          (literalCollarDisplacement alpha p (retainedCollarEdgeIndex i)) p.epsilon
          (retainedCollarCellIndex i) := by
      rw [hedge,hcell]
      exact retainedFrameCell_subset R.positive he j
    dsimp only [f]
    rw [← hpoly]
    exact collar_pair_integral_le _ _ _ (hc i) (hc j)
      (R.frameTriangles_aeDisjoint hneq) (retainedFrameCell_subset R.positive he i) hsubj _
      (polynomialGradNormSq_integrableOn
        (velocityRetainedPolynomial hk strip R.positive x v c i).property
        (physicalCollarCell_isCompact _ _ _ _ _)) (fun _ => sq_nonneg _)
  have hF : f 3+f 4 ≤ g 0 1 := hpair 3 4 (by decide) (by decide) (by decide)
  have hB : f 5+f 6 ≤ g 3 0 := hpair 5 6 (by decide) (by decide) (by decide)
  have hg (e : Fin 4) : matchedEnergy (velocityPhysicalCollar hk strip R.positive x v c e)
      (velocityPhysicalCollar hk strip R.positive x v c e)=∑ i : Fin 2, g e i := by
    simp only [matchedEnergy,real_inner_self_eq_norm_sq,g]
  simp_rw [hg]
  change (∑ i : Fin 10, f i) ≤ ∑ e : Fin 4, ∑ i : Fin 2, g e i
  exact sum_velocity_pair_bound f g hsingle hF hB

def velocityCollarMinimumTotal (hk : 0 < k) (p : Parameters)
    (x v : PlanarState k alpha) (c : ℝ) : ℝ :=
  ∑ e : Fin 4, collarMinimumEnergy hk (literalCollarEdge p e) (literalCollarDisplacement alpha p e)
    (literalCollarTrace hk x e) (velocityLiteralEdge hk v c e)

def velocityCollarErrorTotal (hk : 0 < k) (strip : FullStripLift k) (p : Parameters)
    (x v : PlanarState k alpha) (c : ℝ) : ℝ :=
  ∑ e : Fin 4, collarErrorEnergy (literalCollarEdge p e) (literalCollarDisplacement alpha p e)
    (literalCollarTrace hk x e) (materialStripDeviation hk strip
      (collarGeometricCenter (literalCollarEdge p e) (literalCollarDisplacement alpha p e))
      (literalCollarTrace hk x e) (velocityLiteralEdge hk v c e))

theorem velocityRetainedEnergy_sharp_bound (R : PhysicalModel alpha p) (hk : 0 < k)
    (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (x v : PlanarState k alpha) (c : ℝ) :
    velocityRetainedEnergy hk strip R.positive x v c ≤
      p.epsilon*(velocityCollarMinimumTotal hk p x v c+
        p.epsilon*velocityCollarErrorTotal hk strip p x v c) := by
  apply (velocityRetainedEnergy_le_uncut R hk strip he x v c).trans
  calc
    _ ≤ ∑ e : Fin 4, p.epsilon*(
        collarMinimumEnergy hk (literalCollarEdge p e) (literalCollarDisplacement alpha p e)
          (literalCollarTrace hk x e) (velocityLiteralEdge hk v c e)+
        p.epsilon*collarErrorEnergy (literalCollarEdge p e) (literalCollarDisplacement alpha p e)
          (literalCollarTrace hk x e) (materialStripDeviation hk strip
            (collarGeometricCenter (literalCollarEdge p e) (literalCollarDisplacement alpha p e))
            (literalCollarTrace hk x e) (velocityLiteralEdge hk v c e))) := by
      apply Finset.sum_le_sum
      intro e _
      have h := (abs_le.mp (velocityPhysicalCollar_sharp_error hk strip R.positive
        (by linarith) x v c e)).2
      have hdiv : matchedEnergy (velocityPhysicalCollar hk strip R.positive x v c e)
          (velocityPhysicalCollar hk strip R.positive x v c e)/p.epsilon ≤
        collarMinimumEnergy hk (literalCollarEdge p e) (literalCollarDisplacement alpha p e)
          (literalCollarTrace hk x e) (velocityLiteralEdge hk v c e)+
        p.epsilon*collarErrorEnergy (literalCollarEdge p e) (literalCollarDisplacement alpha p e)
          (literalCollarTrace hk x e) (materialStripDeviation hk strip
            (collarGeometricCenter (literalCollarEdge p e) (literalCollarDisplacement alpha p e))
            (literalCollarTrace hk x e) (velocityLiteralEdge hk v c e)) := by linarith
      simpa only [mul_comm] using (div_le_iff₀ R.positive.epsilon_pos).mp hdiv
    _ = _ := by
      simp only [velocityCollarMinimumTotal,velocityCollarErrorTotal,Finset.mul_sum,
        Finset.sum_add_distrib,mul_add,mul_assoc]

/-- Full actual bare energy, with the still-unestimated receiver energy
explicitly present. This is a sharp retained coefficient, not a claimed
completed limiting upper bound. -/
theorem velocityTrialModelGauge_bare_sharp_upper (R : PhysicalModel alpha p) (hk : 0 < k)
    (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) :
    (R.response k hk).bare (velocityTrialModelGauge R hk strip he hsg x v c)
        (velocityTrialModelGauge R hk strip he hsg x v c) ≤
      p.epsilon*(velocityCollarMinimumTotal hk p x v c+
        p.epsilon*velocityCollarErrorTotal hk strip p x v c)+
      velocityReceiverEnergy hk strip R.positive hsg x v c := by
  rw [velocityTrialModelGauge_bare]
  exact add_le_add (velocityRetainedEnergy_sharp_bound R hk strip he x v c) le_rfl

end RitzPk.Completion.Planar
