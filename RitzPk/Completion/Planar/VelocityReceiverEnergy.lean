import RitzPk.Completion.Planar.VelocityReceiverAmplitude
import RitzPk.Completion.Planar.VelocityTrialEnergy
import RitzPk.Completion.Planar.ReceiverEnergy

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {q p : Parameters}

theorem velocityReceiverField_reference_polynomial (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (hq : 0 < q.epsilon)
    (he : p.epsilon < q.epsilon) (hequarter : p.epsilon ≤ 1/4)
    (hu : p.u=q.u) (heta : p.eta=q.eta) (hzeta : p.zeta=q.zeta)
    (hqsg : FullSigns alpha q.u q.eta q.zeta q.epsilon)
    (hpsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) (i : Fin 8) :
    ((receiverReferenceSimilarity q p hq hp.epsilon_pos he).polynomialEquiv k).symm
      ((velocityTrialFrame hk strip hp hpsg x v c).val (receiverFrameIndex i))=
    (globalPkInterpolant (k := k) (receiverInterpolationComplex alpha q hqsg)
      (receiverInterpolationVertices alpha q)
      (velocityReceiverData hk strip hp x v c ∘
        (receiverReferenceSimilarity q p hq hp.epsilon_pos he).apply)).val
      (receiverInterpolationIndex hqsg (RitzPk.PlanarGeometry.frameIndex (receiverFrameIndex i))) := by
  rw [velocityTrialFrame_receiver_polynomial hk strip hp hequarter hpsg]
  exact globalCellInterpolant_similarity_pullback
    (receiverInterpolationComplex alpha q hqsg) (receiverInterpolationComplex alpha p hpsg)
    (receiverInterpolationVertices alpha q) (receiverInterpolationVertices alpha p)
    (receiverInterpolationVertices_cover hqsg) (receiverInterpolationVertices_cover hpsg) hk
    (receiverInterpolationIndex hqsg (RitzPk.PlanarGeometry.frameIndex (receiverFrameIndex i)))
    (receiverInterpolationIndex hpsg (RitzPk.PlanarGeometry.frameIndex (receiverFrameIndex i)))
    (fullFilledBasis alpha q.u q.eta q.zeta q.epsilon hqsg
      (RitzPk.PlanarGeometry.frameIndex (receiverFrameIndex i)))
    (fullFilledBasis alpha p.u p.eta p.zeta p.epsilon hpsg
      (RitzPk.PlanarGeometry.frameIndex (receiverFrameIndex i)))
    (by rw [receiverInterpolationIndex_vertices,fullFilledBasis_range])
    (by rw [receiverInterpolationIndex_vertices,fullFilledBasis_range])
    (receiverReferenceSimilarity q p hq hp.epsilon_pos he)
    (receiverReferenceSimilarity_basis hq hp.epsilon_pos he hu heta hzeta hqsg hpsg i)
    (velocityReceiverData hk strip hp x v c)

theorem velocityReceiverEnergy_eq_cell_sum (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) :
    velocityReceiverEnergy hk strip hp hsg x v c=
      ∑ i : Fin 8, physicalCellEnergy (frameTriangle alpha p (receiverFrameIndex i))
        ((velocityTrialFrame hk strip hp hsg x v c).val (receiverFrameIndex i)).val
        ((velocityTrialFrame hk strip hp hsg x v c).val (receiverFrameIndex i)).val := by
  simp only [velocityReceiverEnergy,physicalCellEnergy,real_inner_self_eq_norm_sq]

/-- All eight physical energies are controlled by the same fixed
reference interpolant. The other fourteen cells are used only as a
finite nodal energy bound, not identified with the moving trial. -/
theorem velocityReceiverEnergy_le_reference (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (hq : 0 < q.epsilon)
    (he : p.epsilon < q.epsilon) (hequarter : p.epsilon ≤ 1/4)
    (hu : p.u=q.u) (heta : p.eta=q.eta) (hzeta : p.zeta=q.zeta)
    (hqsg : FullSigns alpha q.u q.eta q.zeta q.epsilon)
    (hpsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) :
    velocityReceiverEnergy hk strip hp hpsg x v c ≤
      8*matchedEnergy
        (globalPkInterpolant (k := k) (receiverInterpolationComplex alpha q hqsg)
          (receiverInterpolationVertices alpha q)
          (velocityReceiverData hk strip hp x v c ∘
            (receiverReferenceSimilarity q p hq hp.epsilon_pos he).apply))
        (globalPkInterpolant (k := k) (receiverInterpolationComplex alpha q hqsg)
          (receiverInterpolationVertices alpha q)
          (velocityReceiverData hk strip hp x v c ∘
            (receiverReferenceSimilarity q p hq hp.epsilon_pos he).apply)) := by
  let F := receiverReferenceSimilarity q p hq hp.epsilon_pos he
  let U := globalPkInterpolant (k := k) (receiverInterpolationComplex alpha q hqsg)
    (receiverInterpolationVertices alpha q) (velocityReceiverData hk strip hp x v c ∘ F.apply)
  let index : Fin 8 → simplicialTopCells (receiverInterpolationComplex alpha q hqsg) :=
    fun i => receiverInterpolationIndex hqsg
      (RitzPk.PlanarGeometry.frameIndex (receiverFrameIndex i))
  have hpoly (i : Fin 8) : (velocityTrialFrame hk strip hp hpsg x v c).val (receiverFrameIndex i)=
      F.polynomialEquiv k (U.val (index i)) := by
    exact (F.polynomialEquiv k).symm_apply_eq.mp
      (velocityReceiverField_reference_polynomial hk strip hp hq he hequarter
        hu heta hzeta hqsg hpsg x v c i)
  have hcell (i : Fin 8) :
      physicalCellEnergy (frameTriangle alpha p (receiverFrameIndex i))
        ((velocityTrialFrame hk strip hp hpsg x v c).val (receiverFrameIndex i)).val
        ((velocityTrialFrame hk strip hp hpsg x v c).val (receiverFrameIndex i)).val=
      physicalCellEnergy
        (simplicialTopCellHull (receiverInterpolationComplex alpha q hqsg) (index i))
        (U.val (index i)).val (U.val (index i)).val := by
    have hcompact : IsCompact (frameTriangle alpha q (receiverFrameIndex i)) := by
      rw [← receiverInterpolationIndex_frame_hull hqsg]
      exact simplicialTopCellHull_isCompact _ _
    rw [hpoly,← receiverReferenceSimilarity_cellImage hq hp.epsilon_pos he hu heta hzeta hqsg hpsg,
      planarSimilarity_polynomial_energy F _ hcompact]
    dsimp only [index]
    rw [receiverInterpolationIndex_frame_hull hqsg]
  rw [velocityReceiverEnergy_eq_cell_sum]
  simp_rw [hcell]
  calc
    _ ≤ ∑ _i : Fin 8, matchedEnergy U U :=
      Finset.sum_le_sum (fun i _ => matched_cell_energy_le U (index i))
    _ = _ := by simp [U,F]

/-- Actual receiver estimate with the required order of choices. The
full degree-k root and velocity, and the raw common constant, are free
after the one fixed-reference energy constant has been chosen. -/
theorem velocityReceiverEnergy_ordered_bound (hk : 0 < k) (strip : FullStripLift k)
    (q : Parameters) (hq : 0 < q.epsilon)
    (hqsg : FullSigns alpha q.u q.eta q.zeta q.epsilon) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : Parameters, ∀ hp : Positive alpha p,
      ∀ hpsg : FullSigns alpha p.u p.eta p.zeta p.epsilon,
        p.u=q.u → p.eta=q.eta → p.zeta=q.zeta →
        p.epsilon < q.epsilon → p.epsilon ≤ 1/4 →
        ∀ x v : PlanarState k alpha, ∀ c : ℝ,
          velocityReceiverEnergy hk strip hp hpsg x v c ≤
            C*p.epsilon^2*velocityInputSq (x,v,c) := by
  let R := receiverInterpolationComplex alpha q hqsg
  let V := receiverInterpolationVertices alpha q
  obtain ⟨A,hA,henergy⟩ := globalPkInterpolant_centered_energy_bound R V k
    (receiverInterpolationVertices_cover hqsg) hk
  obtain ⟨B,hB,hsamples⟩ := velocityReceiverData_sample_squares_bound hk strip alpha q.u q.eta
  let D : ℝ := 8*A*(Fintype.card (MassIndex ↥V k):ℝ)*B^2
  refine ⟨max 1 D,le_max_left _ _,?_⟩
  intro p hp hpsg hu heta hzeta he hequarter x v c
  let F := receiverReferenceSimilarity q p hq hp.epsilon_pos he
  let f := velocityReceiverData hk strip hp x v c ∘ F.apply
  have htransport := velocityReceiverEnergy_le_reference hk strip hp hq he hequarter
    hu heta hzeta hqsg hpsg x v c
  have hnodal := hsamples p hu heta hp hequarter x v c (MassIndex ↥V k)
    (fun a => F.apply (globalLatticeNode V a))
  have hE := henergy f (receiverTrialCommonValue x)
  have hA0 : 0 ≤ A := (show (0:ℝ) ≤ 1 by norm_num).trans hA
  calc
    _ ≤ 8*matchedEnergy (globalPkInterpolant (k := k) R V f)
        (globalPkInterpolant (k := k) R V f) := htransport
    _ ≤ 8*(A*∑ a : MassIndex ↥V k,
        (f (globalLatticeNode V a)-receiverTrialCommonValue x)^2) :=
      mul_le_mul_of_nonneg_left hE (by norm_num)
    _ = (8*A)*(∑ a : MassIndex ↥V k,
        (f (globalLatticeNode V a)-receiverTrialCommonValue x)^2) := by ring
    _ ≤ (8*A)*((Fintype.card (MassIndex ↥V k):ℝ)*B^2*p.epsilon^2*
        velocityInputSq (x,v,c)) :=
      mul_le_mul_of_nonneg_left hnodal (mul_nonneg (by norm_num) hA0)
    _ = D*p.epsilon^2*velocityInputSq (x,v,c) := by dsimp [D]; ring
    _ ≤ max 1 D*p.epsilon^2*velocityInputSq (x,v,c) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
        (velocityInputSq_nonnegative _)

theorem velocityInputSq_shortScaleInv_bound (u : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x v : PlanarState k alpha, ∀ c : ℝ,
      velocityInputSq (shortScaleInv u x,shortScaleInv u v,c) ≤ C*velocityInputSq (x,v,c) := by
  obtain ⟨C,hC,hbound⟩ := stateSq_linear_bound (shortScaleInv (k := k) (alpha := alpha) u)
  refine ⟨C,hC,?_⟩
  intro x v c
  have hc : c^2 ≤ C*c^2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hC (sq_nonneg c)
  dsimp [velocityInputSq]
  calc
    _ ≤ C*stateSq x+C*stateSq v+C*c^2 := add_le_add (add_le_add (hbound x) (hbound v)) hc
    _ = _ := by ring

/-- The receiver estimate in the original short-block normalization.
The inverse short-block coefficient bound follows fixed u and precedes
the final physical width and every independent complete input. -/
theorem velocityReceiverEnergy_normalized_ordered_bound (hk : 0 < k)
    (strip : FullStripLift k) (q : Parameters) (hq : 0 < q.epsilon)
    (hqsg : FullSigns alpha q.u q.eta q.zeta q.epsilon) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : Parameters, ∀ hp : Positive alpha p,
      ∀ hpsg : FullSigns alpha p.u p.eta p.zeta p.epsilon,
        p.u=q.u → p.eta=q.eta → p.zeta=q.zeta →
        p.epsilon < q.epsilon → p.epsilon ≤ 1/4 →
        ∀ x v : PlanarState k alpha, ∀ c : ℝ,
          p.u*velocityReceiverEnergy hk strip hp hpsg
              (shortScaleInv p.u x) (shortScaleInv p.u v) c ≤
            C*p.epsilon^2*velocityInputSq (x,v,c) := by
  obtain ⟨A,hA,henergy⟩ := velocityReceiverEnergy_ordered_bound hk strip q hq hqsg
  obtain ⟨B,hB,hscale⟩ := velocityInputSq_shortScaleInv_bound (k := k) (alpha := alpha) q.u
  let D : ℝ := q.u*A*B
  refine ⟨max 1 D,le_max_left _ _,?_⟩
  intro p hp hpsg hu heta hzeta he hequarter x v c
  have hfirst := mul_le_mul_of_nonneg_left
    (henergy p hp hpsg hu heta hzeta he hequarter (shortScaleInv p.u x) (shortScaleInv p.u v) c)
    hp.u_pos.le
  have hs : velocityInputSq (shortScaleInv p.u x,shortScaleInv p.u v,c) ≤
      B*velocityInputSq (x,v,c) := by
    rw [hu]
    exact hscale x v c
  have hA0 : 0 ≤ A := (show (0:ℝ) ≤ 1 by norm_num).trans hA
  calc
    _ ≤ (p.u*A*p.epsilon^2)*velocityInputSq (shortScaleInv p.u x,shortScaleInv p.u v,c) := by
      simpa only [mul_assoc] using hfirst
    _ ≤ (p.u*A*p.epsilon^2)*(B*velocityInputSq (x,v,c)) :=
      mul_le_mul_of_nonneg_left hs
        (mul_nonneg (mul_nonneg hp.u_pos.le hA0) (sq_nonneg _))
    _ = D*p.epsilon^2*velocityInputSq (x,v,c) := by rw [hu]; dsimp [D]; ring
    _ ≤ max 1 D*p.epsilon^2*velocityInputSq (x,v,c) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
        (velocityInputSq_nonnegative _)

end RitzPk.Completion.Planar
