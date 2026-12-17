import RitzPk.Completion.Planar.ReceiverAmplitude
import RitzPk.Completion.Planar.ReceiverHomothety
import RitzPk.Completion.Planar.CellNodalEquivariance
import RitzPk.Completion.Planar.FixedNodalEnergy

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {q p : Parameters}

noncomputable instance receiverInterpolationTopCells_fintype (alpha : ℝ) (q : Parameters)
    (hsg : FullSigns alpha q.u q.eta q.zeta q.epsilon) :
    Fintype (simplicialTopCells (receiverInterpolationComplex alpha q hsg)) :=
  (simplicialTopCells_finite _
    (filledMesh alpha q.u q.eta q.zeta q.epsilon hsg).finite_faces).fintype

theorem planarSimilarity_polynomial_energy (F : ChildSimilarity 2) (S : Set (E 2))
    (hS : IsCompact S) (v : totalDegreeSpace 2 k) :
    physicalCellEnergy (F.apply '' S) (F.polynomialEquiv k v).val
        (F.polynomialEquiv k v).val=physicalCellEnergy S v.val v.val := by
  have h := polynomial_similarity_cell_energy (by norm_num : 2 ≤ 2)
    F.rotation F.translation F.ratioPos hS v.property v.property
  simpa only [Nat.sub_self,pow_zero,one_mul] using! h

/-- Exact whole-polynomial pullback for each of the existing eight
receiver fields. This is independent of the top-cell basis ordering. -/
theorem receiverInteriorField_reference_polynomial (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (hq : 0 < q.epsilon)
    (he : p.epsilon < q.epsilon)
    (hu : p.u=q.u) (heta : p.eta=q.eta) (hzeta : p.zeta=q.zeta)
    (hqsg : FullSigns alpha q.u q.eta q.zeta q.epsilon)
    (hpsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x : PlanarState k alpha) (i : Fin 8) :
    ((receiverReferenceSimilarity q p hq hp.epsilon_pos he).polynomialEquiv k).symm
      ((receiverInteriorField hk strip hp hpsg x).val i)=
    (globalPkInterpolant (k := k) (receiverInterpolationComplex alpha q hqsg)
      (receiverInterpolationVertices alpha q)
      (receiverNodalData hk strip hp x ∘
        (receiverReferenceSimilarity q p hq hp.epsilon_pos he).apply)).val
      (receiverInterpolationIndex hqsg (RitzPk.PlanarGeometry.frameIndex (receiverFrameIndex i))) := by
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
    (receiverNodalData hk strip hp x)

theorem physicalCellEnergy_self_nonnegative (S : Set (E 2)) (f : E 2 → ℝ) :
    0 ≤ physicalCellEnergy S f f := by
  apply integral_nonneg
  intro z
  change 0 ≤ inner ℝ (gradient f z) (gradient f z)
  rw [real_inner_self_eq_norm_sq]
  exact sq_nonneg _

/-- Every individual cell contributes a nonnegative summand to the
actual energy of a fixed matched field. -/
theorem matched_cell_energy_le {I : Type*} [Fintype I]
    {degree : I → ℕ} {cells : I → Set (E 2)}
    (U : matchedLocalPk degree cells) (i : I) :
    physicalCellEnergy (cells i) (U.val i).val (U.val i).val ≤ matchedEnergy U U :=
  Finset.single_le_sum (fun j _ => physicalCellEnergy_self_nonnegative (cells j) (U.val j).val)
    (Finset.mem_univ i)

/-- The receiver contributes at most eight times the energy of one
interpolant on the fixed reference mesh. No mesh-changing energy constant
is used and no geometry outside the eight receiver cells is identified. -/
theorem receiverInteriorEnergy_le_reference (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (hq : 0 < q.epsilon)
    (he : p.epsilon < q.epsilon)
    (hu : p.u=q.u) (heta : p.eta=q.eta) (hzeta : p.zeta=q.zeta)
    (hqsg : FullSigns alpha q.u q.eta q.zeta q.epsilon)
    (hpsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (x : PlanarState k alpha) :
    receiverInteriorEnergy hk strip hp hpsg x ≤
      8*matchedEnergy
        (globalPkInterpolant (k := k) (receiverInterpolationComplex alpha q hqsg)
          (receiverInterpolationVertices alpha q)
          (receiverNodalData hk strip hp x ∘
            (receiverReferenceSimilarity q p hq hp.epsilon_pos he).apply))
        (globalPkInterpolant (k := k) (receiverInterpolationComplex alpha q hqsg)
          (receiverInterpolationVertices alpha q)
          (receiverNodalData hk strip hp x ∘
            (receiverReferenceSimilarity q p hq hp.epsilon_pos he).apply)) := by
  let F := receiverReferenceSimilarity q p hq hp.epsilon_pos he
  let U := globalPkInterpolant (k := k) (receiverInterpolationComplex alpha q hqsg)
    (receiverInterpolationVertices alpha q) (receiverNodalData hk strip hp x ∘ F.apply)
  let index : Fin 8 → simplicialTopCells (receiverInterpolationComplex alpha q hqsg) :=
    fun i => receiverInterpolationIndex hqsg
      (RitzPk.PlanarGeometry.frameIndex (receiverFrameIndex i))
  have hpoly (i : Fin 8) : (receiverInteriorField hk strip hp hpsg x).val i=
      F.polynomialEquiv k (U.val (index i)) := by
    exact (F.polynomialEquiv k).symm_apply_eq.mp
      (receiverInteriorField_reference_polynomial hk strip hp hq he hu heta hzeta hqsg hpsg x i)
  have hcell (i : Fin 8) :
      physicalCellEnergy (frameTriangle alpha p (receiverFrameIndex i))
        ((receiverInteriorField hk strip hp hpsg x).val i).val
        ((receiverInteriorField hk strip hp hpsg x).val i).val=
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
  change (∑ i : Fin 8, physicalCellEnergy (frameTriangle alpha p (receiverFrameIndex i))
      ((receiverInteriorField hk strip hp hpsg x).val i).val
      ((receiverInteriorField hk strip hp hpsg x).val i).val) ≤ 8*matchedEnergy U U
  simp_rw [hcell]
  calc
    _ ≤ ∑ _i : Fin 8, matchedEnergy U U :=
      Finset.sum_le_sum (fun i _ => matched_cell_energy_le U (index i))
    _ = _ := by simp

/-- The constant is selected AFTER the full reference tuple q has been
frozen and BEFORE every smaller epsilon and every complete state. It
may depend on k,alpha,u,eta,zeta and the chosen reference width. -/
theorem receiverInteriorEnergy_ordered_bound (hk : 0 < k) (strip : FullStripLift k)
    (q : Parameters) (hq : 0 < q.epsilon)
    (hqsg : FullSigns alpha q.u q.eta q.zeta q.epsilon) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : Parameters, ∀ hp : Positive alpha p,
      ∀ hpsg : FullSigns alpha p.u p.eta p.zeta p.epsilon,
        p.u=q.u → p.eta=q.eta → p.zeta=q.zeta →
        p.epsilon < q.epsilon → p.epsilon ≤ 1/4 → ∀ x : PlanarState k alpha,
          receiverInteriorEnergy hk strip hp hpsg x ≤ C*p.epsilon^2*stateSq x := by
  let R := receiverInterpolationComplex alpha q hqsg
  let V := receiverInterpolationVertices alpha q
  obtain ⟨A,hA,henergy⟩ := globalPkInterpolant_centered_energy_bound R V k
    (receiverInterpolationVertices_cover hqsg) hk
  obtain ⟨B,hB,hsamples⟩ := receiverNodalData_sample_squares_bound hk strip alpha q.u q.eta
  let D : ℝ := 8*A*(Fintype.card (MassIndex ↥V k):ℝ)*B^2
  refine ⟨max 1 D,le_max_left _ _,?_⟩
  intro p hp hpsg hu heta hzeta he hequarter x
  let F := receiverReferenceSimilarity q p hq hp.epsilon_pos he
  let f := receiverNodalData hk strip hp x ∘ F.apply
  have htransport := receiverInteriorEnergy_le_reference hk strip hp hq he hu heta hzeta hqsg hpsg x
  have hnodal := hsamples p hu heta hp hequarter x (MassIndex ↥V k)
    (fun a => F.apply (globalLatticeNode V a))
  have hE := henergy f (receiverTrialCommonValue x)
  have hA0 : 0 ≤ A := (by norm_num : (0:ℝ) ≤ 1).trans hA
  calc
    _ ≤ 8*matchedEnergy (globalPkInterpolant (k := k) R V f)
        (globalPkInterpolant (k := k) R V f) := htransport
    _ ≤ 8*(A*∑ a : MassIndex ↥V k,
        (f (globalLatticeNode V a)-receiverTrialCommonValue x)^2) :=
      mul_le_mul_of_nonneg_left hE (by norm_num)
    _ = (8*A)*(∑ a : MassIndex ↥V k,
        (f (globalLatticeNode V a)-receiverTrialCommonValue x)^2) := by ring
    _ ≤ (8*A)*((Fintype.card (MassIndex ↥V k):ℝ)*B^2*p.epsilon^2*stateSq x) :=
      mul_le_mul_of_nonneg_left hnodal (mul_nonneg (by norm_num) hA0)
    _ = D*p.epsilon^2*stateSq x := by dsimp [D]; ring
    _ ≤ max 1 D*p.epsilon^2*stateSq x :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) (stateSq_nonneg _)

theorem stateSq_linear_bound (L : Module.End ℝ (PlanarState k alpha)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : PlanarState k alpha, stateSq (L x) ≤ C*stateSq x := by
  obtain ⟨C,hC,hbound⟩ := action_domination_exists
    (trialStateCoefficientAction k alpha) (pullAction (trialStateCoefficientAction k alpha) L)
    trialStateCoefficientAction_symmetric trialStateCoefficientAction_positive
  refine ⟨C,hC,fun x => ?_⟩
  simpa only [pullAction_apply,trialStateCoefficientAction_diagonal] using hbound x

/-- The same genuine estimate in the exact normalization consumed by
the physical cap response. The short-block inverse is a fixed linear map
after u is frozen; its finite coefficient bound precedes epsilon. -/
theorem receiverInteriorEnergy_normalized_ordered_bound (hk : 0 < k)
    (strip : FullStripLift k) (q : Parameters) (hq : 0 < q.epsilon)
    (hqsg : FullSigns alpha q.u q.eta q.zeta q.epsilon) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : Parameters, ∀ hp : Positive alpha p,
      ∀ hpsg : FullSigns alpha p.u p.eta p.zeta p.epsilon,
        p.u=q.u → p.eta=q.eta → p.zeta=q.zeta →
        p.epsilon < q.epsilon → p.epsilon ≤ 1/4 → ∀ x : PlanarState k alpha,
          p.u*receiverInteriorEnergy hk strip hp hpsg (shortScaleInv p.u x) ≤
            C*p.epsilon^2*stateSq x := by
  obtain ⟨A,hA,henergy⟩ := receiverInteriorEnergy_ordered_bound hk strip q hq hqsg
  obtain ⟨B,hB,hscale⟩ := stateSq_linear_bound (shortScaleInv (k := k) (alpha := alpha) q.u)
  let D : ℝ := q.u*A*B
  refine ⟨max 1 D,le_max_left _ _,?_⟩
  intro p hp hpsg hu heta hzeta he hequarter x
  have hfirst := mul_le_mul_of_nonneg_left
    (henergy p hp hpsg hu heta hzeta he hequarter (shortScaleInv p.u x)) hp.u_pos.le
  have hs : stateSq (shortScaleInv p.u x) ≤ B*stateSq x := by
    rw [hu]
    exact hscale x
  have hA0 : 0 ≤ A := (by norm_num : (0:ℝ) ≤ 1).trans hA
  calc
    _ ≤ (p.u*A*p.epsilon^2)*stateSq (shortScaleInv p.u x) := by
      simpa only [mul_assoc] using hfirst
    _ ≤ (p.u*A*p.epsilon^2)*(B*stateSq x) :=
      mul_le_mul_of_nonneg_left hs
        (mul_nonneg (mul_nonneg hp.u_pos.le hA0) (sq_nonneg _))
    _ = D*p.epsilon^2*stateSq x := by rw [hu]; dsimp [D]; ring
    _ ≤ max 1 D*p.epsilon^2*stateSq x :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) (stateSq_nonneg _)

end RitzPk.Completion.Planar
