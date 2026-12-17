import V09Audit.BandPerturb
import RitzPk.Completion.Planar.ReceiverCondensation

/-! Uniform control of the eight-cell receiver at a fixed geometry.
The child load may be singular. Only the bare exterior-zero energy is
used for coercivity, independently of the parameter in the compact set. -/

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry RitzPk.BandPerturb

private theorem kernel_observation {H X Z : Type*}
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : RealAction H) (R : H →ₗ[ℝ] X) (hs : actionSymmetric B)
    (hb : kernelPositive B R) (T : H →ₗ[ℝ] Z) {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : H, R U = 0 → ∀ r : ℝ, 0 ≤ r → B U U ≤ M*r^2 →
      ‖T U‖ ≤ C*r := by
  letI := auxGroup (LinearMap.ker R)
  letI := auxSpace (LinearMap.ker R)
  let W := (LinearMap.ker R).subtype.comp (LinearMap.snd ℝ ℝ (LinearMap.ker R))
  obtain ⟨a, ha, H₀⟩ := compact_coercive (isCompact_singleton (x := (0:ℝ)))
    (fun _ => pullAction B W) (fun _ _ => pullAction_symm _ hs W)
    (fun _ _ => hb) (fun _ => continuousOn_const)
  let D := (T.comp (LinearMap.ker R).subtype).toContinuousLinearMap
  refine ⟨‖D‖ * Real.sqrt (M/a), by positivity, fun U hU r hr h => ?_⟩
  let w : LinearMap.ker R := ⟨U, hU⟩
  have h₀ : a * ‖w‖^2 ≤ B U U := H₀ 0 (mem_singleton _) w
  have h₁ : ‖w‖ ≤ Real.sqrt (M/a) * r := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div]
    exact (le_div_iff₀ ha).mpr ((mul_comm _ _).le.trans (h₀.trans h))
  rw [mul_assoc]
  exact (D.le_opNorm w).trans (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))

private theorem linearBound {Y Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (F : Y →ₗ[ℝ] Z) :
    ∃ C : ℝ, ∀ y : Y, ‖F y‖ ≤ C * ‖y‖ :=
  ⟨‖F.toContinuousLinearMap‖, F.toContinuousLinearMap.le_opNorm⟩

/-- For any linear choice of matched representative, the same compact-set
constant works for both the full inner trace and the condensed energy. -/
theorem receiverUniform {k : ℕ} {alpha : ℝ} {p : Parameters} {P Y : Type*}
    [TopologicalSpace P] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {K : Set P} (hk : 0 < k) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (hK : IsCompact K) (S : P → RealAction (PlanarState k alpha))
    (hs : ∀ s ∈ K, actionSymmetric (S s)) (hp : ∀ s ∈ K, actionPSD (S s))
    (hc : ∀ x, ContinuousOn (fun s => S s x x) K)
    (L : Y →ₗ[ℝ] ReceiverFields k alpha p) :
    letI := auxGroup (PlanarState k alpha)
    letI := auxSpace (PlanarState k alpha)
    ∃ C : ℝ, 0 < C ∧ ∀ s, ∀ h : s ∈ K, ∀ y : Y,
      ‖receiverInnerState hk hsg (receiverFibreProjection hk hsg (S s) (hp s h) (L y))‖ ≤ C*‖y‖ ∧
      0 ≤ receiverCondensedAction hk hsg (S s) (hp s h) (L y) (L y) ∧
      receiverCondensedAction hk hsg (S s) (hp s h) (L y) (L y) ≤ C*‖y‖^2 := by
  letI := auxGroup (PlanarState k alpha)
  letI := auxSpace (PlanarState k alpha)
  let T := receiverInnerState hk hsg
  let A := fun s => receiverLoadedAction hk hsg (S s)
  obtain ⟨M,hM,hbound⟩ := compact_bound hK (fun s => pullAction (A s) L)
    (fun s h => pullAction_symm _ (receiverLoadedAction_symmetric hk hsg _ (hs s h)) L)
    (fun y => (continuousOn_const (c := matchedEnergy (L y) (L y))).add (hc (T (L y))))
  obtain ⟨D,hD,hker⟩ := kernel_observation
    (matchedEnergyAction (degree := fun _ : Fin 8 => k) (receiverCell_compact hsg))
    (receiverExteriorTrace k alpha p) (matchedEnergyAction_symm _)
    (receiverBare_kernel_positive hsg) T hM
  obtain ⟨C,hC⟩ := linearBound (T.comp L)
  refine ⟨max M (C + D), hM.trans_le (le_max_left _ _), fun s h y => ?_⟩
  let U := L y
  let V := receiverFibreProjection hk hsg (S s) (hp s h) U
  let W := U - V
  have hW : receiverExteriorTrace k alpha p W = 0 := by
    unfold W V
    rw [map_sub (receiverExteriorTrace k alpha p) U _,receiverFibreProjection_trace,sub_self]
  have hU : A s U U ≤ M * ‖y‖^2 := by
    rw [sq, ← mul_assoc]
    exact (le_abs_self _).trans (hbound s h y y)
  have hV : 0 ≤ A s V V := receiverLoadedAction_nonnegative hk hsg _ (hp s h) V
  have hgap : A s U U = A s V V + A s W W :=
    receiverCondensedAction_pythagoras hk hsg _ (hs s h) (hp s h) U U rfl
  have hW' : matchedEnergy W W ≤ M * ‖y‖^2 :=
    calc
      _ ≤ A s W W := le_add_of_nonneg_right (hp s h (T W))
      _ ≤ A s U U := hgap.symm ▸ le_add_of_nonneg_left hV
      _ ≤ _ := hU
  refine ⟨?_,hV,?_⟩
  · change ‖T V‖ ≤ _
    calc
      _ = ‖T U - T W‖ := by rw [← map_sub T U W, show U - W = V from sub_sub_cancel U V]
      _ ≤ ‖T U‖ + ‖T W‖ := norm_sub_le _ _
      _ ≤ C * ‖y‖ + D * ‖y‖ := add_le_add (hC y) (hker W hW _ (norm_nonneg _) hW')
      _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · have h₀ : A s V V ≤ A s U U := by
      rw [hgap]
      exact le_add_of_nonneg_right (receiverLoadedAction_nonnegative hk hsg _ (hp s h) W)
    exact (h₀.trans hU).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))

end RitzPk.Completion.Planar
