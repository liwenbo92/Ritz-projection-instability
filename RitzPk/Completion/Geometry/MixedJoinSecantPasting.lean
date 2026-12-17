import RitzPk.Completion.Geometry.MixedJoinClosedCoverPasting

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.MixedJoin
open Set Filter
open scoped Topology

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- If the derivative kills all actual carrier chords, the restricted
function has zero within derivative. There is no assertion that the
carrier has interior or that its within derivative is unique. -/
theorem hasFDerivWithinAt_zero_of_annihilates_chords
    {S : Set X} {f : X → Z} {A : X →L[ℝ] Z} {x : X}
    (hf : HasFDerivAt f A x)
    (hA : ∀ y ∈ S, A (y-x)=0) :
    HasFDerivWithinAt f (0 : X →L[ℝ] Z) S x := by
  apply HasFDerivWithinAt.of_isLittleO
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  filter_upwards [hf.hasFDerivWithinAt.isLittleO.def hε,
    self_mem_nhdsWithin] with y hy hyS
  simpa only [hA y hyS,ContinuousLinearMap.zero_apply,sub_zero] using hy

/-- Zero first-order variation is invariant under a Lipschitz
pullback on the actual carrier. The explicit value identity keeps the
ambient representatives and the original inverse visible. -/
theorem hasFDerivWithinAt_zero_of_lipschitz_pullback
    {S : Set X} {T : Set Y} {f : X → Z} {g : Y → Z} {φ : Y → X}
    {x : X} {y : Y} (hy : y ∈ T)
    (hφ : ContinuousWithinAt φ T y) (hφx : φ y=x)
    (hmap : MapsTo φ T S) (hvalue : ∀ z ∈ T, g z=f (φ z))
    (hf : HasFDerivWithinAt f (0 : X →L[ℝ] Z) S x)
    {C : ℝ} (hC : 0<C)
    (hLip : ∀ z ∈ T, ‖φ z-x‖≤C*‖z-y‖) :
    HasFDerivWithinAt g (0 : Y →L[ℝ] Z) T y := by
  have hφS : Tendsto φ (𝓝[T] y) (𝓝[S] x) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [hφx] using hφ.tendsto
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact hmap hz
  have hyvalue : g y=f x := (hvalue y hy).trans (congrArg f hφx)
  apply HasFDerivWithinAt.of_isLittleO
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have hεC : 0<ε/C := div_pos hε hC
  filter_upwards [hφS.eventually (hf.isLittleO.def hεC),
    self_mem_nhdsWithin] with z hz hzT
  simp only [ContinuousLinearMap.zero_apply,sub_zero] at hz ⊢
  rw [hvalue z hzT,hyvalue]
  calc
    ‖f (φ z)-f x‖ ≤ (ε/C)*‖φ z-x‖ := hz
    _ ≤ (ε/C)*(C*‖z-y‖) :=
      mul_le_mul_of_nonneg_left (hLip z hzT) hεC.le
    _ = ε*‖z-y‖ := by rw [← mul_assoc,div_mul_cancel₀ _ hC.ne']

end RitzPk.Completion.Geometry.MixedJoin
