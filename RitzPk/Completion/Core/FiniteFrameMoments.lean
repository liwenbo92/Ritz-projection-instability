import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import RitzPk.Completion.Core.PhysicalMetrics
import Mathlib.MeasureTheory.Group.Prod
import RitzPk.Interface.FiniteEvaluationBounds
import RitzPk.Certificates.FrameObservation

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped BigOperators Distributions

section CompactFamilies
variable {X Z Y : Type*} [AddCommGroup X] [Module ℝ X]
  [FiniteDimensional ℝ X] [TopologicalSpace Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Compact control of an actual finite-dimensional linear family by a
fixed positive action. The finite basis retains the entire input space. -/
theorem positiveFunctionFamily_compact_bound
    (A : RealAction X) (hA : actionPositive A) (hs : actionSymmetric A)
    (L : X →ₗ[ℝ] (Z → Y)) (hL : ∀ u, Continuous (L u))
    (K : Set Z) (hK : IsCompact K) (hKne : K.Nonempty) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u z, z ∈ K → ‖L u z‖ ≤ C*Real.sqrt (A u u) := by
  classical
  let b := Module.finBasis ℝ X
  let c := fun i => positiveFunctionalRadius A hA (b.coord i)
  let f : Z → ℝ := fun z => ∑ i, c i * ‖L (b i) z‖
  have hf : Continuous f := continuous_finset_sum _
    (fun i _ => continuous_const.mul (hL (b i)).norm)
  obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hKne hf.continuousOn
  refine ⟨max 1 (f z₀), le_max_left _ _, ?_⟩
  intro u z hz
  have hcoord (i : Fin (Module.finrank ℝ X)) :
      |b.repr u i| ≤ c i * Real.sqrt (A u u) :=
    positiveFunctional_bound A hA hs (b.coord i) u
  have he : L u z = ∑ i, b.repr u i • L (b i) z := by
    conv_lhs => rw [← b.sum_repr u]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
  rw [he]
  calc
    _ ≤ ∑ i, ‖b.repr u i • L (b i) z‖ := norm_sum_le _ _
    _ = ∑ i, |b.repr u i| * ‖L (b i) z‖ := by
      simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i, (c i * Real.sqrt (A u u)) * ‖L (b i) z‖ :=
      Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_right (hcoord i) (norm_nonneg _))
    _ = f z * Real.sqrt (A u u) := by
      dsimp [f]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ ≤ max 1 (f z₀) * Real.sqrt (A u u) :=
      mul_le_mul_of_nonneg_right ((hmax hz).trans (le_max_right _ _))
        (Real.sqrt_nonneg _)

end CompactFamilies

/-- One fixed compact set controls a finite family of actual continuous
vector fields. Empty index families cause no problem. -/
theorem finiteContinuousFamily_compact_bound
    {I Z Y : Type*} [Fintype I] [TopologicalSpace Z] [NormedAddCommGroup Y]
    (f : I → Z → Y) (hf : ∀ i, Continuous (f i))
    (K : Set Z) (hK : IsCompact K) (hKne : K.Nonempty) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i z, z ∈ K → ‖f i z‖ ≤ C := by
  classical
  let g : Z → ℝ := fun z => ∑ i, ‖f i z‖
  have hg : Continuous g := continuous_finset_sum _ (fun i _ => (hf i).norm)
  obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hKne hg.continuousOn
  refine ⟨max 1 (g z₀), le_max_left _ _, ?_⟩
  intro i z hz
  exact (Finset.single_le_sum (fun j _ => norm_nonneg (f j z))
    (Finset.mem_univ i)).trans ((hmax hz).trans (le_max_right _ _))

section PolynomialGradients
variable {d : ℕ} {ι : Type*} [Fintype ι]
variable {degree : ι → ℕ} {cells : ι → Set (E d)}

private theorem finiteFrameGradient_add {f g : E d → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x : E d) :
    gradient (f + g) x = gradient f x + gradient g x := by
  unfold gradient
  change (InnerProductSpace.toDual ℝ (E d)).symm
    (fderiv ℝ (f + g) x) = _
  rw [((hf x).hasFDerivAt.add (hg x).hasFDerivAt).fderiv, map_add]

private theorem finiteFrameGradient_smul {f : E d → ℝ}
    (hf : Differentiable ℝ f) (a : ℝ) (x : E d) :
    gradient (a • f) x = a • gradient f x := by
  unfold gradient
  change (InnerProductSpace.toDual ℝ (E d)).symm
    (fderiv ℝ (fun y => a * f y) x) = _
  rw [((hf x).hasFDerivAt.const_mul a).fderiv, map_smul]

/-- Literal cell gradient of the complete gauge field, as a linear map
into vector-valued functions. The target has no artificial sup norm. -/
def gaugeCellGradientLinear (i₀ : ι) (x₀ : E d) (i : ι) :
    fieldGauge degree cells i₀ x₀ →ₗ[ℝ] (E d → E d) where
  toFun u := gradient (u.val.val i).val
  map_add' u v := by
    funext x
    change gradient ((u.val.val i).val + (v.val.val i).val) x = _
    exact finiteFrameGradient_add
      ((totalDegree_contDiff (u.val.val i).property).differentiable (by simp))
      ((totalDegree_contDiff (v.val.val i).property).differentiable (by simp)) x
  map_smul' a u := by
    funext x
    change gradient (a • (u.val.val i).val) x = _
    exact finiteFrameGradient_smul
      ((totalDegree_contDiff (u.val.val i).property).differentiable (by simp)) a x

/-- Uniform over all actual cells of this one finite frame, and over
every full gauge field. The constant depends on that fixed frame. -/
theorem gaugeGradient_compact_bound
    (i₀ : ι) (x₀ : E d)
    [FiniteDimensional ℝ (fieldGauge degree cells i₀ x₀)]
    (A : RealAction (fieldGauge degree cells i₀ x₀))
    (hA : actionPositive A) (hs : actionSymmetric A)
    (hc : ∀ i, IsCompact (cells i)) (hne : ∀ i, (cells i).Nonempty) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u : fieldGauge degree cells i₀ x₀, ∀ i x,
      x ∈ cells i → ‖gradient (u.val.val i).val x‖ ≤ C*Real.sqrt (A u u) := by
  classical
  have hlocal (i : ι) : ∃ C : ℝ, 1 ≤ C ∧
      ∀ u : fieldGauge degree cells i₀ x₀, ∀ x, x ∈ cells i →
        ‖gradient (u.val.val i).val x‖ ≤ C*Real.sqrt (A u u) :=
    positiveFunctionFamily_compact_bound A hA hs
      (gaugeCellGradientLinear i₀ x₀ i)
      (fun u => polynomialGradient_continuous (u.val.val i).property)
      (cells i) (hc i) (hne i)
  choose C hC hbound using hlocal
  have hC0 (i : ι) : 0 ≤ C i := (by norm_num : (0 : ℝ) ≤ 1).trans (hC i)
  let B : ℝ := 1 + ∑ i, C i
  have hB : 1 ≤ B := by
    dsimp [B]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hC0 i))
  have hle (i : ι) : C i ≤ B := by
    have hi := Finset.single_le_sum (fun j _ => hC0 j) (Finset.mem_univ i)
    dsimp [B]
    linarith
  exact ⟨B, hB, fun u i x hx => (hbound i u x hx).trans
    (mul_le_mul_of_nonneg_right (hle i) (Real.sqrt_nonneg _))⟩

end PolynomialGradients

variable {d : ℕ}

theorem frameTestGradient_continuous (U : TopologicalSpace.Opens (E d))
    (φ : TestFunction U ℝ ⊤) : Continuous (gradient (φ : E d → ℝ)) := by
  have hφ : ContDiff ℝ 1 (φ : E d → ℝ) := φ.contDiff.of_le (by simp)
  exact (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp
    (hφ.continuous_fderiv (by norm_num))

namespace PhysicalMetric

/-- Actual continuous vector fields, including smooth profile gradients,
are integrable against the merely measurable physical coefficient on a
compact set contained in its true coefficient domain. -/
theorem continuousPair_integrableOn_compact
    {D : TopologicalSpace.Opens (E d)} (B : PhysicalMetric D)
    (K : Set (E d)) (hK : IsCompact K) (hKD : K ⊆ (D : Set (E d)))
    (p q : E d → E d) (hp : Continuous p) (hq : Continuous q) :
    IntegrableOn (fun x => inner ℝ (B.field x (p x)) (q x)) K volume := by
  have hm : AEStronglyMeasurable (fun x => B.field x (p x)) (volume.restrict K) := by
    have happly : Continuous (fun z : (E d →L[ℝ] E d) × E d => z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    exact happly.comp_aestronglyMeasurable
      (B.measurable.aestronglyMeasurable.prodMk hp.aestronglyMeasurable)
  have hi : AEStronglyMeasurable
      (fun x => inner ℝ (B.field x (p x)) (q x)) (volume.restrict K) := by
    have hinner : Continuous (fun z : E d × E d => inner ℝ z.1 z.2) :=
      continuous_fst.inner continuous_snd
    exact hinner.comp_aestronglyMeasurable (hm.prodMk hq.aestronglyMeasurable)
  have hdom : IntegrableOn (fun x => (B.upper*‖p x‖)*‖q x‖) K volume :=
    ((continuous_const.mul hp.norm).mul hq.norm).continuousOn.integrableOn_compact hK
  apply hdom.mono' hi
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hKD B.bounded] with x hx
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hx (p x)) (norm_nonneg _))

end PhysicalMetric

/-- The error is the actual continuous-linear-map operator error; its
normalization is not replaced by a scalar quadratic-form proxy. -/
theorem matrixPair_error_bound (A : E d →L[ℝ] E d) (u v : E d) :
    |inner ℝ (A u) v - inner ℝ u v| ≤
      ‖A-ContinuousLinearMap.id ℝ (E d)‖*‖u‖*‖v‖ := by
  rw [← inner_sub_left]
  have he : A u-u = (A-ContinuousLinearMap.id ℝ (E d)) u := rfl
  rw [he]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right
      ((A-ContinuousLinearMap.id ℝ (E d)).le_opNorm u) (norm_nonneg _))

/-- Restrict the L1 budget only to a genuine measurable subset of its
given domain. In the cell application this subset is the open interior,
so no coefficient information is silently assumed on the boundary. -/
theorem matrixPair_error_integral_bound
    (A : E d → E d →L[ℝ] E d) (U V : Set (E d))
    (hU : MeasurableSet U) (hUV : U ⊆ V)
    (p q : E d → E d) (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hp : ∀ x ∈ U, ‖p x‖ ≤ P) (hq : ∀ x ∈ U, ‖q x‖ ≤ Q)
    (hi : IntegrableOn (fun x => inner ℝ (A x (p x)) (q x) - inner ℝ (p x) (q x)) U volume)
    (he : IntegrableOn (fun x => ‖A x-ContinuousLinearMap.id ℝ (E d)‖) V volume) :
    |∫ x in U, inner ℝ (A x (p x)) (q x) - inner ℝ (p x) (q x)| ≤
      (P*Q)*(∫ x in V, ‖A x-ContinuousLinearMap.id ℝ (E d)‖) := by
  let e : E d → ℝ := fun x => ‖A x-ContinuousLinearMap.id ℝ (E d)‖
  have hloc : IntegrableOn e U volume := he.mono_set hUV
  have hmajor : ∀ᵐ x ∂volume.restrict U,
      ‖inner ℝ (A x (p x)) (q x) - inner ℝ (p x) (q x)‖ ≤ (P*Q)*e x := by
    filter_upwards [ae_restrict_mem hU] with x hx
    rw [Real.norm_eq_abs]
    calc
      _ ≤ e x*‖p x‖*‖q x‖ := matrixPair_error_bound (A x) (p x) (q x)
      _ ≤ (e x*P)*Q := mul_le_mul
        (mul_le_mul_of_nonneg_left (hp x hx) (norm_nonneg _))
        (hq x hx) (norm_nonneg _) (mul_nonneg (norm_nonneg _) hP)
      _ = _ := by ring
  have hmono : (∫ x in U, e x) ≤ ∫ x in V, e x :=
    integral_mono_measure (Measure.restrict_mono_set volume hUV)
      (Eventually.of_forall (fun x => norm_nonneg _)) he
  calc
    _ ≤ ∫ x in U,
        ‖inner ℝ (A x (p x)) (q x) - inner ℝ (p x) (q x)‖ := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := volume.restrict U)
          (fun x => inner ℝ (A x (p x)) (q x) - inner ℝ (p x) (q x)))
    _ ≤ ∫ x in U, (P*Q)*e x := integral_mono_ae hi.norm (hloc.const_mul (P*Q)) hmajor
    _ = (P*Q)*(∫ x in U, e x) := integral_const_mul _ _
    _ ≤ (P*Q)*(∫ x in V, e x) :=
      mul_le_mul_of_nonneg_left hmono (mul_nonneg hP hQ)

end RitzPk.Completion
