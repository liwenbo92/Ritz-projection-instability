import RitzPk.Interface.SmoothFieldPairing
import RitzPk.Interface.RawTraceRestore
import RitzPk.Certificates.SmoothObservation

noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Distributions

variable {d : ℕ} {ι : Type*} [Fintype ι]
variable {degree : ι → ℕ} {cells : ι → Set (E d)}

private theorem mixed_gradient_add {f g : E d → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x : E d) :
    gradient (f+g) x = gradient f x+gradient g x := by
  unfold gradient
  rw [((hf x).hasFDerivAt.add (hg x).hasFDerivAt).fderiv,map_add]

private theorem mixed_gradient_smul {f : E d → ℝ}
    (hf : Differentiable ℝ f) (a : ℝ) (x : E d) :
    gradient (a • f) x = a • gradient f x := by
  unfold gradient
  change (InnerProductSpace.toDual ℝ (E d)).symm
    (fderiv ℝ (fun y => a*f y) x) = _
  rw [((hf x).hasFDerivAt.const_mul a).fderiv,map_smul]

private theorem mixed_test_gradient_continuous (U : TopologicalSpace.Opens (E d))
    (φ : TestFunction U ℝ ⊤) : Continuous (gradient (φ : E d → ℝ)) := by
  have hφ : ContDiff ℝ 1 (φ : E d → ℝ) := φ.contDiff.of_le (by simp)
  exact (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp
    (hφ.continuous_fderiv (by norm_num))

theorem smoothMatchedPair_integrable (U : TopologicalSpace.Opens (E d))
    (φ : TestFunction U ℝ ⊤) (hc : ∀ i, IsCompact (cells i))
    (p : matchedLocalPk degree cells) (i : ι) :
    IntegrableOn (fun x => inner ℝ (gradient (φ : E d → ℝ) x)
      (gradient (p.val i).val x)) (cells i) :=
  ((mixed_test_gradient_continuous U φ).inner
    (polynomialGradient_continuous (p.val i).property)).continuousOn.integrableOn_compact (hc i)

/-- For one actual smooth test, the functional on every matched field. -/
def smoothMatchedFieldLinear (U : TopologicalSpace.Opens (E d))
    (φ : TestFunction U ℝ ⊤) (hc : ∀ i, IsCompact (cells i)) :
    matchedLocalPk degree cells →ₗ[ℝ] ℝ where
  toFun := smoothMatchedPair (φ : E d → ℝ)
  map_add' p q := by
    unfold smoothMatchedPair
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    change (∫ x in cells i, inner ℝ (gradient (φ : E d → ℝ) x)
      (gradient ((p.val i).val+(q.val i).val) x)) = _
    simp_rw [mixed_gradient_add
      ((totalDegree_contDiff (p.val i).property).differentiable (by simp))
      ((totalDegree_contDiff (q.val i).property).differentiable (by simp)),inner_add_right]
    exact integral_add (smoothMatchedPair_integrable U φ hc p i)
      (smoothMatchedPair_integrable U φ hc q i)
  map_smul' a p := by
    unfold smoothMatchedPair
    rw [RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    change (∫ x in cells i, inner ℝ (gradient (φ : E d → ℝ) x)
      (gradient (a • (p.val i).val) x)) = _
    simp_rw [mixed_gradient_smul
      ((totalDegree_contDiff (p.val i).property).differentiable (by simp)),
      real_inner_smul_right,integral_const_mul]

/-- For one full field, the functional on all smooth compact tests.
Linearity is in the actual test function, with no discrete-test premise. -/
def smoothMatchedTestLinear (U : TopologicalSpace.Opens (E d))
    (hc : ∀ i, IsCompact (cells i)) (p : matchedLocalPk degree cells) :
    TestFunction U ℝ ⊤ →ₗ[ℝ] ℝ where
  toFun φ := smoothMatchedPair (φ : E d → ℝ) p
  map_add' φ ψ := by
    unfold smoothMatchedPair
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    change (∫ x in cells i, inner ℝ
      (gradient ((φ : E d → ℝ)+(ψ : E d → ℝ)) x) (gradient (p.val i).val x)) = _
    simp_rw [mixed_gradient_add
      (φ.contDiff.differentiable (by simp)) (ψ.contDiff.differentiable (by simp)),inner_add_left]
    exact integral_add (smoothMatchedPair_integrable U φ hc p i)
      (smoothMatchedPair_integrable U ψ hc p i)
  map_smul' a φ := by
    unfold smoothMatchedPair
    rw [RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    change (∫ x in cells i, inner ℝ (gradient (a • (φ : E d → ℝ)) x)
      (gradient (p.val i).val x)) = _
    simp_rw [mixed_gradient_smul (φ.contDiff.differentiable (by simp)),
      real_inner_smul_left,integral_const_mul]

theorem smoothMatchedPair_add_constant (φ : E d → ℝ)
    (p : matchedLocalPk degree cells) (c : ℝ) :
    smoothMatchedPair φ (p+constantMatched degree cells c) = smoothMatchedPair φ p := by
  unfold smoothMatchedPair
  apply Finset.sum_congr rfl
  intro i hi
  apply integral_congr_ae
  filter_upwards [] with x
  have hp := (totalDegree_contDiff (p.val i).property).differentiable (by simp) x
  have hg : gradient (fun y => (p.val i).val y+c) x = gradient (p.val i).val x := by
    unfold gradient
    rw [(hp.hasFDerivAt.add_const c).fderiv]
  exact congrArg (fun v => inner ℝ (gradient φ x) v) hg

namespace PhysicalFrameGeometry
variable (G : PhysicalFrameGeometry d) (g : G.TraceGeometry) (k : ℕ) (hk : 0 < k)
variable (S : (G.meshResponseFrame g k hk).FixedResponse)

/-- The actual fixed-response lift, retaining every full frame mode. -/
def stationaryFrameLinear : G.Trace g k →ₗ[ℝ] G.Fields k :=
  (G.Gauge g k).subtype.comp ((G.meshResponseFrame g k hk).lift S.S S.psd)

def frameObservation (φ : TestFunction G.parent ℝ ⊤) : G.Trace g k →ₗ[ℝ] ℝ :=
  (smoothMatchedFieldLinear G.parent φ (simplicialTopCellHull_isCompact G.frameMesh.complex)).comp
    (G.stationaryFrameLinear g k hk S)

@[simp] theorem frameObservation_apply (φ : TestFunction G.parent ℝ ⊤) (x : G.Trace g k) :
    G.frameObservation g k hk S φ x =
      smoothMatchedPair (φ : E d → ℝ)
        (((G.meshResponseFrame g k hk).lift S.S S.psd x).val) := rfl

theorem frameObservation_restore (φ : TestFunction G.parent ℝ ⊤)
    (x : G.Trace g k) (c : ℝ) :
    smoothMatchedPair (φ : E d → ℝ)
      (G.restoreFrame g k ((G.meshResponseFrame g k hk).lift S.S S.psd x) c) =
        G.frameObservation g k hk S φ x :=
  smoothMatchedPair_add_constant _ _ _

/-- Reinterpret a test in the actual frame as a test in its parent.
The support remains inside the frame, including at internal mesh facets. -/
def frameTestInParent (φ : TestFunction G.frame ℝ ⊤) : TestFunction G.parent ℝ ⊤ :=
  ⟨φ,φ.contDiff,φ.hasCompactSupport,φ.tsupport_subset.trans (by
    rw [G.frameEq]
    exact diff_subset)⟩

def frameTestPairLinear (x y : G.Trace g k) :
    TestFunction G.frame ℝ ⊤ →ₗ[ℝ] (ℝ × ℝ) :=
  (smoothMatchedTestLinear G.frame (simplicialTopCellHull_isCompact G.frameMesh.complex)
    (G.stationaryFrameLinear g k hk S x)).prod
  (smoothMatchedTestLinear G.frame (simplicialTopCellHull_isCompact G.frameMesh.complex)
    (G.stationaryFrameLinear g k hk S y))

/-- Positivity conversion for the actual full frame functional. The
input is a particular nonzero observation, not a presumed nonnegative
detector or an assumed Ritz lower bound. Producing that observation for
an expanding root remains the harmonic-transmission gate. -/
theorem normalized_frame_detector_of_observation (x y : G.Trace g k)
    (φ : TestFunction G.frame ℝ ⊤)
    (hφ : G.frameTestPairLinear g k hk S x y φ ≠ 0) :
    ∃ ψ : TestFunction G.parent ℝ ⊤,
      tsupport (ψ : E d → ℝ) ⊆ (G.frame : Set (E d)) ∧
      (∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1) ∧ (∃ z, ψ z = 1) ∧
      0 < (G.frameObservation g k hk S ψ x)^2+(G.frameObservation g k hk S ψ y)^2 := by
  obtain ⟨χ,hχ,hmax,hnz⟩ := exists_unit_nonnegative_smooth_detector G.frame
    (G.frameTestPairLinear g k hk S x y) φ hφ
  refine ⟨G.frameTestInParent χ,χ.tsupport_subset,hχ,hmax,?_⟩
  have hnot : G.frameObservation g k hk S (G.frameTestInParent χ) x ≠ 0 ∨
      G.frameObservation g k hk S (G.frameTestInParent χ) y ≠ 0 := by
    by_contra h
    push_neg at h
    apply hnz
    exact Prod.ext h.1 h.2
  rcases hnot with hx | hy
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)

end PhysicalFrameGeometry
end RitzPk
