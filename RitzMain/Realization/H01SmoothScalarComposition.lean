import RitzMain.Realization.BoundedMultiplierL2
import RitzMain.Realization.SmoothScalarSaturation
import RitzMain.Analysis.H01DomainNorms

/-! A smooth normal contraction acts on the actual H₀¹ test closure. -/

set_option autoImplicit false
noncomputable section

namespace RitzMain.Analysis.Sobolev
open MeasureTheory Set Filter
open scoped Distributions ContDiff ENNReal Topology

variable {d : ℕ}

def H01_test (Ω : TopologicalSpace.Opens (E d)) (φ : TestFunction Ω ℝ ⊤) : H01 Ω :=
  ⟨testPairLinear Ω φ, testPairLinear_mem_H01 Ω φ⟩

def smoothScalarTest (Ω : TopologicalSpace.Opens (E d)) (S : ℝ → ℝ)
    (hS : ContDiff ℝ ∞ S) (h0 : S 0 = 0) (φ : TestFunction Ω ℝ ⊤) :
    TestFunction Ω ℝ ⊤ :=
  ⟨S ∘ φ, hS.comp φ.contDiff, φ.hasCompactSupport.comp_left h0,
    (tsupport_comp_subset h0 φ).trans φ.tsupport_subset⟩

theorem smoothScalarTest_apply (Ω : TopologicalSpace.Opens (E d)) (S : ℝ → ℝ)
    (hS : ContDiff ℝ ∞ S) (h0 : S 0 = 0) (φ : TestFunction Ω ℝ ⊤) (x : E d) :
    smoothScalarTest Ω S hS h0 φ x = S (φ x) := rfl

theorem gradient_smoothScalarTest (Ω : TopologicalSpace.Opens (E d)) (S : ℝ → ℝ)
    (hS : ContDiff ℝ ∞ S) (h0 : S 0 = 0) (φ : TestFunction Ω ℝ ⊤) (x : E d) :
    gradient (smoothScalarTest Ω S hS h0 φ) x = deriv S (φ x) • gradient φ x := by
  have hD := ((hS.differentiable (by simp)) (φ x)).hasDerivAt.comp_hasFDerivAt x
    ((φ.contDiff.differentiable (by simp)) x).hasFDerivAt
  have hG : HasGradientAt (smoothScalarTest Ω S hS h0 φ)
      (deriv S (φ x) • gradient φ x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul, toDual_gradient]
    exact hD
  exact hG.gradient

theorem H01_test_tendsto_of_pair
    (Ω : TopologicalSpace.Opens (E d)) (φ : ℕ → TestFunction Ω ℝ ⊤) (u : H01 Ω)
    (h : Tendsto (fun n => testPairLinear Ω (φ n)) atTop (𝓝 (u : GraphL2 d))) :
    Tendsto (fun n => H01_test Ω (φ n)) atTop (𝓝 u) :=
  tendsto_subtype_rng.mpr h

theorem exists_H01_smooth_scalar_comp
    (Ω : TopologicalSpace.Opens (E d)) (u : H01 Ω) (S : ℝ → ℝ)
    (hS : ContDiff ℝ ∞ S) (h0 : S 0 = 0) (hLip : LipschitzWith 1 S)
    (hD : ∀ x, 0 ≤ deriv S x ∧ deriv S x ≤ 1) :
    ∃ w : H01 Ω,
      (H01_value Ω w =ᵐ[volume] (S ∘ H01_value Ω u)) ∧
      (H01_gradient Ω w =ᵐ[volume]
        (fun x => deriv S (H01_value Ω u x) • H01_gradient Ω u x)) ∧
      ‖H01_gradient Ω w‖ ≤ ‖H01_gradient Ω u‖ ∧
      ∃ φ : ℕ → TestFunction Ω ℝ ⊤,
        Tendsto (fun n => H01_test Ω (φ n)) atTop (𝓝 u) ∧
        Tendsto (fun n => H01_test Ω (smoothScalarTest Ω S hS h0 (φ n))) atTop (𝓝 w) := by
  let μ : Measure (E d) := volume
  let f : E d → ℝ := H01_value Ω u
  let g : E d → E d := H01_gradient Ω u
  obtain ⟨φ₀, hφ₀⟩ := (mem_H01_iff_test_sequence Ω (u : GraphL2 d)).mp u.property
  have ht₀ : Tendsto (fun n => (testPairLinear Ω (φ₀ n)).1) atTop (𝓝 (u : GraphL2 d).1) :=
    (continuous_fst.tendsto _).comp hφ₀
  obtain ⟨l, hl, hAE₀⟩ := (tendstoInMeasure_of_tendsto_Lp ht₀).exists_seq_tendsto_ae
  let φ (n : ℕ) := φ₀ (l n)
  have ht : Tendsto (fun n => testPairLinear Ω (φ n)) atTop (𝓝 (u : GraphL2 d)) :=
    hφ₀.comp hl.tendsto_atTop
  have hAE : ∀ᵐ x ∂μ, Tendsto (fun n => φ n x) atTop (𝓝 (f x)) := by
    have he : ∀ᵐ x ∂μ, ∀ n, (testPairLinear Ω (φ n)).1 x = φ n x :=
      ae_all_iff.mpr (fun n => testPairLinear_value_ae Ω (φ n))
    filter_upwards [hAE₀, he] with x hx hxe
    exact hx.congr hxe
  have hflim : Tendsto (fun n => eLpNorm ((φ n : E d → ℝ) - f) 2 μ) atTop (𝓝 0) := by
    refine (tendsto_congr fun n => ?_).mp
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp ((continuous_fst.tendsto _).comp ht))
    exact eLpNorm_congr_ae ((testPairLinear_value_ae Ω (φ n)).sub EventuallyEq.rfl)
  have hglim : Tendsto (fun n => eLpNorm (gradient (φ n) - g) 2 μ) atTop (𝓝 0) := by
    refine (tendsto_congr fun n => ?_).mp
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp ((continuous_snd.tendsto _).comp ht))
    exact eLpNorm_congr_ae ((testPairLinear_gradient_ae Ω (φ n)).sub EventuallyEq.rfl)
  have hLip' (a b : ℝ) : ‖S a - S b‖ ≤ ‖a - b‖ := by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hLip.dist_le_mul a b
  let F : E d → ℝ := S ∘ f
  let G : E d → E d := fun x => deriv S (f x) • g x
  have hDf : Continuous (deriv S) := hS.continuous_deriv (by simp)
  have hf : MemLp f 2 μ := Lp.memLp (H01_value Ω u)
  have hg : MemLp g 2 μ := Lp.memLp (H01_gradient Ω u)
  have hF : MemLp F 2 μ := hf.of_le (hS.continuous.comp_aestronglyMeasurable hf.1) <|
    Eventually.of_forall (fun x => by simpa only [F, Function.comp_apply, h0, sub_zero] using hLip' (f x) 0)
  have hGpoint (x : E d) : ‖G x‖ ≤ ‖g x‖ := by
    rw [show G x = deriv S (f x) • g x from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (hD (f x)).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hD (f x)).2
  have hG : MemLp G 2 μ := hg.of_le
    ((hDf.comp_aestronglyMeasurable hf.1).smul hg.1) (Eventually.of_forall hGpoint)
  let ψ (n : ℕ) := smoothScalarTest Ω S hS h0 (φ n)
  have htF : Tendsto (fun n => eLpNorm ((ψ n : E d → ℝ) - F) 2 μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hflim (fun _ => bot_le)
    intro n
    exact eLpNorm_mono_ae (Eventually.of_forall (fun x => hLip' (φ n x) (f x)))
  have htG : Tendsto (fun n => eLpNorm (gradient (ψ n) - G) 2 μ) atTop (𝓝 0) := by
    have h := eLpNorm_two_smul_sub_tendsto (μ := μ)
      (fun n x => deriv S (φ n x)) (fun x => deriv S (f x))
      (fun n => gradient (φ n)) g hg
      (fun n => (hDf.comp (φ n).continuous).aestronglyMeasurable)
      (hDf.comp_aestronglyMeasurable hf.1) (fun n => (test_memLp_gradient Ω (φ n)).1)
      (fun n => Eventually.of_forall (fun x => by
        have ha := hD (φ n x)
        have hb := hD (f x)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha.1, abs_le]
        exact ⟨ha.2, by constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]⟩))
      (hAE.mono (fun x hx => (hDf.tendsto (f x)).comp hx)) hglim
    refine (tendsto_congr fun n => ?_).mp h
    apply congrArg (fun v : E d → E d => eLpNorm v 2 μ)
    funext x
    change deriv S (φ n x) • gradient (φ n) x - G x = gradient (ψ n) x - G x
    exact congrArg (fun y : E d => y - G x) (gradient_smoothScalarTest Ω S hS h0 (φ n) x).symm
  let q : GraphL2 d := (hF.toLp F, hG.toLp G)
  have htq : Tendsto (fun n => testPairLinear Ω (ψ n)) atTop (𝓝 q) :=
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => (ψ n : E d → ℝ))
      (fun n => test_memLp_value Ω (ψ n)) F hF).mpr htF).prodMk_nhds
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => gradient (ψ n))
        (fun n => test_memLp_gradient Ω (ψ n)) G hG).mpr htG)
  let w : H01 Ω := ⟨q, (mem_H01_iff_test_sequence Ω q).mpr ⟨ψ, htq⟩⟩
  refine ⟨w, hF.coeFn_toLp, hG.coeFn_toLp, ?_, φ,
    H01_test_tendsto_of_pair Ω φ u ht, H01_test_tendsto_of_pair Ω ψ w htq⟩
  change ‖hG.toLp G‖ ≤ ‖H01_gradient Ω u‖
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_ae (Eventually.of_forall hGpoint))

theorem exists_H01_bounded_test_sequence
    (Ω : TopologicalSpace.Opens (E d)) (u : H01 Ω) {M δ : ℝ}
    (hM : 0 ≤ M) (hδ : 0 < δ)
    (hu : ∀ᵐ x ∂(volume : Measure (E d)), |H01_value Ω u x| ≤ M) :
    ∃ ψ : ℕ → TestFunction Ω ℝ ⊤,
      Tendsto (fun n => H01_test Ω (ψ n)) atTop (𝓝 u) ∧
      ∀ n x, |ψ n x| ≤ M + δ := by
  obtain ⟨S, hS, hLip, h0, hbound, hid, hD⟩ := exists_smooth_scalar_saturation hM hδ
  obtain ⟨w, hw, -, -, φ, -, hφ⟩ := exists_H01_smooth_scalar_comp Ω u S hS h0 hLip hD
  have hwu : w = u := by
    apply H01_value_injective Ω
    apply Lp.ext
    filter_upwards [hw, hu] with x hx hxu
    exact hx.trans (hid _ hxu).1
  refine ⟨fun n => smoothScalarTest Ω S hS h0 (φ n), hwu ▸ hφ, ?_⟩
  intro n x
  exact hbound (φ n x)

end RitzMain.Analysis.Sobolev
