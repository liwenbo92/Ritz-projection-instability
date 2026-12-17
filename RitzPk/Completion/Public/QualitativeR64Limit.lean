import RitzPk.Completion.Public.QualitativeR64Jets
import RitzPk.Completion.Public.PolynomialTransportLimit
import RitzPk.Completion.Public.StagewiseLinks

/-!
# Strong H¹ convergence of chart lifts without a small uniform secant

Pull the smooth test back first, along the forward map whose derivative
converges almost everywhere at fixed original points. Push the small
error through the bounded physical operator only after integration.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.QualitativeFlow
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.FaithfulLift
open Set Metric Filter MeasureTheory
open scoped Classical Topology Distributions NNReal ENNReal

variable {d : ℕ} {Ω B D : TopologicalSpace.Opens (E d)} {K : ℝ≥0}

private theorem compact_gradient_limit (S : Set (E d)) (hs : IsCompact S)
    (w : ℕ → E d → ℝ) {L : ℝ≥0} (hl : ∀ j, LipschitzWith L (w j))
    (hstay : ∀ᶠ j in atTop, tsupport (w j) ⊆ S)
    (hjet : ∀ᵐ x ∂volume, x ∈ S →
      Tendsto (fun j => fderiv ℝ (w j) x) atTop (𝓝 0)) :
    Tendsto (fun j => Host.physicalL2Size (gradient (w j))) atTop (𝓝 0) := by
  -- The constant majorant is integrable on the fixed compact set.
  letI : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hs.measure_lt_top⟩
  have hm (j : ℕ) : AEStronglyMeasurable
      (fun x => ‖gradient (w j) x‖^2) (volume.restrict S) :=
    ((Host.gradient_measurable (w j)).norm.pow_const 2).aestronglyMeasurable
  have hb (j : ℕ) : ∀ᵐ x ∂volume.restrict S, ‖‖gradient (w j) x‖^2‖ ≤ (L : ℝ)^2 := by
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (Host.gradient_lipschitz_bound (hl j) x) 2
  have ht : ∀ᵐ x ∂volume.restrict S,
      Tendsto (fun j => ‖gradient (w j) x‖^2) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [ae_restrict_of_ae hjet,ae_restrict_mem hs.measurableSet] with x hx hS
    simpa only [gradient,LinearIsometryEquiv.norm_map,norm_zero,
      zero_pow (by decide : 2 ≠ 0)] using (hx hS).norm.pow 2
  have hi : Tendsto (fun j => ∫ x in S, ‖gradient (w j) x‖^2) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun _ : E d => (L : ℝ)^2)
      hm (integrable_const _) hb ht
  have hu : Tendsto (fun j => ∫ x : E d, ‖gradient (w j) x‖^2) atTop (𝓝 0) := by
    apply hi.congr'
    filter_upwards [hstay] with j hj
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : fderiv ℝ (w j) x = 0 := fderiv_of_notMem_tsupport ℝ (fun h => hx (hj h))
    simp [gradient,hz]
  simpa only [Host.physicalL2Size,Real.sqrt_zero,Function.comp_def] using
    (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hu

private theorem test_derivatives (e : ℕ → E d ≃ₜ E d) (hl : ∀ j, LipschitzWith K (e j))
    (φ : TestFunction Ω ℝ ⊤) (ht : ∀ x, Tendsto (fun j => e j x) atTop (𝓝 x))
    (he : ∀ᵐ x ∂volume, x ∈ (Ω : Set (E d)) →
      Tendsto (fun j => fderiv ℝ (e j) x) atTop (𝓝 (ContinuousLinearMap.id ℝ (E d)))) :
    ∀ᵐ x ∂volume, x ∈ (Ω : Set (E d)) →
      Tendsto (fun j => fderiv ℝ (fun y => φ y - φ (e j y)) x) atTop (𝓝 0) := by
  let g : E d → ℝ := φ
  have hd : ∀ᵐ x ∂volume, ∀ j, DifferentiableAt ℝ (e j) x :=
    ae_all_iff.mpr fun j => (hl j).ae_differentiableAt (μ := volume)
  have hφ : Differentiable ℝ g := φ.contDiff.differentiable (by simp)
  have hc : Continuous (fderiv ℝ g) := φ.contDiff.continuous_fderiv (by simp)
  filter_upwards [he,hd] with x hx hdx hxΩ
  have hv : Tendsto (fun j => fderiv ℝ g (e j x)) atTop (𝓝 (fderiv ℝ g x)) :=
    (hc.tendsto x).comp (ht x)
  have hcomp : Continuous (fun p : (E d →L[ℝ] ℝ) × (E d →L[ℝ] E d) => p.1.comp p.2) :=
    continuous_fst.clm_comp continuous_snd
  have hu : Tendsto (fun j => (fderiv ℝ g (e j x)).comp (fderiv ℝ (e j) x))
      atTop (𝓝 (fderiv ℝ g x)) := by
    have h : Tendsto (fun j => (fderiv ℝ g (e j x)).comp (fderiv ℝ (e j) x))
        atTop (𝓝 ((fderiv ℝ g x).comp (ContinuousLinearMap.id ℝ (E d)))) :=
      (hcomp.tendsto (fderiv ℝ g x, ContinuousLinearMap.id ℝ (E d))).comp
        (hv.prodMk_nhds (hx hxΩ))
    have hid : (fderiv ℝ g x).comp (ContinuousLinearMap.id ℝ (E d)) = fderiv ℝ g x := by
      ext v
      rfl
    rwa [hid] at h
  have hh : Tendsto (fun j => fderiv ℝ g x -
      (fderiv ℝ g (e j x)).comp (fderiv ℝ (e j) x)) atTop (𝓝 0) := by
    have h₀ : Tendsto (fun _ : ℕ => fderiv ℝ g x) atTop (𝓝 (fderiv ℝ g x)) :=
      tendsto_const_nhds
    simpa only [sub_self] using h₀.sub hu
  refine hh.congr' (Eventually.of_forall ?_)
  intro j
  exact ((hφ x).hasFDerivAt.sub
    ((hφ (e j x)).hasFDerivAt.comp x (hdx j).hasFDerivAt)).fderiv.symm

/-- The H¹ error on the moving domain is a push of a compact error on
the original domain. The second term in the ambient difference is the
literal inclusion of the original test. -/
private theorem test_rewrite {M : MappedMesh Ω} {N : MappedMesh D}
    (A : PolynomialStagewise.Link M N) (hΩ : Ω ≤ B) (hD : D ≤ B)
    (k : ℕ) (φ : TestFunction Ω ℝ ⊤)
    {w : E d → ℝ} (hw : ∀ x, w x = φ x - φ (A.e x)) {L : ℝ≥0}
    (hl : LipschitzWith L w) (hc : HasCompactSupport w) (hs : tsupport w ⊆ (Ω : Set (E d))) :
    H01_inclusion hD ((A.transport k).map (H01_test Ω φ)) - H01_inclusion hΩ (H01_test Ω φ) =
      H01_inclusion hD ((A.transport k).map (Host.compactSourceH01 hl hc Ω hs)) := by
  apply H01_value_injective B
  rw [map_sub,H01_inclusion_value,H01_inclusion_value,H01_inclusion_value]
  apply Lp.ext
  have hv : H01_value Ω (Host.compactSourceH01 hl hc Ω hs) =ᵐ[volume] w :=
    MemLp.coeFn_toLp (hl.continuous.memLp_of_hasCompactSupport hc)
  have ht : H01_value Ω (H01_test Ω φ) =ᵐ[volume] (φ : E d → ℝ) :=
    testPairLinear_value_ae Ω φ
  refine EventuallyEq.trans (Lp.coeFn_sub _ _) ?_
  filter_upwards [(A.transport k).representation (H01_test Ω φ),
    (A.transport k).representation (Host.compactSourceH01 hl hc Ω hs),
    ae_symm A.e A.lip ht,ht,ae_symm A.e A.lip hv] with y h₁ h₂ h₃ hsrc h₅
  have hφ : H01_value D ((A.transport k).map (H01_test Ω φ)) y = φ (A.e.symm y) :=
    h₁.trans h₃
  have hval : H01_value D ((A.transport k).map (Host.compactSourceH01 hl hc Ω hs)) y =
      w (A.e.symm y) := h₂.trans h₅
  change H01_value D ((A.transport k).map (H01_test Ω φ)) y -
    H01_value Ω (H01_test Ω φ) y =
    H01_value D ((A.transport k).map (Host.compactSourceH01 hl hc Ω hs)) y
  rw [hφ,hsrc,hval,hw,A.e.apply_symm_apply]

section
variable {U : ℕ → MappedMesh Ω} {V : ℕ → TopologicalSpace.Opens (E d)}
  {N : ∀ j, MappedMesh (V j)}

/-- No smallness of the global Lipschitz displacement is assumed. -/
theorem link_test_limit (hd : 2 ≤ d) (k : ℕ)
    (hΩ : Ω ≤ B) (hD : ∀ j, V j ≤ B)
    (A : ∀ j, PolynomialStagewise.Link (U j) (N j))
    (hK : ∀ j, LipschitzWith K (A j).e)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (ha' : ∀ j x, dist ((A j).e x) x ≤ a j)
    {C : ℝ} (hc : 0 < C) (hcost : ∀ j, graphCost d (A j).L ≤ C)
    (he : ∀ᵐ x ∂volume, x ∈ (Ω : Set (E d)) →
      Tendsto (fun j => fderiv ℝ (A j).e x) atTop (𝓝 (ContinuousLinearMap.id ℝ (E d))))
    (φ : TestFunction Ω ℝ ⊤) :
    Tendsto (fun j => ‖H01_inclusion (hD j) (((A j).transport k).map (H01_test Ω φ)) -
      H01_inclusion hΩ (H01_test Ω φ)‖) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,hS,hsub⟩ := compact_test_support_enlargement Ω φ
  let S := cthickening δ (tsupport (φ : E d → ℝ))
  have hφS : tsupport (φ : E d → ℝ) ⊆ S := self_subset_cthickening _
  let w (j : ℕ) (x : E d) := φ x - φ ((A j).e x)
  obtain ⟨L,hφ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    φ.hasCompactSupport φ.contDiff (by simp)
  have hl (j : ℕ) : LipschitzWith (L+L*K) (w j) := hφ.sub (hφ.comp (hK j))
  have ht (x) : Tendsto (fun j => (A j).e x) atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun j => ha' j x) ha)
  have hs : ∀ᶠ j in atTop, tsupport (w j) ⊆ S := by
    filter_upwards [ha.eventually (gt_mem_nhds hδ)] with j hj
    apply closure_minimal _ hS.isClosed
    intro x hx
    by_cases h : φ x = 0
    · have hy : φ ((A j).e x) ≠ 0 := by
        intro hy
        exact hx (by simp [w,h,hy])
      apply mem_cthickening_of_dist_le x ((A j).e x) δ
        (tsupport (φ : E d → ℝ)) (subset_tsupport _ hy)
      rw [dist_comm]
      exact (ha' j x).trans (show a j < δ from hj).le
    · exact hφS (subset_tsupport _ h)
  have hjet := test_derivatives (fun j => (A j).e) hK φ ht he
  have hlim := compact_gradient_limit S hS w hl hs
    (hjet.mono fun _ h hx => h (hsub hx))
  obtain ⟨P,hP,hbound⟩ := exists_H01_gradient_norm_equivalence hd Ω (U 0).bounded
  have hlim' : Tendsto (fun j => C * (P * Host.physicalL2Size (gradient (w j))))
      atTop (𝓝 0) := by simpa only [mul_zero] using (hlim.const_mul P).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hs] with j hj
  have hs' := hj.trans hsub
  have hcomp : HasCompactSupport (w j) := φ.hasCompactSupport.sub
    (φ.hasCompactSupport.comp_homeomorph (A j).e)
  let u := Host.compactSourceH01 (hl j) hcomp Ω hs'
  rw [test_rewrite (A j) hΩ (hD j) k φ (w := w j) (fun _ => rfl) (hl j) hcomp hs',
    (H01_inclusion (hD j)).norm_map]
  refine ((A j).forwardBound k u).trans ?_
  refine mul_le_mul (hcost j) ?_ (norm_nonneg _) hc.le
  exact (hbound u).2.trans_eq (congrArg (fun t => P*t)
    (Host.compactSourceH01_gradient_size (hl j) hcomp Ω hs'))

end
end RitzPk.Completion.Public.QualitativeFlow
