import RitzPk.Completion.Core.ShrinkingBallNodalBounds
import RitzPk.Completion.Core.TestApproximation
import RitzPk.Completion.Core.AffineTestInterpolation
import RitzPk.Completion.Public.ShrinkingExceptionalVolumes

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.ShrinkingBallApproximation
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric MeasureTheory Filter
open CompatibleNodal ShrinkingBalls Geometry.ShrinkingBalls
open scoped Classical BigOperators NNReal ENNReal Distributions Topology

variable {d N : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Only active merged centres define the actual influence region. It
is bounded by the N original-centre envelope with the common radius;
no value of the output radius at an inactive centre is used. -/
theorem influenceRegion_volume_le (s : Finset (Fin N)) (c : Fin N → E d)
    {A H : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H) :
    volume (influenceRegion s c A H) ≤
      (N : ℝ≥0∞)*(ENNReal.ofReal (2*(2*A+H)))^d := by
  have hsub : influenceRegion s c A H ⊆ ⋃ a : Fin N, closedBall (c a) (2*A+H) := by
    intro x hx
    obtain ⟨a,ha,hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion.mpr ⟨a,hx⟩
  calc
    _ ≤ volume (⋃ a : Fin N, closedBall (c a) (2*A+H)) := measure_mono hsub
    _ ≤ ∑ a : Fin N, volume (closedBall (c a) (2*A+H)) := by
      simpa only [tsum_fintype] using
        measure_iUnion_le (fun a : Fin N => closedBall (c a) (2*A+H))
    _ ≤ ∑ _a : Fin N, (ENNReal.ofReal (2*(2*A+H)))^d :=
      Finset.sum_le_sum (fun a _ => volume_closedBall_le_box (c a) (by positivity))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem flattened_representative_energy_le (R : FixedRealization Ω)
    (s : Finset (Fin N)) (c : Fin N → E d) (r : Fin N → ℝ)
    (hr : ∀ a ∈ s, 0 < r a) (hsep : DoubledSeparated s c r)
    {A H V : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H) (hV : 0 ≤ V)
    (hrA : ∀ a ∈ s, r a ≤ A)
    {f : E d → ℝ} {B C Γ L : ℝ≥0} (hf : LipschitzWith B f)
    (hfD : Differentiable ℝ f) (hC : LipschitzWith C (fderiv ℝ f))
    (hshape : R.mesh.ShapeBound Γ) (hg : LipschitzWith L (flatten s c r f))
    (hvalue : ∀ x, ‖flatten s c r f x-f x‖ ≤ V)
    (hdiam : ∀ i, diam (R.mesh.T i).cell ≤ H)
    (K : Set (E d)) (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (E d)))
    (hfK : tsupport f ⊆ K)
    (hstar : ∀ (i : Fin R.mesh.n) (a : Fin (d+1)),
      flatten s c r f (physicalVertex R.mesh i a)≠0 → (R.mesh.T i).cell ⊆ K)
    (hbad : ∀ i, ¬ R.mesh.WholeMapAffine i → ((R.mesh.T i).cell∩K).Nonempty →
      ∃ a ∈ s, (R.mesh.T i).cell ⊆ closedBall (c a) (r a)) :
    (∫⁻ x, ENNReal.ofReal (‖CompatibleNodal.interpolant R.mesh (flatten s c r f) x-f x‖^2))+
      (∫⁻ x, ENNReal.ofReal
        (‖gradient (CompatibleNodal.interpolant R.mesh (flatten s c r f)) x-gradient f x‖^2)) ≤
      ENNReal.ofReal (((L : ℝ)*H+V)^2)*volume K+
      ENNReal.ofReal ((((d+1 : ℕ) : ℝ)*(Γ : ℝ)*(C : ℝ)*H)^2)*volume K+
      ENNReal.ofReal ((((d+1 : ℕ) : ℝ)*(Γ : ℝ)*(L : ℝ)+(B : ℝ))^2)*
        ((N : ℝ≥0∞)*(ENNReal.ofReal (2*(2*A+H)))^d) := by
  have hv := lintegral_mono (μ := volume) (mixed_value_error_le R f (flatten s c r f)
    hg hV hH hvalue hdiam K hKΩ hfK hstar)
  have hg' := lintegral_mono_ae (flattened_gradient_error_le R s c r hr hsep hA hH hrA
    hf hfD hC hshape hg hdiam K hK hKΩ hfK hstar hbad)
  have hconst (S : Set (E d)) (hS : MeasurableSet S) (a : ℝ≥0∞) :
      (∫⁻ x, S.indicator (fun _ : E d => a) x)=a*volume S := by
    rw [lintegral_indicator hS,lintegral_const,Measure.restrict_apply_univ]
  rw [hconst K hK.measurableSet] at hv
  rw [lintegral_add_left (measurable_const.indicator hK.measurableSet),
    hconst K hK.measurableSet,hconst _ (influenceRegion_measurable s c A H)] at hg'
  have hregion := mul_le_mul_left' (influenceRegion_volume_le s c hA hH)
    (ENNReal.ofReal ((((d+1 : ℕ) : ℝ)*(Γ : ℝ)*(L : ℝ)+(B : ℝ))^2))
  have hg'' := hg'.trans (add_le_add le_rfl hregion)
  simpa only [add_assoc] using! add_le_add hv hg''

/-- The original shrinking-ball data produce all-later density on the
original physical catalogue. All constants precede the later index.
The dimension condition is used only for the shrinking-volume limit. -/
theorem allLaterDensity_of_shrinkingBalls (hd : 0 < d) (B : MappedCatalogue Ω)
    (k : ℕ) (hk : 1 ≤ k) (fine : CatalogueFine B) (balls : ShrinkingExceptionalBalls B) :
    AllLaterDensity B k := by
  apply allLater_H01Approximation_of_tests Ω (fun j => ((B.realization j).mesh.pkStage k).V)
  intro φ ε hε
  obtain ⟨δ,hδ,hK,hKΩ⟩ := compact_test_support_enlargement Ω φ
  let K := cthickening δ (tsupport (φ : E d → ℝ))
  have hφK : tsupport (φ : E d → ℝ) ⊆ K := self_subset_cthickening _
  obtain ⟨N,radius,hpositive,hradius,hcover⟩ := balls K hK hKΩ
  obtain ⟨Bφ,hBφ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    φ.hasCompactSupport φ.contDiff (by simp)
  have htestOrder : ContDiff ℝ 2 (φ : E d → ℝ) := φ.contDiff.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
  have hφD : ContDiff ℝ 1 (fderiv ℝ (φ : E d → ℝ)) :=
    htestOrder.fderiv_right (by norm_num)
  obtain ⟨Cφ,hCφ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (φ.hasCompactSupport.fderiv ℝ) hφD one_ne_zero
  let mergeConstant : ℝ := (3 : ℝ)^N*(N+1 : ℕ)
  let A (j : ℕ) : ℝ := mergeConstant*radius j
  let H (j : ℕ) : ℝ := max (B.realization j).mesh.maxDiameter 0
  let L : ℝ≥0 := (1+3*(N : ℝ≥0))*Bφ
  let V (j : ℕ) : ℝ := 2*(N : ℝ)*(Bφ : ℝ)*A j
  let T : ℝ := ((d+1 : ℕ) : ℝ)*B.shape*(Cφ : ℝ)
  let D : ℝ := ((d+1 : ℕ) : ℝ)*B.shape*(L : ℝ)+(Bφ : ℝ)
  let μ (j : ℕ) : ℝ≥0∞ := (N : ℝ≥0∞)*(ENNReal.ofReal (2*(2*A j+H j)))^d
  let bound (j : ℕ) : ℝ≥0∞ :=
    ENNReal.ofReal (((L : ℝ)*H j+V j)^2)*volume K+
    ENNReal.ofReal ((T*H j)^2)*volume K+ENNReal.ofReal (D^2)*μ j
  have hApos (j : ℕ) : 0 < A j := by
    have h := hpositive j
    dsimp only [A,mergeConstant]
    positivity
  have hHpos (j : ℕ) : 0 ≤ H j := le_max_right _ _
  have hAlim : Tendsto A atTop (𝓝 0) := by
    simpa only [A,mul_zero] using hradius.const_mul mergeConstant
  have hHlim : Tendsto H atTop (𝓝 0) := by
    simpa only [H,max_self] using fine.max
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hVlim : Tendsto V atTop (𝓝 0) := by
    simpa only [V,mul_zero] using hAlim.const_mul (2*(N : ℝ)*(Bφ : ℝ))
  have hwindow : Tendsto (fun j => H j+2*A j) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_add] using hHlim.add (hAlim.const_mul 2)
  have hμlim : Tendsto μ atTop (𝓝 0) := by
    have hreal : Tendsto (fun j => 2*(2*A j+H j)) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_add] using ((hAlim.const_mul 2).add hHlim).const_mul 2
    have he : Tendsto (fun j => ENNReal.ofReal (2*(2*A j+H j))) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
    have hp := ENNReal.Tendsto.const_mul (a := (N : ℝ≥0∞)) (ENNReal.Tendsto.pow (n := d) he) (Or.inr (by simp))
    simpa only [μ,zero_pow (Nat.ne_of_gt hd),mul_zero] using hp
  have hboundlim : Tendsto bound atTop (𝓝 0) := by
    have hv₀ : Tendsto (fun j => ENNReal.ofReal (((L : ℝ)*H j+V j)^2)) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_add,zero_pow (by decide : 2≠0),ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal (((hHlim.const_mul (L : ℝ)).add hVlim).pow 2)
    have ht₀ : Tendsto (fun j => ENNReal.ofReal ((T*H j)^2)) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_pow (by decide : 2≠0),ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal ((hHlim.const_mul T).pow 2)
    have hv := ENNReal.Tendsto.mul_const (b := volume K) hv₀ (Or.inr hK.measure_lt_top.ne)
    have ht := ENNReal.Tendsto.mul_const (b := volume K) ht₀ (Or.inr hK.measure_lt_top.ne)
    have hm := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (D^2)) hμlim (Or.inr ENNReal.ofReal_ne_top)
    simpa only [bound,zero_mul,mul_zero,zero_add] using! (hv.add ht).add hm
  have hεsq : (0 : ℝ≥0∞) < ENNReal.ofReal (ε^2) :=
    ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)
  filter_upwards [hcover,hwindow.eventually (gt_mem_nhds hδ),
    hboundlim.eventually (gt_mem_nhds hεsq)] with j hj hsmall hbound
  obtain ⟨c,hc⟩ := hj
  obtain ⟨s,r,hr,hsep,hmerged,hrA⟩ := merge_equal_radius N c (hpositive j)
  have hrad : ∀ a ∈ s, r a ≤ A j := hrA
  have hcard : s.card ≤ N := by simpa only [Fintype.card_fin] using Finset.card_le_univ s
  have hcardNN : (s.card : ℝ≥0) ≤ (N : ℝ≥0) := by exact_mod_cast hcard
  have hcardReal : (s.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcard
  let g := flatten s c r (φ : E d → ℝ)
  have hg : LipschitzWith L g := by
    apply (flatten_lipschitz s c r hr hBφ).weaken
    exact mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcardNN (by norm_num : (0 : ℝ≥0) ≤ 3)))
      bot_le
  have hAj := hApos j
  have hvalue (x : E d) : ‖g x-φ x‖ ≤ V j := by
    apply (flatten_value_error s c r hr hrad hBφ x).trans
    calc
      2*(s.card : ℝ)*(Bφ : ℝ)*A j = (s.card : ℝ)*(2*(Bφ : ℝ)*A j) := by ring
      _ ≤ (N : ℝ)*(2*(Bφ : ℝ)*A j) :=
        mul_le_mul_of_nonneg_right hcardReal (by positivity)
      _ = V j := by dsimp only [V]; ring
  have hdiam : ∀ i, diam ((B.realization j).mesh.T i).cell ≤ H j := fun i =>
    (cell_diameter_le_maximum (B.realization j).mesh i).trans (le_max_left _ _)
  have hstar : ∀ (i : Fin (B.realization j).mesh.n) (a : Fin (d+1)),
      g (physicalVertex (B.realization j).mesh i a)≠0 → ((B.realization j).mesh.T i).cell ⊆ K :=
    fun i a ha => flattened_active_cell_subset (B.realization j).mesh s c r hr
      (hApos j).le hrad hsmall.le hdiam φ i a ha
  have hbad : ∀ i, ¬ (B.realization j).mesh.WholeMapAffine i →
      (((B.realization j).mesh.T i).cell∩K).Nonempty →
      ∃ a ∈ s, ((B.realization j).mesh.T i).cell ⊆ closedBall (c a) (r a) := by
    intro i hi hmeet
    have hibad : i∈exceptionalCells (B.realization j).mesh := by
      simp only [exceptionalCells,Finset.mem_filter,Finset.mem_univ,true_and]
      exact hi
    obtain ⟨a,ha⟩ := hc i hibad hmeet
    obtain ⟨b,hbs,hab⟩ := hmerged a
    exact ⟨b,hbs,ha.trans hab⟩
  obtain ⟨u,hu,hDu⟩ := exists_fullMappedPk_interpolant (B.realization j) g K hstar k hk hK hKΩ
  refine ⟨u,?_⟩
  let Γ : ℝ≥0 := ⟨B.shape,B.shape_pos.le⟩
  have henergy := flattened_representative_energy_le (B.realization j) s c r hr hsep
    (hApos j).le (hHpos j) (show 0 ≤ V j by dsimp only [V]; positivity) hrad
    hBφ (φ.contDiff.differentiable (by simp)) hCφ (Γ := Γ) (B.shapes j)
    hg hvalue hdiam K hK hKΩ hφK hstar hbad
  have henergyBound : (∫⁻ x, ENNReal.ofReal (‖CompatibleNodal.interpolant
      (B.realization j).mesh g x-φ x‖^2))+
      (∫⁻ x, ENNReal.ofReal (‖gradient (CompatibleNodal.interpolant
        (B.realization j).mesh g) x-gradient (φ : E d → ℝ) x‖^2)) ≤ bound j := by
    simpa only [bound,T,D,μ,Γ,g] using! henergy
  have hsquared : ENNReal.ofReal (‖H01_test Ω φ-(show H01 Ω from u.val)‖^2) < ENNReal.ofReal (ε^2) :=
    (H01_error_le_representative_energy φ (show H01 Ω from u.val)
      (CompatibleNodal.interpolant (B.realization j).mesh g) hu hDu).trans_lt
        (henergyBound.trans_lt hbound)
  have hreal : ‖H01_test Ω φ-(show H01 Ω from u.val)‖^2 < ε^2 :=
    (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε)).mp hsquared
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hreal

end RitzPk.Completion.Public.ShrinkingBallApproximation
