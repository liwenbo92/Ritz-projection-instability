import RitzPk.Completion.Geometry.HostUnitSource
import RitzPk.Completion.Core.AffineInsertionSource

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Metric Filter
open scoped Distributions ENNReal Topology

variable {d : ℕ}

def cutoffOriginDomain (r : ℝ) : TopologicalSpace.Opens (E d) :=
  ⟨ball 0 (2*r),isOpen_ball⟩

def cutoffOriginTest (r : ℝ) (hr : 0<r) : TestFunction (cutoffOriginDomain (d:=d) r) ℝ ⊤ :=
  reservedBallBump (cutoffOriginDomain r) 0 r hr
    (fun _ hx => (mem_closedBall.mp hx).trans_lt (show r < 2*r by linarith))

theorem cutoffTranslatedDomain_subset (Ω : TopologicalSpace.Opens (E d))
    (c : E d) (r : ℝ) (hr : 0<r)
    (hinside : closedBall c (2*r) ⊆ (Ω : Set (E d))) :
    similarityImageOpen (LinearIsometryEquiv.refl ℝ (E d)) c
      (by norm_num : (1:ℝ)≠0) (cutoffOriginDomain r) ≤ Ω := by
  rintro _ ⟨x,hx,rfl⟩
  apply hinside
  change dist (c+(1:ℝ) • x) c≤2*r
  change dist x 0 < 2*r at hx
  simpa only [one_smul,
    dist_eq_norm,add_sub_cancel_left,sub_zero] using hx.le

def hostBallCutoff (Ω : TopologicalSpace.Opens (E d))
    (c : E d) (r : ℝ) (hr : 0<r)
    (hinside : closedBall c (2*r) ⊆ (Ω : Set (E d))) : TestFunction Ω ℝ ⊤ :=
  affineExtendTest (cutoffTranslatedDomain_subset Ω c r hr hinside)
    (similarityTestFunction (LinearIsometryEquiv.refl ℝ (E d)) c
      (by norm_num : (1:ℝ)≠0) (cutoffOriginDomain r) (cutoffOriginTest r hr))

theorem hostBallCutoff_apply (Ω : TopologicalSpace.Opens (E d))
    (c : E d) (r : ℝ) (hr : 0<r)
    (hinside : closedBall c (2*r) ⊆ (Ω : Set (E d))) (x : E d) :
    hostBallCutoff Ω c r hr hinside x=cutoffOriginTest r hr (x-c) := by
  change cutoffOriginTest r hr ((1:ℝ)⁻¹ • (x-c))=cutoffOriginTest r hr (x-c)
  rw [inv_one,one_smul]

theorem hostBallCutoff_range (Ω : TopologicalSpace.Opens (E d))
    (c : E d) (r : ℝ) (hr : 0<r)
    (hinside : closedBall c (2*r) ⊆ (Ω : Set (E d))) (x : E d) :
    0≤hostBallCutoff Ω c r hr hinside x ∧ hostBallCutoff Ω c r hr hinside x≤1 := by
  rw [hostBallCutoff_apply]
  unfold cutoffOriginTest
  apply reservedBallBump_range

theorem hostBallCutoff_support (Ω : TopologicalSpace.Opens (E d))
    (c : E d) (r : ℝ) (hr : 0<r)
    (hinside : closedBall c (2*r) ⊆ (Ω : Set (E d))) :
    tsupport (hostBallCutoff Ω c r hr hinside : E d → ℝ) ⊆ closedBall c r := by
  intro x hx
  have hsub := similarityTransport_tsupport_subset
    (LinearIsometryEquiv.refl ℝ (E d)) c (by norm_num : (1:ℝ)≠0)
    (cutoffOriginTest (d:=d) r hr).hasCompactSupport
  obtain ⟨y,hy,hxy⟩ := hsub hx
  have hyr : y ∈ closedBall (0:E d) r := by
    rw [cutoffOriginTest,reservedBallBump_support] at hy
    exact hy
  rw [← hxy]
  change dist (c+(1:ℝ) • y) c≤r
  simpa only [one_smul,
    mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using hyr

theorem hostBallCutoff_one (Ω : TopologicalSpace.Opens (E d))
    (c : E d) (r : ℝ) (hr : 0<r)
    (hinside : closedBall c (2*r) ⊆ (Ω : Set (E d)))
    {x : E d} (hx : x ∈ closedBall c (r/2)) :
    hostBallCutoff Ω c r hr hinside x=1 := by
  rw [hostBallCutoff_apply]
  let b : ContDiffBump (0:E d) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  change b (x-c)=1
  apply b.one_of_mem_closedBall
  simpa only [mem_closedBall,dist_eq_norm,sub_zero] using hx

/-- Flatness is proved on an open neighbourhood of every point in
the inner quarter, then transferred to the actual H01 gradient. -/
theorem hostBallCutoff_flat (Ω : TopologicalSpace.Opens (E d))
    (c : E d) (r : ℝ) (hr : 0<r)
    (hinside : closedBall c (2*r) ⊆ (Ω : Set (E d))) :
    ∀ᵐ x ∂volume, x ∈ closedBall c (r/4) →
      H01_gradient Ω (H01_test Ω (hostBallCutoff Ω c r hr hinside)) x=0 := by
  filter_upwards [testPairLinear_gradient_ae Ω (hostBallCutoff Ω c r hr hinside)]
    with x hx hxinner
  have hxball : x ∈ ball c (r/2) := mem_ball.mpr ((mem_closedBall.mp hxinner).trans_lt
    (show r/4 < r/2 by linarith))
  have he : (hostBallCutoff Ω c r hr hinside : E d → ℝ) =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [isOpen_ball.mem_nhds hxball] with y hy
    exact hostBallCutoff_one Ω c r hr hinside (ball_subset_closedBall hy)
  have hd : HasFDerivAt (hostBallCutoff Ω c r hr hinside : E d → ℝ)
      (0 : E d →L[ℝ] ℝ) x := (hasFDerivAt_const (1:ℝ) x).congr_of_eventuallyEq he
  change (testPairLinear Ω _).2 x=0
  rw [hx]
  simp only [gradient,hd.fderiv,map_zero]

/-- The entire energy cost is fixed before the centre and open host.
Only translation is used, so no host-dependent multiplicative bound is
substituted for the actual gradient norm. -/
theorem hostBallCutoff_energy (hd : 2≤d)
    (Ω : TopologicalSpace.Opens (E d)) (c : E d) (r : ℝ) (hr : 0<r)
    (hinside : closedBall c (2*r) ⊆ (Ω : Set (E d))) :
    ‖H01_gradient Ω (H01_test Ω (hostBallCutoff Ω c r hr hinside))‖=
      ‖H01_gradient (cutoffOriginDomain (d := d) r) (H01_test _ (cutoffOriginTest r hr))‖ := by
  rw [hostBallCutoff,affineExtendTest_gradient]
  have hs := similarityTestFunction_gradient_norm_sq hd
    (LinearIsometryEquiv.refl ℝ (E d)) c (by norm_num : (0:ℝ)<1)
    (cutoffOriginDomain r) (cutoffOriginTest r hr)
  simp only [one_pow,one_mul] at hs
  nlinarith [norm_nonneg (H01_gradient (cutoffOriginDomain (d := d) r)
    (H01_test _ (cutoffOriginTest r hr))),
    norm_nonneg (H01_gradient (similarityImageOpen
      (LinearIsometryEquiv.refl ℝ (E d)) c (by norm_num : (1:ℝ)≠0)
      (cutoffOriginDomain r)) (H01_test _ (similarityTestFunction
        (LinearIsometryEquiv.refl ℝ (E d)) c (by norm_num : (1:ℝ)≠0)
        (cutoffOriginDomain r) (cutoffOriginTest r hr))))]

theorem fixed_energy_charged {E s₀ s h : ℝ} (hE : 0≤E) (hs₀ : 0<s₀)
    (hs : s₀≤s) (hh : 0<h) (hh1 : h≤1) : E≤(1+E/s₀)*s/h := by
  apply (le_div_iff₀ hh).mpr
  have heh : E*h≤E := by simpa using mul_le_mul_of_nonneg_left hh1 hE
  have hscale : 0≤E/s₀ := div_nonneg hE hs₀.le
  have hss := mul_le_mul_of_nonneg_left hs hscale
  rw [div_mul_cancel₀ _ hs₀.ne'] at hss
  have hspos : 0<s := hs₀.trans_le hs
  nlinarith

/-- Unit essential norm of the actual smooth test supplies both the
pointwise cap and an attained signed peak. This is not a selection of a
value of an arbitrary Sobolev representative. -/
theorem smoothTest_unit_bounds_peak (Ω : TopologicalSpace.Opens (E d))
    (w : TestFunction Ω ℝ ⊤)
    (hunit : eLpNorm (w : E d → ℝ) ∞ (volume.restrict (Ω : Set (E d)))=1) :
    (∀ x, |w x|≤1) ∧ ∃ σ : ℝ, |σ|=1 ∧ ∃ x, σ*w x=1 := by
  have hb : ∀ x, |w x|≤1 := (affineTest_essential_bound_iff w 1 (by norm_num)).mp
    (by simpa only [hunit,ENNReal.ofReal_one] using (le_refl (1:ℝ≥0∞)))
  have hne : ∃ y : E d, w y≠0 := by
    by_contra hn
    push_neg at hn
    have hz : (w : E d → ℝ)=0 := funext hn
    rw [hz,eLpNorm_zero] at hunit
    exact zero_ne_one hunit
  obtain ⟨y,hy⟩ := hne
  obtain ⟨x,hx,hmax⟩ := w.hasCompactSupport.exists_isMaxOn
    ⟨y,subset_tsupport _ hy⟩ w.continuous.abs.continuousOn
  have hglobal : ∀ z, |w z|≤|w x| := by
    intro z
    by_cases hz : z ∈ tsupport (w : E d → ℝ)
    · exact hmax hz
    · rw [image_eq_zero_of_notMem_tsupport hz,abs_zero]
      exact abs_nonneg _
  have hn := (affineTest_essential_bound_iff w |w x| (abs_nonneg _)).mpr hglobal
  rw [hunit] at hn
  have hlo : 1≤|w x| := by
    simpa only [ENNReal.toReal_one,ENNReal.toReal_ofReal (abs_nonneg _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
  have he : |w x|=1 := le_antisymm (hb x) hlo
  refine ⟨hb,favorableSign (w x),favorableSign_unit _,x,?_⟩
  by_cases hpos : 0≤w x
  · simpa only [favorableSign,if_pos hpos,one_mul,abs_of_nonneg hpos] using he
  · simpa only [favorableSign,if_neg hpos,neg_one_mul,abs_of_neg (lt_of_not_ge hpos)] using he

end RitzPk.Completion.Geometry.Host
