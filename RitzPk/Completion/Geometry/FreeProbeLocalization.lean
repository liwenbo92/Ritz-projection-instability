import RitzPk.Completion.Geometry.HostFreeProbeGradient
import RitzPk.Completion.Geometry.HostCutoff
import RitzMain.Realization.WeakPairMollification

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open scoped Distributions ENNReal NNReal Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

private theorem localization_bounded_scalar_memLp {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : Lp F 2 (volume : Measure (E d))) {a : E d → ℝ}
    (ha : AEStronglyMeasurable a volume) {C : ℝ} (hC : 0≤C)
    (hb : ∀ x, ‖a x‖≤C) : MemLp (fun x => a x • u x) 2 volume := by
  apply ((Lp.memLp u).const_smul C).mono
    (ha.smul (Lp.aestronglyMeasurable u))
  exact Eventually.of_forall (fun x => by
    simp only [Pi.smul_apply',Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (show |a x| ≤ C from hb x) (norm_nonneg (u x)))

private theorem localization_bounded_vector_memLp
    (u : FunctionL2 d) {a : E d → E d}
    (ha : AEStronglyMeasurable a volume) {C : ℝ} (hC : 0≤C)
    (hb : ∀ x, ‖a x‖≤C) : MemLp (fun x => u x • a x) 2 volume := by
  apply ((Lp.memLp u).const_smul C).mono
    ((Lp.aestronglyMeasurable u).smul ha)
  exact Eventually.of_forall (fun x => by
    simp only [Pi.smul_apply',Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hC]
    calc
      |u x| * ‖a x‖≤|u x| * C := mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)
      _=C* |u x| := mul_comm _ _)

private theorem localization_test_value_bound (χ : TestFunction D ℝ ⊤) :
    ∃ C : ℝ, 0≤C ∧ ∀ x, ‖χ x‖≤C := by
  obtain ⟨B,hB⟩ := χ.hasCompactSupport.exists_bound_of_continuousOn χ.continuous.continuousOn
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro x
  by_cases hx : x∈tsupport (χ : E d → ℝ)
  · exact (hB x hx).trans (le_max_right _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
    exact le_max_left _ _

private theorem localization_test_gradient_bound (χ : TestFunction D ℝ ⊤) :
    ∃ C : ℝ, 0≤C ∧ ∀ x, ‖gradient (χ : E d → ℝ) x‖≤C := by
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    χ.hasCompactSupport χ.contDiff (by simp)
  refine ⟨L,L.coe_nonneg,?_⟩
  intro x
  simpa only [gradient,LinearIsometryEquiv.norm_map] using
    norm_fderiv_le_of_lipschitz ℝ hL (x₀:=x)

/-- Only an L2 zero extension; no global weak assertion is attached. -/
def freeProbeAmbientValue {M : MappedMesh D} {degree : Fin M.n → ℕ}
    (v : FreeMappedProbe M degree) : FunctionL2 d :=
  zeroExtendL2 (D : Set (E d)) D.isOpen.measurableSet v.value

/-- Only an L2 zero extension; its boundary distribution is not erased. -/
def freeProbeAmbientGradient {M : MappedMesh D} {degree : Fin M.n → ℕ}
    (v : FreeMappedProbe M degree) : GradientL2 d :=
  zeroExtendL2 (D : Set (E d)) D.isOpen.measurableSet v.gradient

def freeProbeLocalizedValueFun {M : MappedMesh D} {degree : Fin M.n → ℕ}
    (v : FreeMappedProbe M degree) (χ : TestFunction D ℝ ⊤) (x : E d) : ℝ :=
  χ x * freeProbeAmbientValue v x

def freeProbeLocalizedGradientFun {M : MappedMesh D} {degree : Fin M.n → ℕ}
    (v : FreeMappedProbe M degree) (χ : TestFunction D ℝ ⊤) (x : E d) : E d :=
  χ x • freeProbeAmbientGradient v x +
    freeProbeAmbientValue v x • gradient (χ : E d → ℝ) x

theorem freeProbeLocalizedValue_memLp {M : MappedMesh D} {degree : Fin M.n → ℕ}
    (v : FreeMappedProbe M degree) (χ : TestFunction D ℝ ⊤) :
    MemLp (freeProbeLocalizedValueFun v χ) 2 volume := by
  obtain ⟨C,hC,hχ⟩ := localization_test_value_bound χ
  simpa only [freeProbeLocalizedValueFun,smul_eq_mul] using!
    localization_bounded_scalar_memLp (freeProbeAmbientValue v)
      χ.continuous.aestronglyMeasurable hC hχ

private theorem freeProbeLocalizedMain_memLp {M : MappedMesh D} {degree : Fin M.n → ℕ}
    (v : FreeMappedProbe M degree) (χ : TestFunction D ℝ ⊤) :
    MemLp (fun x => χ x • freeProbeAmbientGradient v x) 2 volume := by
  obtain ⟨C,hC,hχ⟩ := localization_test_value_bound χ
  exact localization_bounded_scalar_memLp (freeProbeAmbientGradient v)
    χ.continuous.aestronglyMeasurable hC hχ

private theorem freeProbeLocalizedCorrection_memLp {M : MappedMesh D}
    {degree : Fin M.n → ℕ} (v : FreeMappedProbe M degree) (χ : TestFunction D ℝ ⊤) :
    MemLp (fun x => freeProbeAmbientValue v x • gradient (χ : E d → ℝ) x) 2 volume := by
  obtain ⟨C,hC,hχ⟩ := localization_test_gradient_bound χ
  have hm : Measurable (gradient (χ : E d → ℝ)) :=
    (InnerProductSpace.toDual ℝ (E d)).symm.continuous.measurable.comp
      (measurable_fderiv ℝ (χ : E d → ℝ))
  exact localization_bounded_vector_memLp (freeProbeAmbientValue v)
    hm.aestronglyMeasurable hC hχ

theorem freeProbeLocalizedGradient_memLp {M : MappedMesh D} {degree : Fin M.n → ℕ}
    (v : FreeMappedProbe M degree) (χ : TestFunction D ℝ ⊤) :
    MemLp (freeProbeLocalizedGradientFun v χ) 2 volume :=
  (freeProbeLocalizedMain_memLp v χ).add (freeProbeLocalizedCorrection_memLp v χ)

/-- The actual cutoff product graph, including the cutoff-gradient term. -/
def freeProbeLocalizedPair {M : MappedMesh D} {degree : Fin M.n → ℕ}
    (v : FreeMappedProbe M degree) (χ : TestFunction D ℝ ⊤) : GraphL2 d :=
  ((freeProbeLocalizedValue_memLp v χ).toLp (freeProbeLocalizedValueFun v χ),
   (freeProbeLocalizedGradient_memLp v χ).toLp (freeProbeLocalizedGradientFun v χ))

theorem freeProbeLocalizedPair_value_ae {M : MappedMesh D} {degree : Fin M.n → ℕ}
    (v : FreeMappedProbe M degree) (χ : TestFunction D ℝ ⊤) :
    ((freeProbeLocalizedPair v χ).1 : E d → ℝ) =ᵐ[volume]
      freeProbeLocalizedValueFun v χ := MemLp.coeFn_toLp (freeProbeLocalizedValue_memLp v χ)

theorem freeProbeLocalizedPair_gradient_ae {M : MappedMesh D} {degree : Fin M.n → ℕ}
    (v : FreeMappedProbe M degree) (χ : TestFunction D ℝ ⊤) :
    ((freeProbeLocalizedPair v χ).2 : E d → E d) =ᵐ[volume]
      freeProbeLocalizedGradientFun v χ := MemLp.coeFn_toLp (freeProbeLocalizedGradient_memLp v χ)

private def localizationProductTest (χ : TestFunction D ℝ ⊤)
    (φ : TestFunction (⊤ : TopologicalSpace.Opens (E d)) ℝ ⊤) : TestFunction D ℝ ⊤ :=
  ⟨(fun x => χ x*φ x),χ.contDiff.mul φ.contDiff,χ.hasCompactSupport.mul_right,by
    have hs : tsupport (fun x => χ x*φ x)⊆tsupport (χ : E d → ℝ) := by
      apply closure_minimal _ (isClosed_tsupport _)
      intro x hx
      exact subset_tsupport _ (fun he => hx (by simp only [he,zero_mul]))
    exact hs.trans χ.tsupport_subset⟩

private theorem localizationProductTest_fderiv (χ : TestFunction D ℝ ⊤)
    (φ : TestFunction (⊤ : TopologicalSpace.Opens (E d)) ℝ ⊤) (x a : E d) :
    fderiv ℝ (localizationProductTest χ φ : E d → ℝ) x a=
      fderiv ℝ (χ : E d → ℝ) x a*φ x+χ x*fderiv ℝ (φ : E d → ℝ) x a := by
  have hχ := (χ.contDiff.differentiable (by simp) x).hasFDerivAt
  have hφ := (φ.contDiff.differentiable (by simp) x).hasFDerivAt
  change fderiv ℝ ((χ : E d → ℝ)*(φ : E d → ℝ)) x a=_
  rw [(hχ.mul hφ).fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

private theorem localization_zeroExtended_test {M : MappedMesh D}
    {degree : Fin M.n → ℕ} (v : FreeMappedProbe M degree)
    (φ : TestFunction D ℝ ⊤) (a : E d) :
    (∫ x : E d, freeProbeAmbientValue v x*fderiv ℝ (φ : E d → ℝ) x a)=
      -(∫ x : E d,inner ℝ (freeProbeAmbientGradient v x) a*φ x) := by
  have hu := zeroExtendL2_coeFn (D : Set (E d)) D.isOpen.measurableSet v.value
  have hG := zeroExtendL2_coeFn (D : Set (E d)) D.isOpen.measurableSet v.gradient
  have hleft : (∫ x : E d, freeProbeAmbientValue v x*fderiv ℝ (φ : E d → ℝ) x a)=
      ∫ x in (D : Set (E d)),v.value x*fderiv ℝ (φ : E d → ℝ) x a := by
    rw [← integral_indicator D.isOpen.measurableSet]
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    change _=_
    rw [show freeProbeAmbientValue v x=(D : Set (E d)).indicator (v.value : E d → ℝ) x from hx]
    by_cases hxD : x∈(D : Set (E d)) <;>
      simp only [indicator_of_mem,indicator_of_notMem,hxD,not_false_eq_true,zero_mul]
  have hright : (∫ x : E d,inner ℝ (freeProbeAmbientGradient v x) a*φ x)=
      ∫ x in (D : Set (E d)),inner ℝ (v.gradient x) a*φ x := by
    rw [← integral_indicator D.isOpen.measurableSet]
    apply integral_congr_ae
    filter_upwards [hG] with x hx
    rw [show freeProbeAmbientGradient v x=(D : Set (E d)).indicator (v.gradient : E d → E d) x from hx]
    by_cases hxD : x∈(D : Set (E d)) <;>
      simp only [indicator_of_mem,indicator_of_notMem,hxD,not_false_eq_true,inner_zero_left,zero_mul]
  rw [hleft,hright]
  exact v.weak φ a

private theorem localization_mul_integrable {f g : E d → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x => f x*g x) volume := by
  apply (L2.integrable_inner (𝕜:=ℝ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [MemLp.coeFn_toLp hf,MemLp.coeFn_toLp hg] with x hfx hgx
  simp only [hfx,hgx,RCLike.inner_apply,conj_trivial,mul_comm]

/-- The cutoff product satisfies EVERY ambient compact-test equation.
This is the missing bridge between local free H1 data and the protected
ambient convex-open representative theorem. -/
theorem freeProbeLocalizedPair_hasWeakGradient {M : MappedMesh D}
    {degree : Fin M.n → ℕ} (v : FreeMappedProbe M degree)
    (χ : TestFunction D ℝ ⊤) : HasWeakGradientL2 (freeProbeLocalizedPair v χ) := by
  apply (hasWeakGradientL2_iff_integral _).mpr
  intro φ a
  have h := localization_zeroExtended_test v (localizationProductTest χ φ) a
  have hmain : Integrable (fun x => freeProbeLocalizedValueFun v χ x*
      fderiv ℝ (φ : E d → ℝ) x a) volume :=
    localization_mul_integrable (freeProbeLocalizedValue_memLp v χ) (test_memLp_directional ⊤ φ a)
  have hcorr : Integrable (fun x =>
      inner ℝ (freeProbeAmbientValue v x • gradient (χ : E d → ℝ) x) a*φ x) volume :=
    localization_mul_integrable ((freeProbeLocalizedCorrection_memLp v χ).inner_const a)
      (test_memLp_value ⊤ φ)
  have hfield : Integrable (fun x => inner ℝ (χ x • freeProbeAmbientGradient v x) a*φ x) volume :=
    localization_mul_integrable ((freeProbeLocalizedMain_memLp v χ).inner_const a)
      (test_memLp_value ⊤ φ)
  have hleft : (∫ x : E d,freeProbeAmbientValue v x*
      fderiv ℝ (localizationProductTest χ φ : E d → ℝ) x a)=
      (∫ x : E d,inner ℝ (freeProbeAmbientValue v x • gradient (χ : E d → ℝ) x) a*φ x)+
      ∫ x : E d,freeProbeLocalizedValueFun v χ x*fderiv ℝ (φ : E d → ℝ) x a := by
    rw [← integral_add hcorr hmain]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by
      dsimp only
      rw [localizationProductTest_fderiv]
      simp only [real_inner_smul_left,inner_gradient_left,freeProbeLocalizedValueFun]
      ring)
  have hright : (∫ x : E d,inner ℝ (freeProbeAmbientGradient v x) a*
      localizationProductTest χ φ x)=
      ∫ x : E d,inner ℝ (χ x • freeProbeAmbientGradient v x) a*φ x := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by
      change inner ℝ (freeProbeAmbientGradient v x) a*(χ x*φ x)=_
      dsimp only
      rw [real_inner_smul_left]
      ring)
  have hsum : (∫ x : E d,inner ℝ (freeProbeLocalizedGradientFun v χ x) a*φ x)=
      (∫ x : E d,inner ℝ (χ x • freeProbeAmbientGradient v x) a*φ x)+
      ∫ x : E d,inner ℝ (freeProbeAmbientValue v x • gradient (χ : E d → ℝ) x) a*φ x := by
    simp only [freeProbeLocalizedGradientFun,inner_add_left,add_mul]
    exact integral_add hfield hcorr
  have hv : (∫ x : E d,(freeProbeLocalizedPair v χ).1 x*fderiv ℝ (φ : E d → ℝ) x a)=
      ∫ x : E d,freeProbeLocalizedValueFun v χ x*fderiv ℝ (φ : E d → ℝ) x a := by
    apply integral_congr_ae
    filter_upwards [freeProbeLocalizedPair_value_ae v χ] with x hx
    rw [hx]
  have hg : (∫ x : E d,inner ℝ ((freeProbeLocalizedPair v χ).2 x) a*φ x)=
      ∫ x : E d,inner ℝ (freeProbeLocalizedGradientFun v χ x) a*φ x := by
    apply integral_congr_ae
    filter_upwards [freeProbeLocalizedPair_gradient_ae v χ] with x hx
    rw [hx]
  rw [hv,hg,hsum]
  rw [hleft,hright] at h
  linarith

/-- On an OPEN plateau, the cutoff derivative really vanishes. -/
theorem freeProbeLocalizedPair_eq_on_plateau {M : MappedMesh D}
    {degree : Fin M.n → ℕ} (v : FreeMappedProbe M degree)
    (χ : TestFunction D ℝ ⊤) {U : Set (E d)} (hU : IsOpen U)
    (hUD : U⊆(D : Set (E d))) (hχ : EqOn (χ : E d → ℝ) (fun _ => 1) U) :
    ((freeProbeLocalizedPair v χ).1 : E d → ℝ) =ᵐ[volume.restrict U] v.value ∧
    ((freeProbeLocalizedPair v χ).2 : E d → E d) =ᵐ[volume.restrict U] v.gradient := by
  have hflat (x : E d) (hx : x∈U) : gradient (χ : E d → ℝ) x=0 := by
    have he : (χ : E d → ℝ) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hχ hy
    rw [gradient, he.fderiv_eq, (hasFDerivAt_const (1 : ℝ) x (𝕜 := ℝ)).fderiv, map_zero]
  constructor
  · filter_upwards [ae_restrict_of_ae (freeProbeLocalizedPair_value_ae v χ),
      ae_restrict_of_ae (zeroExtendL2_coeFn (D : Set (E d)) D.isOpen.measurableSet v.value),
      ae_restrict_mem hU.measurableSet] with x hpair hu hx
    rw [hpair]
    change χ x*freeProbeAmbientValue v x=v.value x
    rw [hχ hx,one_mul]
    exact hu.trans (indicator_of_mem (hUD hx) _)
  · filter_upwards [ae_restrict_of_ae (freeProbeLocalizedPair_gradient_ae v χ),
      ae_restrict_of_ae (zeroExtendL2_coeFn (D : Set (E d)) D.isOpen.measurableSet v.gradient),
      ae_restrict_mem hU.measurableSet] with x hpair hG hx
    rw [hpair]
    simp only [freeProbeLocalizedGradientFun,hχ hx,hflat x hx,smul_zero,add_zero,one_smul]
    exact hG.trans (indicator_of_mem (hUD hx) _)

/-- A local free weak pair has an actual Lipschitz representative on a
true ambient convex open plateau. The input gradient bound is local;
the localization correction is identically zero there. -/
theorem freeProbe_exists_lipschitzRepresentative_on_plateau {M : MappedMesh D}
    {degree : Fin M.n → ℕ} (v : FreeMappedProbe M degree)
    (χ : TestFunction D ℝ ⊤) {U : Set (E d)} (hU : IsOpen U) (hconv : Convex ℝ U)
    (hUD : U⊆(D : Set (E d))) (hχ : EqOn (χ : E d → ℝ) (fun _ => 1) U)
    {C : ℝ≥0} (hG : ∀ᵐ x ∂volume.restrict U, ‖v.gradient x‖≤C) :
    ∃ g : E d → ℝ, LipschitzWith C g ∧
      (v.value : E d → ℝ) =ᵐ[volume.restrict U] g ∧
      (v.gradient : E d → E d) =ᵐ[volume.restrict U] gradient g := by
  obtain ⟨hv,hgrad⟩ := freeProbeLocalizedPair_eq_on_plateau v χ hU hUD hχ
  have hbound : ∀ᵐ x ∂volume.restrict U, ‖(freeProbeLocalizedPair v χ).2 x‖≤C := by
    filter_upwards [hgrad,hG] with x hx hbx
    rwa [hx]
  obtain ⟨g,hg,hqg⟩ := WeakPairMollification.exists_lipschitzRepresentative_on_convexOpen
    (freeProbeLocalizedPair v χ) (freeProbeLocalizedPair_hasWeakGradient v χ) U hU hconv hbound
  have hvg := hv.symm.trans hqg
  exact ⟨g,hg,hvg,freeProbe_gradient_eq_lipschitz_on v hU hUD hg hvg⟩

/-- A concrete ball version uses the already constructed genuine flat
cutoff. Neither the original probe nor its outer trace is changed. -/
theorem freeProbe_exists_lipschitzRepresentative_on_ball {M : MappedMesh D}
    {degree : Fin M.n → ℕ} (v : FreeMappedProbe M degree)
    (c : E d) {r : ℝ} (hr : 0<r)
    (hinside : closedBall c (4*r)⊆(D : Set (E d)))
    {C : ℝ≥0} (hG : ∀ᵐ x ∂volume.restrict (ball c r), ‖v.gradient x‖≤C) :
    ∃ g : E d → ℝ, LipschitzWith C g ∧
      (v.value : E d → ℝ) =ᵐ[volume.restrict (ball c r)] g ∧
      (v.gradient : E d → E d) =ᵐ[volume.restrict (ball c r)] gradient g := by
  have h2r : 0<2*r := by positivity
  have hin : closedBall c (2*(2*r))⊆(D : Set (E d)) := by
    simpa only [show 2*(2*r)=4*r by ring] using hinside
  let χ := hostBallCutoff D c (2*r) h2r hin
  have hUD : ball c r⊆(D : Set (E d)) := by
    intro x hx
    exact hinside (mem_closedBall.mpr ((mem_ball.mp hx).le.trans (by linarith)))
  apply freeProbe_exists_lipschitzRepresentative_on_plateau v χ isOpen_ball
    (convex_ball c r) hUD _ hG
  intro x hx
  exact hostBallCutoff_one D c (2*r) h2r hin (by
    simpa only [show 2*r/2=r by ring] using (ball_subset_closedBall hx))

end RitzPk.Completion.Geometry.Host
