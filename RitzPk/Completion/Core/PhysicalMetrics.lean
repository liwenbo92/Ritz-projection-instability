import RitzPk.Completion.Core.PhysicalFamilies
import RitzPk.Response.QuadraticMinimization
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped ENNReal

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

/-- Bounds hold on the actual physical domain, almost everywhere.
No differentiability of the coefficient is required. -/
structure PhysicalMetric (D : TopologicalSpace.Opens (E d)) where
  field : E d → E d →L[ℝ] E d
  measurable : Measurable field
  symmetric : ∀ᵐ x ∂volume.restrict (D : Set (E d)), ∀ u v : E d,
    inner ℝ (field x u) v = inner ℝ u (field x v)
  (lower upper : ℝ)
  lower_pos : 0 < lower
  upper_pos : 0 < upper
  elliptic : ∀ᵐ x ∂volume.restrict (D : Set (E d)), ∀ v : E d,
    lower*‖v‖^2 ≤ inner ℝ (field x v) v
  bounded : ∀ᵐ x ∂volume.restrict (D : Set (E d)), ∀ v : E d,
    ‖field x v‖ ≤ upper*‖v‖

namespace PhysicalMetric

def NearIdentity (B : PhysicalMetric D) (δ : ℝ) : Prop :=
  ∀ᵐ x ∂volume.restrict (D : Set (E d)),
    ‖B.field x-ContinuousLinearMap.id ℝ (E d)‖ ≤ δ

/-- The physical bilinear integral, before its linearity adapter. -/
def integral (B : PhysicalMetric D) (u v : H01 D) : ℝ :=
  ∫ x in (D : Set (E d)),
    inner ℝ (B.field x (H01_gradient D u x)) (H01_gradient D v x)

theorem integral_symm (B : PhysicalMetric D) (u v : H01 D) :
    B.integral u v = B.integral v u := by
  apply integral_congr_ae
  filter_upwards [B.symmetric] with x hx
  exact (hx _ _).trans (real_inner_comm _ _)

def identity (D : TopologicalSpace.Opens (E d)) : PhysicalMetric D where
  field := fun _ => ContinuousLinearMap.id ℝ (E d)
  measurable := measurable_const
  symmetric := Eventually.of_forall (fun _ _ _ => rfl)
  lower := 1
  upper := 1
  lower_pos := zero_lt_one
  upper_pos := zero_lt_one
  elliptic := Eventually.of_forall (fun _ v => by
    simp only [ContinuousLinearMap.id_apply,one_mul,real_inner_self_eq_norm_sq,le_refl])
  bounded := Eventually.of_forall (fun _ v => by
    simp only [ContinuousLinearMap.id_apply,one_mul,le_refl])

theorem identity_integral (u v : H01 D) :
    (identity D).integral u v = H01_dirichlet D u v := by
  exact (H01_dirichlet_eq_setIntegral D u v).symm

/-- Pointwise small operator error supplies both quantitative bounds.
This argument uses no smoothness or coordinate-change hypothesis. -/
theorem nearIdentity_vector_bounds (A : E d →L[ℝ] E d) (δ : ℝ)
    (h : ‖A-ContinuousLinearMap.id ℝ (E d)‖ ≤ δ) (v : E d) :
    (1-δ)*‖v‖^2 ≤ inner ℝ (A v) v ∧ ‖A v‖ ≤ (1+δ)*‖v‖ := by
  have he : ‖A v-v‖ ≤ δ*‖v‖ := by
    change ‖(A-ContinuousLinearMap.id ℝ (E d)) v‖ ≤ _
    exact ((A-ContinuousLinearMap.id ℝ (E d)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg v))
  have hi : |inner ℝ (A v-v) v| ≤ δ*‖v‖^2 := by
    calc
      _ ≤ ‖A v-v‖*‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ (δ*‖v‖)*‖v‖ := mul_le_mul_of_nonneg_right he (norm_nonneg v)
      _ = _ := by ring
  constructor
  · have hl := (abs_le.mp hi).1
    rw [inner_sub_left,real_inner_self_eq_norm_sq] at hl
    nlinarith
  · calc
      _ = ‖(A v-v)+v‖ := by congr 1; abel
      _ ≤ ‖A v-v‖+‖v‖ := norm_add_le _ _
      _ ≤ δ*‖v‖+‖v‖ := add_le_add_left he _
      _ = _ := by ring

/-- Thus any measurable symmetric field satisfying the small-error
premise is an admitted metric; ellipticity is not an extra O01 premise. -/
def ofNearIdentity (field : E d → E d →L[ℝ] E d)
    (hm : Measurable field)
    (hs : ∀ᵐ x ∂volume.restrict (D : Set (E d)), ∀ u v : E d,
      inner ℝ (field x u) v = inner ℝ u (field x v))
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hn : ∀ᵐ x ∂volume.restrict (D : Set (E d)),
      ‖field x-ContinuousLinearMap.id ℝ (E d)‖ ≤ δ) : PhysicalMetric D where
  field := field
  measurable := hm
  symmetric := hs
  lower := 1-δ
  upper := 1+δ
  lower_pos := sub_pos.mpr hδ1
  upper_pos := by linarith
  elliptic := by
    filter_upwards [hn] with x hx
    exact fun v => (nearIdentity_vector_bounds (field x) δ hx v).1
  bounded := by
    filter_upwards [hn] with x hx
    exact fun v => (nearIdentity_vector_bounds (field x) δ hx v).2

/-- The adapter records integrability explicitly, so a nonintegrable
Bochner integral cannot silently supply a zero energy. -/
structure SobolevForm (B : PhysicalMetric D) where
  action : RealAction (H01 D)
  integrable : ∀ u v : H01 D, IntegrableOn
    (fun x => inner ℝ (B.field x (H01_gradient D u x)) (H01_gradient D v x))
    (D : Set (E d)) volume
  physical : ∀ u v, action u v = B.integral u v
  coercive : ∀ u, B.lower*‖H01_gradient D u‖^2 ≤ action u u
  bounded : ∀ u v, |action u v| ≤ B.upper*‖H01_gradient D u‖*‖H01_gradient D v‖

/-- The coefficient is applied to the actual ambient zero-extended weak
gradient. No bound on the coefficient outside D is needed, since this
gradient vanishes there almost everywhere. -/
def weightedGradientFun (B : PhysicalMetric D) (u : H01 D) : E d → E d :=
  fun x => B.field x (H01_gradient D u x)

theorem weightedGradientFun_measurable (B : PhysicalMetric D) (u : H01 D) :
    AEStronglyMeasurable (B.weightedGradientFun u) volume := by
  have happly : Continuous (fun p : (E d →L[ℝ] E d) × E d => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact happly.comp_aestronglyMeasurable
    (B.measurable.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable (H01_gradient D u)))

theorem weightedGradientFun_bound (B : PhysicalMetric D) (u : H01 D) :
    ∀ᵐ x ∂volume, ‖B.weightedGradientFun u x‖ ≤ B.upper*‖H01_gradient D u x‖ := by
  have hb := (ae_restrict_iff' D.isOpen.measurableSet).mp B.bounded
  filter_upwards [hb, (H01_zero_outside D u.property).2] with x hx hz
  by_cases hxD : x ∈ (D : Set (E d))
  · exact hx hxD _
  · have hzero : H01_gradient D u x = 0 := hz hxD
    simp only [weightedGradientFun, hzero, map_zero, norm_zero, mul_zero, le_refl]

theorem weightedGradientFun_memLp (B : PhysicalMetric D) (u : H01 D) :
    MemLp (B.weightedGradientFun u) 2 volume := by
  apply ((Lp.memLp (H01_gradient D u)).const_smul B.upper).mono
    (B.weightedGradientFun_measurable u)
  filter_upwards [B.weightedGradientFun_bound u] with x hx
  simpa only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos B.upper_pos] using hx

def weightedGradient (B : PhysicalMetric D) (u : H01 D) : GradientL2 d :=
  (B.weightedGradientFun_memLp u).toLp (B.weightedGradientFun u)

theorem weightedGradient_coeFn (B : PhysicalMetric D) (u : H01 D) :
    (B.weightedGradient u : E d → E d) =ᵐ[volume] B.weightedGradientFun u :=
  MemLp.coeFn_toLp _

theorem weightedGradient_norm_le (B : PhysicalMetric D) (u : H01 D) :
    ‖B.weightedGradient u‖ ≤ B.upper*‖H01_gradient D u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [B.weightedGradient_coeFn u, B.weightedGradientFun_bound u] with x hx hb
  simpa only [hx] using hb

/-- Linearity is on L2 equivalence classes. Pointwise identities for
chosen representatives are only used under their AE equality proofs. -/
def weightedGradientLinear (B : PhysicalMetric D) : H01 D →ₗ[ℝ] GradientL2 d where
  toFun := B.weightedGradient
  map_add' u v := by
    apply Lp.ext
    have hg : (H01_gradient D (u+v) : E d → E d) =ᵐ[volume]
        fun x => H01_gradient D u x+H01_gradient D v x := by
      rw [map_add]
      exact Lp.coeFn_add _ _
    filter_upwards [B.weightedGradient_coeFn (u+v), B.weightedGradient_coeFn u,
      B.weightedGradient_coeFn v, Lp.coeFn_add (B.weightedGradient u) (B.weightedGradient v), hg]
      with x hsum hu hv hr hgrad
    change B.weightedGradient (u+v) x = (B.weightedGradient u+B.weightedGradient v) x
    rw [hsum, hr, Pi.add_apply, hu, hv]
    change B.field x (H01_gradient D (u+v) x) =
      B.field x (H01_gradient D u x)+B.field x (H01_gradient D v x)
    rw [hgrad, map_add]
  map_smul' a u := by
    apply Lp.ext
    have hg : (H01_gradient D (a • u) : E d → E d) =ᵐ[volume]
        fun x => a • H01_gradient D u x := by
      rw [map_smul]
      exact Lp.coeFn_smul _ _
    filter_upwards [B.weightedGradient_coeFn (a • u), B.weightedGradient_coeFn u,
      Lp.coeFn_smul a (B.weightedGradient u), hg] with x hsum hu hr hgrad
    change B.weightedGradient (a • u) x = (a • B.weightedGradient u) x
    rw [hsum, hr, Pi.smul_apply, hu]
    change B.field x (H01_gradient D (a • u) x) = a • B.field x (H01_gradient D u x)
    rw [hgrad, map_smul]

/-- Build the bilinear form through the standard L2 inner product;
Bochner integrability is then inherited from that existing construction. -/
def integratedAction (B : PhysicalMetric D) : RealAction (H01 D) where
  toFun u :=
    { toFun := fun v => inner ℝ (B.weightedGradientLinear u) (H01_gradient D v)
      map_add' := by intro v w; simp only [map_add, inner_add_right]
      map_smul' := by intro a v; simp only [map_smul, inner_smul_right, smul_eq_mul,RingHom.id_apply] }
  map_add' u v := by
    ext w
    simp only [map_add, inner_add_left, LinearMap.add_apply]
    rfl
  map_smul' a u := by
    ext v
    simp only [map_smul, real_inner_smul_left, LinearMap.smul_apply, smul_eq_mul]
    rfl

theorem integrand_integrable (B : PhysicalMetric D) (u v : H01 D) :
    Integrable (fun x => inner ℝ (B.field x (H01_gradient D u x)) (H01_gradient D v x)) volume := by
  apply (L2.integrable_inner (𝕜 := ℝ) (B.weightedGradient u) (H01_gradient D v)).congr
  filter_upwards [B.weightedGradient_coeFn u] with x hx
  exact congrArg (fun z => inner ℝ z (H01_gradient D v x)) hx

theorem integratedAction_eq_integral (B : PhysicalMetric D) (u v : H01 D) :
    B.integratedAction u v = B.integral u v := by
  change inner ℝ (B.weightedGradient u) (H01_gradient D v) = _
  rw [L2.inner_def]
  calc
    _ = ∫ x, inner ℝ (B.field x (H01_gradient D u x)) (H01_gradient D v x) := by
      apply integral_congr_ae
      filter_upwards [B.weightedGradient_coeFn u] with x hx
      exact congrArg (fun z => inner ℝ z (H01_gradient D v x)) hx
    _ = B.integral u v := by
      symm
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      filter_upwards [(H01_zero_outside D u.property).2] with x hx
      intro hxD
      have hzero : H01_gradient D u x = 0 := hx hxD
      rw [hzero, map_zero, inner_zero_left]

theorem integratedAction_coercive (B : PhysicalMetric D) (u : H01 D) :
    B.lower*‖H01_gradient D u‖^2 ≤ B.integratedAction u u := by
  have hbase := (H01_dirichlet_integrable D u u).restrict (s := (D : Set (E d)))
  have hleft := hbase.const_mul B.lower
  have hright := (B.integrand_integrable u u).restrict (s := (D : Set (E d)))
  have hbound : (∫ x in (D : Set (E d)),
      B.lower*inner ℝ (H01_gradient D u x) (H01_gradient D u x)) ≤
      B.integral u u := by
    apply integral_mono_ae hleft hright
    filter_upwards [B.elliptic] with x hx
    simpa only [real_inner_self_eq_norm_sq] using hx (H01_gradient D u x)
  rw [integral_const_mul, ← H01_dirichlet_eq_setIntegral,
    H01_dirichlet_self_eq_norm_gradient_sq] at hbound
  exact hbound.trans_eq (B.integratedAction_eq_integral u u).symm

theorem integratedAction_bounded (B : PhysicalMetric D) (u v : H01 D) :
    |B.integratedAction u v| ≤ B.upper*‖H01_gradient D u‖*‖H01_gradient D v‖ := by
  change |inner ℝ (B.weightedGradient u) (H01_gradient D v)| ≤ _
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (B.weightedGradient_norm_le u) (norm_nonneg _))

/-- The formerly open metric integration leaf is assembled from actual
L2 multiplication, integrability and the integrated ellipticity bound.
This is a general analytic adapter; no instability premise is assumed. -/
theorem sobolevForm_exists (B : PhysicalMetric D) : Nonempty (SobolevForm B) := by
  exact ⟨{
    action := B.integratedAction
    integrable := fun u v => (B.integrand_integrable u v).restrict (s := (D : Set (E d)))
    physical := B.integratedAction_eq_integral
    coercive := B.integratedAction_coercive
    bounded := B.integratedAction_bounded }⟩

def sobolevForm (B : PhysicalMetric D) : SobolevForm B :=
  Classical.choice (sobolevForm_exists B)

def action (B : PhysicalMetric D) : RealAction (H01 D) := B.sobolevForm.action

theorem action_eq_integral (B : PhysicalMetric D) (u v : H01 D) :
    B.action u v = B.integral u v := B.sobolevForm.physical u v

theorem identity_action (u v : H01 D) :
    (identity D).action u v = H01_dirichlet D u v := by
  rw [action_eq_integral,identity_integral]

theorem action_symm (B : PhysicalMetric D) : actionSymmetric B.action := by
  intro u v
  rw [B.action_eq_integral,B.action_eq_integral,B.integral_symm]

theorem action_nonneg (B : PhysicalMetric D) (u : H01 D) : 0 ≤ B.action u u :=
  (mul_nonneg B.lower_pos.le (sq_nonneg _)).trans (B.sobolevForm.coercive u)

def trialAction (B : PhysicalMetric D) (V : Submodule ℝ (H01 D)) : RealAction V :=
  pullAction B.action V.subtype

theorem trialAction_positive (B : PhysicalMetric D) (V : Submodule ℝ (H01 D))
    (hd : 2 ≤ d) (hD : Bornology.IsBounded (D : Set (E d))) :
    actionPositive (B.trialAction V) := by
  intro v hv
  have hv' : (v : H01 D) ≠ 0 := by intro h; exact hv (Subtype.ext h)
  have hg : H01_gradient D (v : H01 D) ≠ 0 := by
    intro h
    apply hv'
    apply H01_gradient_injective hd D hD
    simpa only [map_zero] using h
  have hn : 0 < ‖H01_gradient D (v : H01 D)‖ := norm_pos_iff.mpr hg
  exact (mul_pos B.lower_pos (pow_pos hn 2)).trans_le (B.sobolevForm.coercive v)

def trialLoad (B : PhysicalMetric D) (V : Submodule ℝ (H01 D)) :
    H01 D →ₗ[ℝ] Module.Dual ℝ V where
  toFun u := (B.action u).comp V.subtype
  map_add' u v := by ext z; simp only [map_add,LinearMap.add_apply,LinearMap.comp_apply]
  map_smul' a u := by ext z; simp only [map_smul,LinearMap.smul_apply,LinearMap.comp_apply,RingHom.id_apply]

/-- Invert only the actual positive form on the complete supplied trial
space. The input remains an arbitrary physical H01 datum. -/
def finiteProjection (B : PhysicalMetric D) (V : Submodule ℝ (H01 D))
    [FiniteDimensional ℝ V] (hd : 2 ≤ d) (hD : Bornology.IsBounded (D : Set (E d))) :
    H01 D →ₗ[ℝ] V :=
  (positiveActionEquiv (B.trialAction V) (B.trialAction_positive V hd hD)).symm.toLinearMap.comp
    (B.trialLoad V)

def finiteMetricRitz (B : PhysicalMetric D) (V : Submodule ℝ (H01 D))
    [FiniteDimensional ℝ V] (hd : 2 ≤ d) (hD : Bornology.IsBounded (D : Set (E d))) :
    H01 D →ₗ[ℝ] H01 D := V.subtype.comp (B.finiteProjection V hd hD)

theorem finiteMetricRitz_mem (B : PhysicalMetric D) (V : Submodule ℝ (H01 D))
    [FiniteDimensional ℝ V] (hd : 2 ≤ d) (hD : Bornology.IsBounded (D : Set (E d)))
    (u : H01 D) : B.finiteMetricRitz V hd hD u ∈ V :=
  (B.finiteProjection V hd hD u).property

theorem finiteMetricRitz_variational (B : PhysicalMetric D) (V : Submodule ℝ (H01 D))
    [FiniteDimensional ℝ V] (hd : 2 ≤ d) (hD : Bornology.IsBounded (D : Set (E d)))
    (u : H01 D) (v : V) :
    B.action (B.finiteMetricRitz V hd hD u) v = B.action u v := by
  have h : B.trialAction V (B.finiteProjection V hd hD u) = B.trialLoad V u := by
    simpa only [finiteProjection,LinearMap.comp_apply,positiveActionEquiv_apply] using!
      (positiveActionEquiv (B.trialAction V) (B.trialAction_positive V hd hD)).apply_symm_apply
        (B.trialLoad V u)
  exact congrArg (fun f : Module.Dual ℝ V => f v) h

theorem finiteMetricRitz_integral_variational (B : PhysicalMetric D)
    (V : Submodule ℝ (H01 D)) [FiniteDimensional ℝ V] (hd : 2 ≤ d)
    (hD : Bornology.IsBounded (D : Set (E d))) (u : H01 D) (v : V) :
    B.integral (B.finiteMetricRitz V hd hD u) v = B.integral u v := by
  simpa only [B.action_eq_integral] using B.finiteMetricRitz_variational V hd hD u v

theorem finiteMetricRitz_unique (B : PhysicalMetric D) (V : Submodule ℝ (H01 D))
    [FiniteDimensional ℝ V] (hd : 2 ≤ d) (hD : Bornology.IsBounded (D : Set (E d)))
    (u v : H01 D) (hv : v ∈ V)
    (hvar : ∀ z : V, B.action v z = B.action u z) :
    v = B.finiteMetricRitz V hd hD u := by
  have h : (⟨v,hv⟩ : V) = B.finiteProjection V hd hD u := by
    apply positiveAction_injective (B.trialAction V) (B.trialAction_positive V hd hD)
    ext z
    exact (hvar z).trans (B.finiteMetricRitz_variational V hd hD u z).symm
  exact congrArg Subtype.val h

theorem finiteMetricRitz_reproduces (B : PhysicalMetric D) (V : Submodule ℝ (H01 D))
    [FiniteDimensional ℝ V] (hd : 2 ≤ d) (hD : Bornology.IsBounded (D : Set (E d)))
    (v : V) : B.finiteMetricRitz V hd hD v = v :=
  (B.finiteMetricRitz_unique V hd hD v v v.property (fun _ => rfl)).symm

theorem finiteMetricRitz_identity (V : Submodule ℝ (H01 D))
    [FiniteDimensional ℝ V] (hd : 2 ≤ d) (hD : Bornology.IsBounded (D : Set (E d)))
    (u : H01 D) :
    (identity D).finiteMetricRitz V hd hD u = finiteTrialRitz D V hd hD u := by
  symm
  apply (identity D).finiteMetricRitz_unique V hd hD u _
    (finiteTrialRitz_mem D V hd hD u)
  intro v
  simpa only [identity_action] using finiteTrialRitz_variational D V hd hD u v

/-- A genuine metric variational identity, not the Laplace Ritz map,
converts a complete reaction estimate into its own output lower bound. -/
theorem finiteMetricRitz_reaction (B : PhysicalMetric D) (V : Submodule ℝ (H01 D))
    [FiniteDimensional ℝ V] (hd : 2 ≤ d) (hD : Bornology.IsBounded (D : Set (E d)))
    (supFinite : ∀ v : V, physicalEssentialSup D v ≠ ⊤)
    (z : V) (u : H01 D) (A C : ℝ) (hC : 0 < C)
    (signal : A ≤ B.action u z)
    (reaction : ∀ v : V, |B.action v z| ≤ C*(physicalEssentialSup D v).toReal) :
    physicalEssentialSup D (B.finiteMetricRitz V hd hD u) ≠ ⊤ ∧
      A/C ≤ (physicalEssentialSup D (B.finiteMetricRitz V hd hD u)).toReal := by
  let v := B.finiteProjection V hd hD u
  have hv : B.action (v : H01 D) z = B.action u z :=
    B.finiteMetricRitz_variational V hd hD u z
  have h : A ≤ C*(physicalEssentialSup D (v : H01 D)).toReal := by
    calc
      A ≤ B.action u z := signal
      _ = B.action (v : H01 D) z := hv.symm
      _ ≤ |B.action (v : H01 D) z| := le_abs_self _
      _ ≤ _ := reaction v
  refine ⟨supFinite v, (div_le_iff₀ hC).mpr ?_⟩
  simpa only [mul_comm] using! h

end PhysicalMetric
end RitzPk.Completion
