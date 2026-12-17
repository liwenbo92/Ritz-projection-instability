import RitzPk.Completion.Geometry.HostFiniteDifference

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped NNReal ENNReal Distributions Topology

variable {d : ℕ}

theorem gradient_translated_at {g : E d → ℝ} {x t : E d}
    (hg : DifferentiableAt ℝ g (x+t)) :
    gradient (fun y => g (y+t)) x=gradient g (x+t) := by
  have hD : HasFDerivAt (fun y => g (y+t)) (fderiv ℝ g (x+t)) x := by
    simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using
      hg.hasFDerivAt.comp x ((hasFDerivAt_id x).add_const t)
  simp only [gradient,hD.fderiv]

theorem gradient_sub_at {f g : E d → ℝ} {x : E d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y-g y) x=gradient f x-gradient g x := by
  unfold gradient
  rw [show (fun y => f y-g y) = f-g from rfl, (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv,map_sub]

theorem gradient_mul_at {f g : E d → ℝ} {x : E d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y*g y) x=f x • gradient g x+g x • gradient f x := by
  unfold gradient
  rw [show (fun y => f y*g y) = f*g from rfl, (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv,map_add,map_smul,map_smul]

theorem forwardDifference_gradient_at {g : E d → ℝ} {x t : E d}
    (hx : DifferentiableAt ℝ g x) (hxt : DifferentiableAt ℝ g (x+t)) :
    gradient (forwardDifference g t) x=gradient g (x+t)-gradient g x := by
  have hshift : DifferentiableAt ℝ (fun y => g (y+t)) x :=
    hxt.comp x ((differentiableAt_id).add_const t)
  unfold forwardDifference
  rw [gradient_sub_at hshift hx,gradient_translated_at hxt]

theorem backwardDifference_gradient_ae {f : E d → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) (t : E d) :
    gradient (backwardDifference f t) =ᵐ[volume]
      (fun x => gradient f (x-t)-gradient f x) := by
  have hshift := (measurePreserving_add_right (volume : Measure (E d)) (-t)).quasiMeasurePreserving.ae (hf.ae_differentiableAt (μ := volume))
  filter_upwards [hf.ae_differentiableAt (μ := volume),hshift] with x hx hxt
  simpa only [backwardDifference,forwardDifference,sub_eq_add_neg] using!
    forwardDifference_gradient_at hx hxt

theorem cutoffDifference_gradient_ae {χ g : E d → ℝ} {L : ℝ≥0}
    (hχ : Differentiable ℝ χ) (hg : LipschitzWith L g) (t : E d) :
    gradient (cutoffDifference χ g t) =ᵐ[volume]
      (fun x => (χ x)^2 • (gradient g (x+t)-gradient g x)+
        (2*χ x*forwardDifference g t x) • gradient χ x) := by
  have hshift := (measurePreserving_add_right (volume : Measure (E d)) t).quasiMeasurePreserving.ae (hg.ae_differentiableAt (μ := volume))
  filter_upwards [hg.ae_differentiableAt (μ := volume),hshift] with x hx hxt
  have hd : DifferentiableAt ℝ (forwardDifference g t) x :=
    (hxt.comp x (differentiableAt_id.add_const t)).sub hx
  have hsq : gradient (fun y => (χ y)^2) x=(2*χ x) • gradient χ x := by
    simp only [pow_two]
    rw [gradient_mul_at (hχ x) (hχ x)]
    module
  unfold cutoffDifference
  rw [gradient_mul_at (f := fun y => (χ y)^2) ((hχ x).pow 2) hd,hsq,
    forwardDifference_gradient_at hx hxt,smul_smul]
  congr 1
  congr 1
  ring

theorem compactSourceH01_gradient_ae {f : E d → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) (hs : HasCompactSupport f)
    (Ω : TopologicalSpace.Opens (E d)) (hin : tsupport f⊆(Ω : Set (E d))) :
    (H01_gradient Ω (compactSourceH01 hf hs Ω hin) : E d → E d)
      =ᵐ[volume] gradient f :=
  MemLp.coeFn_toLp (RitzMain.Analysis.WeakGradient.compact_lipschitz_memLp_gradient hf hs 2)

theorem memLp_inner_integrable {A B : E d → E d}
    (hA : MemLp A 2 volume) (hB : MemLp B 2 volume) :
    Integrable (fun x => inner ℝ (A x) (B x)) volume := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hA.toLp A) (hB.toLp B)).congr
  filter_upwards [hA.coeFn_toLp,hB.coeFn_toLp] with x hx hy
  rw [hx,hy]

/-- Literal Lebesgue translation. No differentiability, compactness or
integrability assumption is needed merely to transport this integral. -/
theorem integral_translated_inner (A B : E d → E d) (t : E d) :
    (∫ x : E d, inner ℝ (A x) (B (x-t)))=
      ∫ x : E d, inner ℝ (A (x+t)) (B x) := by
  have he := integral_add_right_eq_self (μ := volume)
    (fun x : E d => inner ℝ (A x) (B (x-t))) t
  simpa only [add_sub_cancel_right] using he.symm

/-- The actual full H01 pairing is the forward difference of the dual
gradient against the cutoff source gradient. Only the source is compact. -/
theorem backwardDifference_dirichlet
    {f : E d → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f)
    (hs : HasCompactSupport f) (t : E d)
    (Ω : TopologicalSpace.Opens (E d))
    (hin : tsupport (backwardDifference f t)⊆(Ω : Set (E d))) (z : H01 Ω) :
    H01_dirichlet Ω
      (compactSourceH01 (backwardDifference_lipschitz hf t)
        (backwardDifference_compact hs t) Ω hin) z=
      ∫ x : E d, inner ℝ (H01_gradient Ω z (x+t)-H01_gradient Ω z x)
        (gradient f x) := by
  let A : E d → E d := H01_gradient Ω z
  let B : E d → E d := gradient f
  have hA : MemLp A 2 volume := Lp.memLp (H01_gradient Ω z)
  have hB : MemLp B 2 volume := RitzMain.Analysis.WeakGradient.compact_lipschitz_memLp_gradient hf hs 2
  have hAm : MemLp (fun x => A (x+t)) 2 volume :=
    hA.comp_measurePreserving (measurePreserving_add_right volume t)
  have hBm : MemLp (fun x => B (x-t)) 2 volume := by
    simpa only [sub_eq_add_neg] using!
      hB.comp_measurePreserving (measurePreserving_add_right volume (-t))
  rw [H01_dirichlet_eq_integral]
  calc
    _ = ∫ x : E d, inner ℝ (A x) (B (x-t)-B x) := by
      apply integral_congr_ae
      filter_upwards [compactSourceH01_gradient_ae (backwardDifference_lipschitz hf t)
        (backwardDifference_compact hs t) Ω hin,
        backwardDifference_gradient_ae hf t] with x hx hd
      rw [hx,hd,real_inner_comm]
    _ = (∫ x : E d, inner ℝ (A x) (B (x-t)))-
        ∫ x : E d, inner ℝ (A x) (B x) := by
      simp_rw [inner_sub_right]
      exact integral_sub (memLp_inner_integrable hA hBm) (memLp_inner_integrable hA hB)
    _ = (∫ x : E d, inner ℝ (A (x+t)) (B x))-
        ∫ x : E d, inner ℝ (A x) (B x) := by
      rw [integral_translated_inner]
    _ = ∫ x : E d, inner ℝ (A (x+t)-A x) (B x) := by
      simp_rw [inner_sub_left]
      exact (integral_sub (memLp_inner_integrable hAm hB)
        (memLp_inner_integrable hA hB)).symm

def cutoffGradientDifference (χ g : E d → ℝ) (t : E d) : E d → E d :=
  fun x => χ x • (gradient g (x+t)-gradient g x)

def cutoffValueGradient (χ g : E d → ℝ) (t : E d) : E d → E d :=
  fun x => forwardDifference g t x • gradient χ x

theorem cutoffDifference_gradient_parts {χ g : E d → ℝ} {L : ℝ≥0}
    (hχ : Differentiable ℝ χ) (hg : LipschitzWith L g) (t : E d) :
    gradient (cutoffDifference χ g t) =ᵐ[volume]
      (fun x => χ x • (cutoffGradientDifference χ g t x+
        (2:ℝ) • cutoffValueGradient χ g t x)) := by
  filter_upwards [cutoffDifference_gradient_ae hχ hg t] with x hx
  rw [hx]
  simp only [cutoffGradientDifference,cutoffValueGradient,smul_add,smul_smul]
  module

/-- The square and cross term come from the same actual source and
the same entire dual. In particular, the second term is not dropped. -/
theorem localizedDifference_dirichlet
    {χ g : E d → ℝ} {K L : ℝ≥0}
    (hχ : LipschitzWith K χ) (hχdiff : Differentiable ℝ χ)
    (hχcomp : HasCompactSupport χ) (hg : LipschitzWith L g)
    (hcap : ∀ x, |χ x|≤1) (t : E d)
    (Ω : TopologicalSpace.Opens (E d))
    (hin : tsupport (localizedDifference χ g t)⊆(Ω : Set (E d))) (z : H01 Ω)
    (hmatch : ∀ᵐ x ∂volume, x∈tsupport χ →
      H01_gradient Ω z x=gradient g x ∧
      H01_gradient Ω z (x+t)=gradient g (x+t)) :
    H01_dirichlet Ω
      (compactSourceH01 (localizedDifference_lipschitz hχ hg hcap t)
        (localizedDifference_compact hχcomp g t) Ω hin) z=
      ∫ x : E d, ‖cutoffGradientDifference χ g t x‖^2+
        2*inner ℝ (cutoffGradientDifference χ g t x) (cutoffValueGradient χ g t x) := by
  refine (backwardDifference_dirichlet (cutoffDifference_lipschitz hχ hg hcap t)
    (cutoffDifference_compact hχcomp g t) t Ω hin z).trans ?_
  apply integral_congr_ae
  filter_upwards [cutoffDifference_gradient_parts hχdiff hg t,hmatch] with x hx hm
  rw [hx]
  by_cases hzero : χ x=0
  · simp only [cutoffGradientDifference,hzero,zero_smul,inner_zero_right,norm_zero,
      zero_pow (by decide : 2≠0),inner_zero_left,mul_zero,add_zero]
  · obtain ⟨hz,hzt⟩ := hm (subset_tsupport χ hzero)
    rw [hz,hzt,← real_inner_self_eq_norm_sq]
    simp only [cutoffGradientDifference,cutoffValueGradient,
      inner_add_right,real_inner_smul_left,real_inner_smul_right]
    ring

end RitzPk.Completion.Geometry.Host
