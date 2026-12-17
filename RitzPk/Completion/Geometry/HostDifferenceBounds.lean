import RitzPk.Completion.Geometry.HostDifferencePairing

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped NNReal ENNReal Distributions Topology

variable {d : ℕ}

def physicalL2Size (A : E d → E d) : ℝ := Real.sqrt (∫ x : E d, ‖A x‖^2)

theorem physicalL2Size_nonneg (A : E d → E d) : 0≤physicalL2Size A :=
  Real.sqrt_nonneg _

theorem physicalL2Size_sq (A : E d → E d) :
    (physicalL2Size A)^2=∫ x : E d, ‖A x‖^2 :=
  Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))

theorem toLp_norm_physicalL2Size {A : E d → E d} (hA : MemLp A 2 volume) :
    ‖hA.toLp A‖=physicalL2Size A := by
  rw [physicalL2Size,← norm_toLp_two_sq_eq_integral hA,
    Real.sqrt_sq (norm_nonneg _)]

theorem physicalL2Size_congr_ae {A B : E d → E d} (he : A=ᵐ[volume] B) :
    physicalL2Size A=physicalL2Size B := by
  apply congrArg Real.sqrt
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

theorem physicalL2Size_mono {A B : E d → E d}
    (hA : MemLp A 2 volume) (hB : MemLp B 2 volume)
    (hb : ∀ᵐ x ∂volume, ‖A x‖≤‖B x‖) : physicalL2Size A≤physicalL2Size B := by
  rw [← toLp_norm_physicalL2Size hA,← toLp_norm_physicalL2Size hB]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hA.coeFn_toLp,hB.coeFn_toLp,hb] with x hx hy hb
  rwa [hx,hy]

theorem physicalL2Size_mul_bound {A B : E d → E d}
    (hA : MemLp A 2 volume) (hB : MemLp B 2 volume) {c : ℝ}
    (hb : ∀ᵐ x ∂volume, ‖A x‖≤c*‖B x‖) :
    physicalL2Size A≤c*physicalL2Size B := by
  rw [← toLp_norm_physicalL2Size hA,← toLp_norm_physicalL2Size hB]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hA.coeFn_toLp,hB.coeFn_toLp,hb] with x hx hy hb
  rwa [hx,hy]

theorem physicalL2Size_add {A B : E d → E d}
    (hA : MemLp A 2 volume) (hB : MemLp B 2 volume) :
    physicalL2Size (A+B)≤physicalL2Size A+physicalL2Size B := by
  rw [← toLp_norm_physicalL2Size (hA.add hB),MemLp.toLp_add hA hB,
    ← toLp_norm_physicalL2Size hA,← toLp_norm_physicalL2Size hB]
  exact norm_add_le _ _

theorem physicalL2Size_sub {A B : E d → E d}
    (hA : MemLp A 2 volume) (hB : MemLp B 2 volume) :
    physicalL2Size (A-B)≤physicalL2Size A+physicalL2Size B := by
  rw [← toLp_norm_physicalL2Size (hA.sub hB),MemLp.toLp_sub hA hB,
    ← toLp_norm_physicalL2Size hA,← toLp_norm_physicalL2Size hB]
  exact norm_sub_le _ _

theorem physicalL2Size_const_smul {A : E d → E d} (hA : MemLp A 2 volume) (c : ℝ) :
    physicalL2Size (c • A)=|c| *physicalL2Size A := by
  rw [← toLp_norm_physicalL2Size (hA.const_smul c),MemLp.toLp_const_smul c hA,
    norm_smul,Real.norm_eq_abs,toLp_norm_physicalL2Size hA]

theorem physicalL2Size_translated (A : E d → E d) (t : E d) :
    physicalL2Size (fun x => A (x+t))=physicalL2Size A := by
  unfold physicalL2Size
  rw [integral_add_right_eq_self (fun x : E d => ‖A x‖^2) t]

theorem gradient_measurable (g : E d → ℝ) : Measurable (gradient g) :=
  (InnerProductSpace.toDual ℝ (E d)).symm.continuous.measurable.comp
    (measurable_fderiv ℝ g)

theorem gradient_lipschitz_bound {g : E d → ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) (x : E d) : ‖gradient g x‖≤(L : ℝ) := by
  simpa only [gradient,LinearIsometryEquiv.norm_map] using
    norm_fderiv_le_of_lipschitz ℝ hg (x₀ := x)

theorem cutoffGradientDifference_memLp {χ g : E d → ℝ} {K L : ℝ≥0}
    (hχ : LipschitzWith K χ) (hs : HasCompactSupport χ)
    (hg : LipschitzWith L g) (hcap : ∀ x, |χ x|≤1) (t : E d) :
    MemLp (cutoffGradientDifference χ g t) 2 volume := by
  have hcomp : HasCompactSupport (cutoffGradientDifference χ g t) := hs.smul_right
  have hm : Measurable (cutoffGradientDifference χ g t) :=
    hχ.continuous.measurable.smul
      (((gradient_measurable g).comp (continuous_id.add continuous_const).measurable).sub (gradient_measurable g))
  apply hcomp.memLp_of_bound hm.aestronglyMeasurable (2*(L : ℝ))
  apply Eventually.of_forall
  intro x
  rw [cutoffGradientDifference,norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ ‖gradient g (x+t)-gradient g x‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (hcap x)
    _ ≤ ‖gradient g (x+t)‖+‖gradient g x‖ := norm_sub_le _ _
    _ ≤ 2*(L : ℝ) := by
      have ha := gradient_lipschitz_bound hg (x+t)
      have hb := gradient_lipschitz_bound hg x
      linarith

theorem cutoffValueGradient_memLp {χ g : E d → ℝ} {K L : ℝ≥0}
    (hχ : LipschitzWith K χ) (hs : HasCompactSupport χ)
    (hg : LipschitzWith L g) (t : E d) :
    MemLp (cutoffValueGradient χ g t) 2 volume := by
  have hgrad := RitzMain.Analysis.WeakGradient.compact_lipschitz_memLp_gradient hχ hs 2
  apply (hgrad.const_smul ((L : ℝ)*‖t‖)).of_le
    ((forwardDifference_lipschitz hg t).continuous.aestronglyMeasurable.smul hgrad.1)
  apply Eventually.of_forall
  intro x
  simp only [cutoffValueGradient,Pi.smul_apply',Pi.smul_apply,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg L.coe_nonneg (norm_nonneg t))]
  exact mul_le_mul_of_nonneg_right (forwardDifference_bound hg t x) (norm_nonneg (gradient χ x))

theorem cutoffValueGradient_size {χ g : E d → ℝ} {K L : ℝ≥0}
    (hχ : LipschitzWith K χ) (hs : HasCompactSupport χ)
    (hg : LipschitzWith L g) (t : E d) :
    physicalL2Size (cutoffValueGradient χ g t)≤
      ((L : ℝ)*‖t‖)*physicalL2Size (gradient χ) := by
  apply physicalL2Size_mul_bound (cutoffValueGradient_memLp hχ hs hg t)
    (RitzMain.Analysis.WeakGradient.compact_lipschitz_memLp_gradient hχ hs 2)
  apply Eventually.of_forall
  intro x
  rw [cutoffValueGradient,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (forwardDifference_bound hg t x) (norm_nonneg (gradient χ x))

theorem compactSourceH01_gradient_size {f : E d → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) (hs : HasCompactSupport f)
    (Ω : TopologicalSpace.Opens (E d)) (hin : tsupport f⊆(Ω : Set (E d))) :
    ‖H01_gradient Ω (compactSourceH01 hf hs Ω hin)‖=physicalL2Size (gradient f) :=
  toLp_norm_physicalL2Size (RitzMain.Analysis.WeakGradient.compact_lipschitz_memLp_gradient hf hs 2)

theorem backwardDifference_gradient_size {f : E d → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) (hs : HasCompactSupport f) (t : E d) :
    physicalL2Size (gradient (backwardDifference f t))≤
      2*physicalL2Size (gradient f) := by
  have hgrad := RitzMain.Analysis.WeakGradient.compact_lipschitz_memLp_gradient hf hs 2
  have hshift : MemLp (fun x => gradient f (x-t)) 2 volume := by
    simpa only [sub_eq_add_neg] using!
      hgrad.comp_measurePreserving (measurePreserving_add_right volume (-t))
  rw [physicalL2Size_congr_ae (backwardDifference_gradient_ae hf t)]
  calc
    _ ≤ physicalL2Size (fun x => gradient f (x-t))+physicalL2Size (gradient f) :=
      physicalL2Size_sub hshift hgrad
    _ = 2*physicalL2Size (gradient f) := by
      rw [show (fun x => gradient f (x-t))=(fun x => gradient f (x+(-t))) by
        funext x; rw [sub_eq_add_neg],physicalL2Size_translated]
      ring

theorem cutoffDifference_gradient_size {χ g : E d → ℝ} {K L : ℝ≥0}
    (hχ : LipschitzWith K χ) (hχdiff : Differentiable ℝ χ)
    (hs : HasCompactSupport χ) (hg : LipschitzWith L g)
    (hcap : ∀ x, |χ x|≤1) (t : E d) :
    physicalL2Size (gradient (cutoffDifference χ g t))≤
      physicalL2Size (cutoffGradientDifference χ g t)+
        2*((L : ℝ)*‖t‖)*physicalL2Size (gradient χ) := by
  let A := cutoffGradientDifference χ g t
  let B := cutoffValueGradient χ g t
  have hA := cutoffGradientDifference_memLp hχ hs hg hcap t
  have hB := cutoffValueGradient_memLp hχ hs hg t
  have hf := RitzMain.Analysis.WeakGradient.compact_lipschitz_memLp_gradient
    (cutoffDifference_lipschitz hχ hg hcap t) (cutoffDifference_compact hs g t) 2
  have hmain : physicalL2Size (gradient (cutoffDifference χ g t))≤
      physicalL2Size (A+(2:ℝ) • B) := by
    apply physicalL2Size_mono hf (hA.add (hB.const_smul (2:ℝ)))
    filter_upwards [cutoffDifference_gradient_parts hχdiff hg t] with x hx
    rw [hx,norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hcap x)
  have hbsize := cutoffValueGradient_size hχ hs hg t
  calc
    _ ≤ physicalL2Size (A+(2:ℝ) • B) := hmain
    _ ≤ physicalL2Size A+physicalL2Size ((2:ℝ) • B) :=
      physicalL2Size_add hA (hB.const_smul (2:ℝ))
    _ = physicalL2Size A+2*physicalL2Size B := by
      rw [physicalL2Size_const_smul (A := B) hB]
      norm_num
    _ ≤ physicalL2Size A+2*((L : ℝ)*‖t‖)*physicalL2Size (gradient χ) := by
      dsimp [B] at hbsize ⊢
      linarith

/-- Both budgets refer to one actual source. The lower pairing bound
comes from Cauchy--Schwarz on the retained cutoff term, and the energy
bound from translation plus the product rule. -/
theorem localizedDifference_estimates
    {χ g : E d → ℝ} {K L : ℝ≥0}
    (hχ : LipschitzWith K χ) (hχdiff : Differentiable ℝ χ)
    (hs : HasCompactSupport χ) (hg : LipschitzWith L g)
    (hcap : ∀ x, |χ x|≤1) (t : E d)
    (Ω : TopologicalSpace.Opens (E d))
    (hin : tsupport (localizedDifference χ g t)⊆(Ω : Set (E d))) (z : H01 Ω)
    (hmatch : ∀ᵐ x ∂volume, x∈tsupport χ →
      H01_gradient Ω z x=gradient g x ∧
      H01_gradient Ω z (x+t)=gradient g (x+t)) :
    let X := physicalL2Size (cutoffGradientDifference χ g t)
    let Y := ((L : ℝ)*‖t‖)*physicalL2Size (gradient χ)
    let u := compactSourceH01 (localizedDifference_lipschitz hχ hg hcap t)
      (localizedDifference_compact hs g t) Ω hin
    X^2-2*X*Y≤H01_dirichlet Ω u z ∧
      ‖H01_gradient Ω u‖≤2*X+4*Y := by
  let A := cutoffGradientDifference χ g t
  let B := cutoffValueGradient χ g t
  have hA := cutoffGradientDifference_memLp hχ hs hg hcap t
  have hB := cutoffValueGradient_memLp hχ hs hg t
  have hinner : (∫ x : E d, inner ℝ (A x) (B x))=
      inner ℝ (hA.toLp A) (hB.toLp B) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hA.coeFn_toLp,hB.coeFn_toLp] with x hx hy
    rw [hx,hy]
  constructor
  · have he := localizedDifference_dirichlet hχ hχdiff hs hg hcap t Ω hin z hmatch
    have hiA := (memLp_two_iff_integrable_sq_norm hA.1).mp hA
    have hiB := (memLp_inner_integrable hA hB).const_mul 2
    change _=∫ x : E d, ‖A x‖^2+2*inner ℝ (A x) (B x) at he
    rw [integral_add hiA hiB,integral_const_mul,hinner,
      ← physicalL2Size_sq A] at he
    have hcs := abs_real_inner_le_norm (hA.toLp A) (hB.toLp B)
    rw [toLp_norm_physicalL2Size hA,toLp_norm_physicalL2Size hB] at hcs
    have hlo := (abs_le.mp hcs).1
    have hbsize := cutoffValueGradient_size hχ hs hg t
    have hprod := mul_le_mul_of_nonneg_left hbsize (physicalL2Size_nonneg A)
    dsimp [A,B] at he hlo hprod ⊢
    nlinarith
  · rw [compactSourceH01_gradient_size]
    have hback := backwardDifference_gradient_size
      (cutoffDifference_lipschitz hχ hg hcap t) (cutoffDifference_compact hs g t) t
    have hfront := cutoffDifference_gradient_size hχ hχdiff hs hg hcap t
    dsimp [localizedDifference]
    linarith

end RitzPk.Completion.Geometry.Host
