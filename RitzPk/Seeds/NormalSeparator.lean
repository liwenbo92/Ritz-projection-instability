import RitzPk.Seeds.NormalGap
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
set_option autoImplicit false
namespace RitzPk

variable {H X : Type*} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
  [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]

/-- For a symmetric PSD form its algebraic linear-map kernel is exactly
its zero-energy set. This identifies the material kernel used below. -/
theorem action_self_zero_iff_mem_ker (N : RealAction H)
    (hs : actionSymmetric N) (hp : actionPSD N) (v : H) :
    N v v = 0 ↔ v ∈ LinearMap.ker N := by
  constructor
  · intro hv
    change N v = 0
    ext w
    have h := action_cauchy_sq N hs hp v w
    rw [hv,zero_mul] at h
    change N v w = 0
    nlinarith [sq_nonneg (N v w)]
  · intro hv
    have h := congrArg (fun f : Module.Dual ℝ H => f v)
      (show N v = 0 from hv)
    simpa using h

/-- A complete fixed separator is obtained from the actual kernel-image
exclusion. There is no assumption e ∈ range A. -/
theorem normal_separator_exists (N : RealAction H) (hs : actionSymmetric N)
    (hp : actionPSD N) (A : H →ₗ[ℝ] X) (e : X)
    (he : e ∉ (LinearMap.ker N).map A) :
    ∃ f : Module.Dual ℝ X, ∃ Cf : ℝ,
      f e = 1 ∧ 0 ≤ Cf ∧ ∀ v : H, (f (A v))^2 ≤ Cf*N v v := by
  classical
  obtain ⟨f₀,hf₀,hzero⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem he (by infer_instance)
  let f : Module.Dual ℝ X := (f₀ e)⁻¹ • f₀
  have hfe : f e = 1 := by simp [f,hf₀]
  have hkill : f.comp A ∈ (LinearMap.ker N).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    change ∀ v ∈ LinearMap.ker N, f (A v) = 0
    intro v hv
    have hm : f₀ (A v) ∈ ((LinearMap.ker N).map A).map f₀ :=
      ⟨A v,⟨v,hv,rfl⟩,rfl⟩
    rw [hzero] at hm
    have hz : f₀ (A v) = 0 := hm
    simp [f,hz]
  rw [LinearMap.dualAnnihilator_ker_eq_range_flip] at hkill
  obtain ⟨u,hu⟩ := hkill
  refine ⟨f,N u u,hfe,hp u,?_⟩
  intro v
  have huv : N v u = f (A v) :=
    congrArg (fun l : Module.Dual ℝ H => l v) hu
  simpa only [huv,mul_comm] using action_cauchy_sq N hs hp v u

def energyDualVector (S : RealAction X) (hS : actionPositive S)
    (f : Module.Dual ℝ X) : X := (positiveActionEquiv S hS).symm f

def energyDualSquare (S : RealAction X) (hS : actionPositive S)
    (f : Module.Dual ℝ X) : ℝ :=
  S (energyDualVector S hS f) (energyDualVector S hS f)

theorem energyDualVector_pairing (S : RealAction X) (hS : actionPositive S)
    (f : Module.Dual ℝ X) (x : X) : S (energyDualVector S hS f) x = f x := by
  have h := (positiveActionEquiv S hS).apply_symm_apply f
  simpa only [energyDualVector,positiveActionEquiv_apply] using
    congrArg (fun l : Module.Dual ℝ X => l x) h

theorem energyDualSquare_pos (S : RealAction X) (hS : actionPositive S)
    (f : Module.Dual ℝ X) (hf : f ≠ 0) : 0 < energyDualSquare S hS f := by
  apply hS
  intro hz
  apply hf
  ext x
  rw [← energyDualVector_pairing S hS f x,hz,map_zero] <;> rfl

def energyNormalizedRow (S : RealAction X) (hS : actionPositive S)
    (f : Module.Dual ℝ X) : Module.Dual ℝ X :=
  (Real.sqrt (energyDualSquare S hS f))⁻¹ • f

def energyNormalizedVector (S : RealAction X) (hS : actionPositive S)
    (f : Module.Dual ℝ X) : X :=
  (Real.sqrt (energyDualSquare S hS f))⁻¹ • energyDualVector S hS f

theorem energyNormalized_pairing (S : RealAction X) (hS : actionPositive S)
    (f : Module.Dual ℝ X) (x : X) :
    S (energyNormalizedVector S hS f) x = energyNormalizedRow S hS f x := by
  simp only [energyNormalizedVector,energyNormalizedRow,map_smul,
    LinearMap.smul_apply,smul_eq_mul,energyDualVector_pairing]

theorem energyNormalized_inverse_square (S : RealAction X) (hS : actionPositive S)
    (f : Module.Dual ℝ X) (hf : f ≠ 0) :
    ((Real.sqrt (energyDualSquare S hS f))⁻¹)^2*energyDualSquare S hS f = 1 := by
  have hD := energyDualSquare_pos S hS f hf
  rw [inv_pow, Real.sq_sqrt hD.le, inv_mul_cancel₀ hD.ne']

theorem energyNormalizedVector_unit (S : RealAction X) (hS : actionPositive S)
    (f : Module.Dual ℝ X) (hf : f ≠ 0) :
    S (energyNormalizedVector S hS f) (energyNormalizedVector S hS f) = 1 := by
  unfold energyNormalizedVector
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  rw [← mul_assoc, ← sq]
  exact energyNormalized_inverse_square S hS f hf

/-- The row has intrinsic dual-energy norm exactly one: it is bounded
by S on every vector, and attains one on an S-unit vector. -/
theorem energyNormalizedRow_unit (S : RealAction X) (hs : actionSymmetric S)
    (hS : actionPositive S) (f : Module.Dual ℝ X) (hf : f ≠ 0) :
    (∀ x, (energyNormalizedRow S hS f x)^2 ≤ S x x) ∧
      ∃ v : X, S v v = 1 ∧ energyNormalizedRow S hS f v = 1 := by
  have hu := energyNormalizedVector_unit S hS f hf
  refine ⟨?_,energyNormalizedVector S hS f,hu,?_⟩
  · intro x
    have h := action_cauchy_sq S hs (actionPositive_psd S hS)
      (energyNormalizedVector S hS f) x
    simpa only [energyNormalized_pairing,hu,one_mul] using h
  · rw [← energyNormalized_pairing]
    exact hu

/-- The lower dual norm comes from f(e)=1 and the cheap-root trial
bound. It is valid separately for each positive S, even if S degenerates
in fixed material coordinates as the compression parameter tends to zero. -/
theorem energyDualSquare_lower (S : RealAction X) (hs : actionSymmetric S)
    (hS : actionPositive S) (f : Module.Dual ℝ X) (e : X) (Ce : ℝ)
    (hfe : f e = 1) (he : S e e ≤ Ce) : 1 ≤ energyDualSquare S hS f*Ce := by
  have hp := actionPositive_psd S hS
  have h := action_cauchy_sq S hs hp (energyDualVector S hS f) e
  rw [energyDualVector_pairing,hfe,one_pow] at h
  have hm := mul_le_mul_of_nonneg_left he (hp (energyDualVector S hS f))
  exact h.trans hm

theorem normalized_normalResidual_row (N : RealAction H) (A : H →ₗ[ℝ] X)
    (U : X →ₗ[ℝ] H) (M : Module.End ℝ X) (S : RealAction X)
    (hs : actionSymmetric S) (hS : actionPositive S) (f : Module.Dual ℝ X)
    (e : X) (W h Cf Ce : ℝ) (hh : 0 ≤ h) (hCf : 0 ≤ Cf)
    (hfe : f e = 1) (he : S e e ≤ Ce)
    (hsep : ∀ v, (f (A v))^2 ≤ Cf*N v v)
    (hidentity : ∀ x, A (U x) = M x-W • x)
    (hnormal : ∀ x, N (U x) (U x) ≤ h*S x x) (x : X) :
    (energyNormalizedRow S hS f (M x-W • x))^2 ≤ Cf*Ce*h*S x x := by
  have hf : f ≠ 0 := by intro hz; rw [hz] at hfe; norm_num at hfe
  have hD := energyDualSquare_pos S hS f hf
  have hi := energyNormalized_inverse_square S hS f hf
  have hl := energyDualSquare_lower S hs hS f e Ce hfe he
  let q : ℝ := ((Real.sqrt (energyDualSquare S hS f))⁻¹)^2
  have hq : 0 ≤ q := sq_nonneg _
  have hqCe : q ≤ Ce := by
    have hmul := mul_le_mul_of_nonneg_left hl hq
    change q*1 ≤ q*(energyDualSquare S hS f*Ce) at hmul
    have hunit : q*energyDualSquare S hS f = 1 := hi
    rw [← mul_assoc,hunit,one_mul,mul_one] at hmul
    exact hmul
  have hr := normalResidual_row N A U M S f W h Cf hCf hsep hidentity hnormal x
  have hscaled := mul_le_mul_of_nonneg_left hr hq
  have hbudget := mul_le_mul_of_nonneg_right hqCe
    (mul_nonneg (mul_nonneg hCf hh) (actionPositive_psd S hS x))
  change ((Real.sqrt (energyDualSquare S hS f))⁻¹*f (M x-W • x))^2 ≤ _
  rw [mul_pow]
  change q*(f (M x-W • x))^2 ≤ _
  nlinarith only [hscaled,hbudget]

/-- The zero-defect case gives an actual real eigenvector by finite
dimensionality, rather than only a nonzero left row. -/
theorem eigenvector_of_exact_left_row (M : Module.End ℝ X) (W : ℝ)
    (f : Module.Dual ℝ X) (e : X) (hfe : f e = 1)
    (hrow : ∀ x, f (M x-W • x) = 0) :
    ∃ x : X, x ≠ 0 ∧ M x = W • x := by
  classical
  let T : Module.End ℝ X := M-W • LinearMap.id
  have hni : ¬ Function.Injective T := by
    intro hi
    let E := LinearEquiv.ofInjectiveOfFinrankEq T hi (by rfl)
    have ht : T (E.symm e) = e := E.apply_symm_apply e
    have hh := hrow (E.symm e)
    change f (T (E.symm e)) = 0 at hh
    rw [ht,hfe] at hh
    norm_num at hh
  change ¬ ∀ u v, T u = T v → u = v at hni
  push Not at hni
  obtain ⟨u,v,huv,hne⟩ := hni
  refine ⟨u-v,sub_ne_zero.mpr hne,?_⟩
  have hz : T (u-v) = 0 := by rw [map_sub,huv,sub_self]
  change M (u-v)-W • (u-v) = 0 at hz
  exact sub_eq_zero.mp hz

end RitzPk
