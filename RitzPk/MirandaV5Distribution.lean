import RitzPk.MirandaV5Entries
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace RitzPk.PlanarV5.Regular
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory Metric InnerProductSpace
open scoped Classical Topology Distributions ContDiff ENNReal
local notation "V" => E 2
local notation "B" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => RitzPk.directional
local notation "lap" => RitzPk.polynomialLaplacian
variable {Ω : TopologicalSpace.Opens V} {f g : V → ℝ} {x : V}

namespace Polygon
variable {ι : Type} (P : Polygon Ω ι) {h : ℝ}
local notation "K" => closure (Ω : Set V)

variable {F : V → V}
local notation "e₀" => B (0 : Fin 2)
local notation "e₁" => B (1 : Fin 2)
local notation "μ" => volume.restrict (Ω : Set V)

def WeakHessian (u : H01 Ω) (H : MatrixL2 Ω) :=
  ∀ (i j : Fin 2) (φ : TestFunction Ω ℝ ⊤),
    (∫ x in (Ω : Set V), inner ℝ (H01_gradient Ω u x) (B j) * D (B i) (φ : V → ℝ) x) =
      -(∫ x in (Ω : Set V), H i j x * φ x)

theorem test_identity (i j : Fin 2) (φ : TestFunction Ω ℝ ⊤) (s : SmoothData Ω)
    {H : MatrixL2 Ω} (hH : Entries s.f H) :
    (∫ x in (Ω : Set V), inner ℝ (H01_gradient Ω s.u x) (B j) * D (B i) (φ : V → ℝ) x) =
      -(∫ x in (Ω : Set V), H i j x * φ x) := by
  let ψ : TestFunction (⊤ : TopologicalSpace.Opens V) ℝ ⊤ :=
    ⟨φ,φ.contDiff,φ.hasCompactSupport,by intro x hx; trivial⟩
  have h1 : (∫ x in (Ω : Set V), inner ℝ (H01_gradient Ω s.u x) (B j) * D (B i) (φ : V → ℝ) x) =
      ∫ x, D (B j) s.f x * D (B i) (φ : V → ℝ) x := by
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s:=(Ω : Set V))
      (fun x hx => ?_))
    · apply integral_congr_ae
      filter_upwards [s.grad] with x h
      rw [h,inner_gradient_left]
      rfl
    · have hn : x ∉ tsupport (φ : V → ℝ) := fun h => hx (φ.tsupport_subset h)
      simp [directional,fderiv_of_notMem_tsupport ℝ hn]
  have h2 : (∫ x in (Ω : Set V), H i j x * φ x) = ∫ x, D (B i) (D (B j) s.f) x * φ x := by
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s:=(Ω : Set V))
      (fun x hx => ?_))
    · apply integral_congr_ae
      filter_upwards [hH i j] with x h
      rw [h]
    · have hn : x ∉ tsupport (φ : V → ℝ) := fun h => hx (φ.tsupport_subset h)
      simp [image_eq_zero_of_notMem_tsupport hn]
  rw [h1,h2]
  simpa only [directional,inner_gradient_left,ψ] using!
    smooth_integral_gradient_test (D (B j) s.f) ((smoothD s.smooth _).of_le (by simp)) ψ (B i)

theorem vector_pair (i j : Fin 2) (φ : TestFunction Ω ℝ ⊤) :
    ∃ p : Lp V 2 μ, ∀ u : H01 Ω, inner ℝ (restrictL2 (Ω : Set V) (H01_gradient Ω u)) p =
      ∫ x in (Ω : Set V), inner ℝ (H01_gradient Ω u x) (B j) * D (B i) (φ : V → ℝ) x := by
  let a := D (B i) (φ : V → ℝ)
  have hc : Continuous a := (smoothD (φ.contDiff.of_le (by simp)) (B i)).continuous
  have hp : MemLp (fun x => a x • B j) 2 μ :=
    (hc.smul (continuous_const (y:=B j))).memLp_of_hasCompactSupport
      ((compactD φ.hasCompactSupport (B i)).smul_right)
  refine ⟨hp.toLp _,?_⟩
  intro u
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hp.coeFn_toLp,restrictL2_coeFn (Ω : Set V) (H01_gradient Ω u)] with x hx hy
  rw [hx,hy,real_inner_smul_right,mul_comm]

theorem scalar_pair (φ : TestFunction Ω ℝ ⊤) :
    ∃ q : Lp ℝ 2 μ, ∀ v : Lp ℝ 2 μ, inner ℝ q v = ∫ x in (Ω : Set V), v x * φ x := by
  have hp : MemLp φ 2 μ := φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  refine ⟨hp.toLp _,?_⟩
  intro v
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hp.coeFn_toLp] with x hx
  rw [hx,Real.inner_apply,mul_comm]

theorem weak_limit {s : ℕ → SmoothData Ω} {H : ℕ → MatrixL2 Ω} {u : H01 Ω} {J : MatrixL2 Ω}
    (he : ∀ n, Entries (s n).f (H n))
    (hg : Tendsto (fun n => H01_gradient Ω (s n).u) atTop (𝓝 (H01_gradient Ω u)))
    (hh : ∀ i j, Tendsto (fun n => H n i j) atTop (𝓝 (J i j))) :
    WeakHessian u J := by
  intro i j φ
  obtain ⟨p,hp⟩ := vector_pair i j φ
  obtain ⟨q,hq⟩ := scalar_pair φ
  rw [← hp,← hq]
  have hl := ((restrictL2 (Ω : Set V)).continuous.continuousAt.tendsto.comp hg).inner
    (𝕜:=ℝ) (tendsto_const_nhds (x:=p))
  have hr := ((tendsto_const_nhds (x:=q)).inner (𝕜:=ℝ) (hh i j)).neg
  apply tendsto_nhds_unique hl
  apply hr.congr
  intro n
  simp only [Function.comp_apply,hp,hq]
  exact (test_identity i j φ (s n) (he n)).symm

end Polygon

end RitzPk.PlanarV5.Regular
