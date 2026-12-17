import RitzPk.MirandaV5Lift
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
theorem smooth_test
    (b : OrthonormalBasis (Fin 2) ℝ (V))
    {p : V → ℝ} (hp : ContDiff ℝ ∞ p)
    (U : TopologicalSpace.Opens (V)) (φ : TestFunction U ℝ ⊤) :
    (∫ x : V, inner ℝ (gradient p x) (gradient (φ : V → ℝ) x)) =
      -(∫ x : V, basisLaplacian b p x * φ x) := by
  classical
  let φtop : TestFunction (⊤ : TopologicalSpace.Opens (V)) ℝ ⊤ :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, by intro x hx; trivial⟩
  have hleft (i : Fin 2) : Integrable (fun x : V =>
      directional (b i) p x * directional (b i) (φ : V → ℝ) x) volume := by
    have hc := ((smoothD hp (b i)).continuous).mul
      (smoothD (φ.contDiff.of_le (by simp)) (b i)).continuous
    exact hc.integrable_of_hasCompactSupport
      ((compactD φ.hasCompactSupport (b i)).mul_left)
  have hright (i : Fin 2) : Integrable (fun x : V =>
      directional (b i) (directional (b i) p) x * φ x) volume := by
    have hc := ((smoothD (smoothD hp (b i)) (b i)).continuous).mul
      φ.contDiff.continuous
    exact hc.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  have hibp (i : Fin 2) :
      (∫ x : V, directional (b i) p x * directional (b i) (φ : V → ℝ) x) =
      -(∫ x : V, directional (b i) (directional (b i) p) x * φ x) := by
    simpa only [directional, inner_gradient_left, φtop] using!
      smooth_integral_gradient_test (directional (b i) p)
        ((smoothD hp (b i)).of_le (by simp))
        φtop (b i)
  simp_rw [inner_gradients_eq_sum b]
  rw [integral_finsetSum _ (fun i _ => hleft i)]
  simp_rw [hibp]
  rw [Finset.sum_neg_distrib]
  congr 1
  unfold basisLaplacian
  simp only [Finset.sum_apply, Finset.sum_mul]
  exact (integral_finsetSum _ (fun i _ => hright i)).symm

def extRhs (g : Lp ℝ 2 μ) : FunctionL2 2 :=
  zeroExtendL2 (Ω : Set V) Ω.isOpen.measurableSet g

def Solves (u : H01 Ω) (g : Lp ℝ 2 μ) :=
  ∀ v : H01 Ω, H01_dirichlet Ω u v = inner ℝ (extRhs g) (H01_value Ω v)

theorem smooth_solves (hf : ContDiff ℝ ∞ f) (u : H01 Ω) {g : Lp ℝ 2 μ}
    (hg : g =ᵐ[μ] lap f) (hu : H01_gradient Ω u =ᵐ[μ] gradient f) : Solves u (-g) := by
  have hclosed : IsClosed {q : GraphL2 2 | inner ℝ (H01_gradient Ω u) q.2 =
      inner ℝ (extRhs (-g)) q.1} :=
    isClosed_eq (continuous_const.inner continuous_snd) (continuous_const.inner continuous_fst)
  suffices Set.range (testPairLinear Ω) ⊆ {q : GraphL2 2 | inner ℝ (H01_gradient Ω u) q.2 =
      inner ℝ (extRhs (-g)) q.1} from fun v => (hclosed.closure_subset_iff.mpr this) v.property
  rintro q ⟨φ,rfl⟩
  have he : (∫ x : V, inner ℝ (H01_gradient Ω u x) ((testPairLinear Ω φ).2 x)) =
      ∫ x : V, inner ℝ (gradient f x) (gradient (φ : V → ℝ) x) := by
    apply integral_congr_ae
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp hu,
      testPairLinear_gradient_ae Ω φ] with x hx hφ
    rw [hφ]
    by_cases hxΩ : x ∈ (Ω : Set V)
    · rw [hx hxΩ]
    · have hnot : x ∉ tsupport (φ : V → ℝ) := fun h => hxΩ (φ.tsupport_subset h)
      simp only [gradient, fderiv_of_notMem_tsupport ℝ hnot, map_zero, inner_zero_right]
  simp only [mem_setOf_eq,extRhs,map_neg,inner_neg_left,L2.inner_def,he,smooth_test B hf Ω φ]
  congr 1
  apply integral_congr_ae
  filter_upwards [zeroExtendL2_coeFn (Ω : Set V) Ω.isOpen.measurableSet g,
    (ae_restrict_iff' Ω.isOpen.measurableSet).mp hg,testPairLinear_value_ae Ω φ] with x hx hy hz
  rw [Real.inner_apply,hx,hz]
  by_cases h : x ∈ (Ω : Set V)
  · rw [indicator_of_mem h,hy h]
    rfl
  · have hnot : x ∉ tsupport (φ : V → ℝ) := fun ht => h (φ.tsupport_subset ht)
    simp [h,image_eq_zero_of_notMem_tsupport hnot]

include P in
theorem continuous_solve : ∃ C : ℝ, 0 < C ∧
    ∀ (u v : H01 Ω) (g k : Lp ℝ 2 μ), Solves u g → Solves v k →
      ‖H01_gradient Ω u - H01_gradient Ω v‖ ≤ C * ‖g-k‖ := by
  obtain ⟨C,hC,hp⟩ := exists_H01_poincare (by decide) Ω
    (P.compact.isBounded.subset subset_closure)
  refine ⟨C,hC,?_⟩
  intro u v g k hu hv
  let d := u-v
  have he : ‖H01_gradient Ω d‖^2 = inner ℝ (extRhs (g-k)) (H01_value Ω d) := by
    rw [← real_inner_self_eq_norm_sq]
    change H01_dirichlet Ω (u-v) d = _
    unfold H01_dirichlet
    rw [map_sub,inner_sub_left]
    change H01_dirichlet Ω u d - H01_dirichlet Ω v d = _
    rw [hu,hv,← inner_sub_left]
    simp only [extRhs,map_sub]
  have hn : ‖H01_gradient Ω d‖^2 ≤ ‖g-k‖ * (C * ‖H01_gradient Ω d‖) := by
    rw [he]
    refine (real_inner_le_norm _ _).trans ?_
    rw [extRhs,zeroExtendL2_norm]
    exact mul_le_mul_of_nonneg_left (hp d) (norm_nonneg _)
  rw [← map_sub]
  change ‖H01_gradient Ω d‖ ≤ _
  nlinarith [mul_nonneg hC.le (norm_nonneg (g-k))]

end Polygon

end RitzPk.PlanarV5.Regular
