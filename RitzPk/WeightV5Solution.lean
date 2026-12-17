import RitzPk.WeightV5Pass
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

theorem solves_iff (u : H01 Ω) (g : Lp ℝ 2 μ) :
    Solves u g ↔ ∀ v : H01 Ω, H01_dirichlet Ω u v =
      ∫ x in (Ω : Set V), g x * H01_value Ω v x := by
  have he (v : H01 Ω) : inner ℝ (extRhs g) (H01_value Ω v) =
      ∫ x in (Ω : Set V), g x * H01_value Ω v x := by
    rw [L2.inner_def,← integral_indicator Ω.isOpen.measurableSet]
    apply integral_congr_ae
    filter_upwards [zeroExtendL2_coeFn (Ω : Set V) Ω.isOpen.measurableSet g] with x hx
    unfold extRhs
    rw [hx,Real.inner_apply]
    by_cases h : x ∈ Ω <;> simp [h]
  simp only [Solves,he]

def radialH (H : MatrixL2 Ω) (z : V) :=
  ∑ i, ∑ j, ∫ x in (Ω : Set V), ‖x-z‖^2 * (H i j x)^2

include P in
theorem radial_eq (s : SmoothData Ω) {H : MatrixL2 Ω} (ha : Entries s.f H) (z : V) :
    radialH H z = ∫ x in (Ω : Set V), ‖x-z‖^2 * hsquare s.f x := by
  have hi (i j : Fin 2) : IntegrableOn
      (fun x => ‖x-z‖^2 * (D (B i) (D (B j) s.f) x)^2) (Ω : Set V) :=
    P.on_domain (((continuous_id.sub continuous_const).norm.pow 2).mul
      ((smoothD (smoothD s.smooth (B j)) (B i)).continuous.pow 2))
  simp only [radialH,hsquare,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  refine Finset.sum_congr rfl (fun j _ => integral_congr_ae ?_)
  filter_upwards [ha i j] with x hx
  rw [hx]

theorem gradient_eq (s : SmoothData Ω) :
    (∫ x in (Ω : Set V), ‖gradient s.f x‖^2) = ‖H01_gradient Ω s.u‖^2 := by
  rw [← gradient_sq]
  apply integral_congr_ae
  filter_upwards [s.grad] with x hx
  rw [hx]

theorem rhs_eq (s : SmoothData Ω) (z : V) :
    (∫ x in (Ω : Set V), ‖x-z‖^2 * lap s.f x ^2) =
    ∫ x in (Ω : Set V), ‖x-z‖^2 * (s.rhs x)^2 := by
  apply integral_congr_ae
  filter_upwards [s.rhs_eq] with x hx
  rw [hx]

variable [Fintype ι] [Nonempty ι]
theorem weighted_solution (hs : P.Sides) {u : H01 Ω} {g : Lp ℝ 2 μ} (hu : Solves u g) :
    ∃ H : MatrixL2 Ω, WeakHessian u H ∧ (∑ i, ∑ j, ‖H i j‖^2) ≤ ‖g‖^2 ∧
      ∀ z : V, radialH H z ≤ 6 * (∫ x in (Ω : Set V), ‖x-z‖^2 * (g x)^2) +
        96 * ‖H01_gradient Ω u‖^2 := by
  obtain ⟨H,hH,hb,s,A,ha,hr,hg,_,hl⟩ := P.regularity hs hu
  refine ⟨H,hH,hb,?_⟩
  intro z
  have hleft : Tendsto (fun n => radialH (A n) z) atTop (𝓝 (radialH H z)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => P.weighted_scalar z (hl i j)
  have he : (∫ x in (Ω : Set V), ‖x-z‖^2 * (g x)^2) =
      ∫ x in (Ω : Set V), ‖x-z‖^2 * ((-g) x)^2 := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_neg g] with x hx
    rw [hx,Pi.neg_apply,neg_sq]
  rw [he]
  apply le_of_tendsto_of_tendsto hleft (((P.weighted_scalar z hr).const_mul 6).add
    ((hg.norm.pow 2).const_mul 96))
  filter_upwards with n
  have h := P.weighted_miranda hs (s n).smooth (s n).trace z
  rw [← P.radial_eq (s n) (ha n),gradient_eq,rhs_eq] at h
  exact h

end Polygon

end RitzPk.PlanarV5.Regular
