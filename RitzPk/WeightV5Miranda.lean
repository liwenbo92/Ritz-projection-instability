import RitzPk.WeightV5Calculus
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

theorem grad_cont (hf : ContDiff ℝ ∞ f) : Continuous (gradient f) :=
  (InnerProductSpace.toDual ℝ V).symm.continuous.comp (hf.continuous_fderiv (by simp))

theorem axis (hf : ContDiff ℝ ∞ f) (z x : V) (a : Fin 2) :
    lin (B a) z x ^ 2 * hsquare f x ≤
      3 * hsquare (lin (B a) z * f) x + 24 * ‖gradient f x‖^2 := by
  simp only [hsquare,Fin.sum_univ_two]
  linarith only [coord_entry hf z x a 0 0,coord_entry hf z x a 0 1,
    coord_entry hf z x a 1 0,coord_entry hf z x a 1 1]

theorem lap_axis (hf : ContDiff ℝ ∞ f) (z x : V) (a : Fin 2) :
    lap (lin (B a) z * f) x ^ 2 ≤
      2 * (lin (B a) z x ^ 2 * lap f x ^2) + 8 * ‖gradient f x‖^2 := by
  rw [coord_lap hf]
  nlinarith only [sq_nonneg (lin (B a) z x * lap f x - 2 * D (B a) f x),component_le f a x]

include P in
theorem on_domain (hg : Continuous g) : IntegrableOn g (Ω : Set V) :=
  (hg.continuousOn.integrableOn_compact P.compact).mono_set subset_closure

variable [Fintype ι]
theorem weighted_axis (hs : P.Sides) (hf : ContDiff ℝ ∞ f) (ht : ZeroTrace Ω f)
    (z : V) (a : Fin 2) :
    (∫ x in (Ω : Set V), lin (B a) z x ^2 * hsquare f x) ≤
      6 * (∫ x in (Ω : Set V), lin (B a) z x ^2 * lap f x ^2) +
      48 * (∫ x in (Ω : Set V), ‖gradient f x‖^2) := by
  have hl := lin_smooth (B a) z
  have hm : ContDiff ℝ ∞ (lin (B a) z * f) := hl.mul hf
  have ht' : ZeroTrace Ω (lin (B a) z * f) := fun x hx ho => by simp [ht x hx ho]
  have hg : IntegrableOn (fun x => ‖gradient f x‖^2) (Ω : Set V) :=
    P.on_domain ((grad_cont hf).norm.pow 2)
  have hh := P.on_domain (hsquare_cont hm)
  have hr : IntegrableOn (fun x => lin (B a) z x ^2 * lap f x ^2) (Ω : Set V) :=
    P.on_domain ((hl.continuous.pow 2).mul ((lap_cont hf).pow 2))
  have h1 : (∫ x in (Ω : Set V), lin (B a) z x ^2 * hsquare f x) ≤
      ∫ x in (Ω : Set V), 3 * hsquare (lin (B a) z * f) x + 24 * ‖gradient f x‖^2 :=
    integral_mono (P.on_domain ((hl.continuous.pow 2).mul (hsquare_cont hf)))
      ((hh.const_mul _).add (hg.const_mul _)) (fun x => axis hf z x a)
  have h2 : (∫ x in (Ω : Set V), lap (lin (B a) z * f) x ^2) ≤
      ∫ x in (Ω : Set V), 2 * (lin (B a) z x ^2 * lap f x ^2) + 8 * ‖gradient f x‖^2 :=
    integral_mono (P.on_domain ((lap_cont hm).pow 2))
      ((hr.const_mul _).add (hg.const_mul _)) (fun x => lap_axis hf z x a)
  rw [integral_add (hh.const_mul _) (hg.const_mul _),integral_const_mul,integral_const_mul] at h1
  rw [integral_add (hr.const_mul _) (hg.const_mul _),integral_const_mul,integral_const_mul] at h2
  linarith only [P.miranda hs hm ht',h1,h2]

theorem weighted_miranda (hs : P.Sides) (hf : ContDiff ℝ ∞ f) (ht : ZeroTrace Ω f)
    (z : V) :
    (∫ x in (Ω : Set V), ‖x-z‖^2 * hsquare f x) ≤
      6 * (∫ x in (Ω : Set V), ‖x-z‖^2 * lap f x ^2) +
      96 * (∫ x in (Ω : Set V), ‖gradient f x‖^2) := by
  have he (u : V → ℝ) (hu : Continuous u) :
      (∫ x in (Ω : Set V), ‖x-z‖^2 * u x) =
      ∑ a, ∫ x in (Ω : Set V), lin (B a) z x ^2 * u x := by
    simp only [← coord_sum z,Finset.sum_mul]
    exact integral_finsetSum _ fun i _ =>
      P.on_domain (((lin_smooth (B i) z).continuous.pow 2).mul hu)
  rw [he _ (hsquare_cont hf),he (fun x => lap f x ^2) ((lap_cont hf).pow 2),Fin.sum_univ_two,Fin.sum_univ_two]
  linarith only [P.weighted_axis hs hf ht z 0,P.weighted_axis hs hf ht z 1]

end Polygon

end RitzPk.PlanarV5.Regular
