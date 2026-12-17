import RitzPk.BoundedV5Smooth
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
open WeakPairMollification
open scoped Convolution NNReal
variable {u : H01 Ω} {A : MatrixL2 Ω} {C : ℝ≥0}

variable [Nonempty ι]
include P in
theorem value_rep {G : V → V} (hg : H01_gradient Ω u =ᵐ[μ] G) (hl : Continuous G) :
    ∃ (C₀ : ℝ≥0) (f : V → ℝ), LipschitzWith C₀ f ∧
      H01_value Ω u =ᵐ[volume] f ∧ ∀ x ∉ Ω, f x = 0 := by
  obtain ⟨D₀,hD⟩ := P.compact.exists_bound_of_continuousOn hl.continuousOn
  let c := D₀.toNNReal
  have hzero := H01_zero_outside Ω u.property
  have hb : ∀ᵐ x ∂volume, ‖u.val.2 x‖ ≤ (c:ℝ) := by
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp hg,hzero.2] with x hx hz
    by_cases ho : x ∈ Ω
    · change ‖H01_gradient Ω u x‖ ≤ _
      rw [hx ho]
      exact (hD x (subset_closure ho)).trans (Real.le_coe_toNNReal _)
    · rw [hz ho,norm_zero]; exact c.coe_nonneg
  have hb' : ∀ᵐ x ∂volume.restrict (univ : Set V), ‖u.val.2 x‖ ≤ (c:ℝ) := by
    simpa only [Measure.restrict_univ] using hb
  obtain ⟨f,hf,hv⟩ := exists_lipschitzRepresentative_on_convexOpen u.val
    (H01_hasWeakGradientL2 Ω u.property) univ isOpen_univ convex_univ hb'
  rw [Measure.restrict_univ] at hv
  have hs : Function.support f ⊆ K := by
    have hopen : IsOpen (closure (Ω : Set V))ᶜ := isClosed_closure.isOpen_compl
    have h : EqOn f (fun _ => 0) (closure (Ω : Set V))ᶜ := by
      apply Measure.eqOn_open_of_ae_eq («μ»:=volume) _ hopen
        hf.continuous.continuousOn continuous_const.continuousOn
      apply (ae_restrict_iff' hopen.measurableSet).mpr
      filter_upwards [hv,hzero.1] with x hx hz hxc
      exact hx.symm.trans (hz fun ho => hxc (subset_closure ho))
    exact fun x hx => by by_contra hn; exact hx (h hn)
  have hi := interior_maximal hs hf.continuous.isOpen_support
  rw [P.inside_eq] at hi
  exact ⟨c,f,hf,hv,fun x hx => not_ne_iff.mp fun hn => hx (hi hn)⟩

def frobenius (A : MatrixL2 Ω) (x : V) :=
  Real.sqrt (∑ i, ∑ j, (A i j x)^2)

def hessianSup (A : MatrixL2 Ω) :=
  essSup (fun x => ENNReal.ofReal (frobenius A x)) μ

theorem entry_bound (hb : hessianSup A ≠ ⊤) (i j : Fin 2) :
    ∀ᵐ x ∂μ, |A i j x| ≤ (hessianSup A).toReal := by
  filter_upwards [ae_le_essSup (f:=fun x => ENNReal.ofReal (frobenius A x)) («μ»:=μ)] with x hx
  have h1 : (A i j x)^2 ≤ ∑ l, (A i l x)^2 :=
    Finset.single_le_sum (fun l _ => sq_nonneg (A i l x)) (Finset.mem_univ j)
  have h2 : (∑ l, (A i l x)^2) ≤ ∑ k, ∑ l, (A k l x)^2 :=
    Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg (A k l x))
      (Finset.mem_univ i)
  rw [← Real.sqrt_sq_eq_abs]
  refine (Real.sqrt_le_sqrt (h1.trans h2)).trans ?_
  have hh := ENNReal.toReal_mono hb hx
  rwa [ENNReal.toReal_ofReal (show 0 ≤ frobenius A x from Real.sqrt_nonneg _)] at hh

include P in
theorem representative (ha : WeakHessian u A) (hb : hessianSup A ≠ ⊤) :
    ∃ (C₀ : ℝ≥0) (f : V → ℝ), LipschitzWith C₀ f ∧ H01_value Ω u =ᵐ[volume] f ∧
      (∀ x ∉ Ω, f x = 0) ∧ (∀ x ∈ Ω, DifferentiableAt ℝ f x) ∧
      LipschitzOnWith (4*(hessianSup A).toNNReal) (fderiv ℝ f) Ω := by
  obtain ⟨G,hL,hg⟩ := P.grad_rep (C:=(hessianSup A).toNNReal) ha (entry_bound hb)
  obtain ⟨c,f,hf,hv,hz⟩ := P.value_rep hg hL.continuous
  have hd (x : V) (hx : x ∈ Ω) := derivative_rep hf.continuous hv hg hL hx
  refine ⟨c,f,hf,hv,hz,fun x hx => (hd x hx).differentiableAt,?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [(hd x hx).fderiv,(hd y hy).fderiv,(InnerProductSpace.toDual ℝ V).isometry.dist_eq]
  exact hL.dist_le_mul x y

end Polygon

end RitzPk.PlanarV5.Regular
