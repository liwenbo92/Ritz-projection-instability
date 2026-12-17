import RitzPk.Analysis.HarmonicMaximum
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace RitzPk.PlanarV5.Regular
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology Distributions ContDiff ENNReal
local notation "V" => E 2
local notation "B" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => RitzPk.directional
local notation "lap" => RitzPk.polynomialLaplacian
variable {Ω : TopologicalSpace.Opens V} {f g : V → ℝ} {x : V}

theorem smoothD (hf : ContDiff ℝ ∞ f) (a : V) : ContDiff ℝ ∞ (D a f) :=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem diff (hf : ContDiff ℝ ∞ f) : Differentiable ℝ f := hf.differentiable (by simp)

theorem hess (hf : ContDiff ℝ ∞ f) (a b x : V) :
    D a (D b f) x = fderiv ℝ (fderiv ℝ f) x a b := by
  have h := ((hf.fderiv_right (m:=∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  unfold directional
  rw [(h.clm_apply (hasFDerivAt_const b x)).fderiv]
  simp

theorem trace_eq (hf : ContDiff ℝ ∞ f) (e : OrthonormalBasis (Fin 2) ℝ V) :
    basisLaplacian e f = Laplacian.laplacian f := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f e]
  ext x
  simp [basisLaplacian,Finset.sum_apply,hess hf,iteratedFDeriv_two_apply]

theorem lap_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    lap (f+g) = lap f + lap g := by
  unfold polynomialLaplacian basisLaplacian
  simp only [directional_add _ (diff hf) (diff hg),
    directional_add _ (diff (smoothD hf _)) (diff (smoothD hg _)), Finset.sum_add_distrib]

theorem lap_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    lap (f-g) = lap f - lap g := by
  unfold polynomialLaplacian basisLaplacian
  simp only [directional_sub _ (diff hf) (diff hg),
    directional_sub _ (diff (smoothD hf _)) (diff (smoothD hg _)), Finset.sum_sub_distrib]

theorem lap_scale (hf : ContDiff ℝ ∞ f) (c : ℝ) : lap (c • f) = c • lap f := by
  unfold polynomialLaplacian basisLaplacian
  simp only [directional_smul _ _ (diff hf),directional_smul _ _ (diff (smoothD hf _)),
    Finset.smul_sum]

theorem lap_sum {ι : Type} (s : Finset ι) {u : ι → V → ℝ}
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) :
    lap (∑ i ∈ s, u i) = ∑ i ∈ s, lap (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : ContDiff ℝ ∞ (∑ j ∈ s, u j) := by
      simp only [show (∑ j ∈ s, u j) = fun x => ∑ j ∈ s, u j x by ext; simp]
      exact ContDiff.sum fun j _ => hu j
    rw [Finset.sum_insert hi,Finset.sum_insert hi,lap_add (hu i) hs,ih]

end RitzPk.PlanarV5.Regular
