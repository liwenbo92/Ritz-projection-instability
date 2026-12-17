import RitzPk.PolyV5Polygon
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic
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

theorem lap_motion (hf : ContDiff ℝ ∞ f) (S : V ≃ₗᵢ[ℝ] V) (b : V) (x : V) :
    lap (fun y => f (S y + b)) x = lap f (S x+b) := by
  have hd {g : V → ℝ} (hg : ContDiff ℝ ∞ g) (v : V) :
      D v (fun y => g (S y + b)) = fun y => D (S v) g (S y+b) := by
    ext y
    have he := ((diff hg (S y+b)).hasFDerivAt.comp y (S.hasFDerivAt.add_const b)).fderiv
    simp only [Function.comp_def] at he
    unfold directional
    rw [he]
    rfl
  have ht : lap f = basisLaplacian (OrthonormalBasis.map B S) f :=
    (trace_eq hf B).trans (trace_eq hf _).symm
  rw [ht]
  simp only [polynomialLaplacian,basisLaplacian,Finset.sum_apply,hd hf,
    hd (smoothD hf _),OrthonormalBasis.map_apply]

theorem lap_flip (hf : ContDiff ℝ ∞ f) (x y : V) :
    lap (fun t => f (x-t)) y = lap f (x-y) := by
  simpa [sub_eq_neg_add] using lap_motion hf (LinearIsometryEquiv.neg ℝ) x y

namespace Polygon
variable {ι : Type} (P : Polygon Ω ι) {h : ℝ}
local notation "K" => closure (Ω : Set V)

def mirror (i : ι) (x : V) := x - (2*P.gap i x) • P.n i

theorem mirror_fixed (i : ι) (hx : P.gap i x = 0) : P.mirror i x = x := by
  simp [mirror,hx]

theorem mirror_motion (i : ι) : ∃ (S : V ≃ₗᵢ[ℝ] V) (b : V), P.mirror i = fun x => S x+b := by
  refine ⟨(Submodule.reflection (Submodule.span ℝ {P.n i})).trans (LinearIsometryEquiv.neg ℝ),
    (2 * inner ℝ (P.n i) (P.p i)) • P.n i, ?_⟩
  funext x
  change P.mirror i x = -(Submodule.reflection (Submodule.span ℝ {P.n i}) x) + _
  rw [Submodule.reflection_singleton_apply]
  simp only [mirror,gap,lin,inner_sub_right,mul_sub,P.unit,
    sub_smul,mul_smul,two_smul]
  simp
  abel

theorem mirror_smooth (i : ι) : ContDiff ℝ ∞ (P.mirror i) := by
  obtain ⟨S,b,he⟩ := P.mirror_motion i
  rw [he]
  exact S.contDiff.add contDiff_const

theorem mirror_lap (hf : ContDiff ℝ ∞ f) (i : ι) (x : V) :
    lap (f ∘ P.mirror i) x = lap f (P.mirror i x) := by
  obtain ⟨S,b,he⟩ := P.mirror_motion i
  rw [he]
  exact lap_motion hf S b x

theorem mirror_dist (i : ι) (x y : V) :
    ‖P.mirror i x-y‖^2 = ‖x-y‖^2 + 4*P.gap i x*P.gap i y := by
  have hd : inner ℝ (P.n i) (x-y) = P.gap i x - P.gap i y := by
    simp [gap,lin,inner_sub_right]
  rw [mirror,sub_right_comm,norm_sub_sq_real,real_inner_smul_right,real_inner_comm,
    hd,norm_smul,P.unit,Real.norm_eq_abs,mul_one,sq_abs]
  ring

theorem gap_le (i : ι) (x y : V) : P.gap i x - P.gap i y ≤ ‖x-y‖ := by
  have he : P.gap i x - P.gap i y = inner ℝ (P.n i) (x-y) := by
    simp [gap,lin,inner_sub_right]
  rw [he]
  simpa [P.unit] using real_inner_le_norm (P.n i) (x-y)

theorem gap_mirror (i : ι) (x : V) : P.gap i (P.mirror i x) = -P.gap i x := by
  simp only [mirror,gap,lin,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,P.unit]
  ring

end Polygon

end RitzPk.PlanarV5.Regular
