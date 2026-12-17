import RitzPk.MirandaV5Cover
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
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

def spin (f : V → ℝ) (x : V) := D e₀ f x • e₁ - D e₁ f x • e₀

theorem spin_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (spin f) :=
  ((smoothD hf e₀).smul contDiff_const).sub ((smoothD hf e₁).smul contDiff_const)

theorem spin_orthogonal {n v : V} (hv : v ≠ 0) (hn : inner ℝ n v = 0) (hd : D v f x = 0) :
    inner ℝ n (spin f x) = 0 := by
  have h1 := OrthonormalBasis.sum_inner_mul_inner B n v
  have h2 := OrthonormalBasis.sum_inner_mul_inner B (gradient f x) v
  rw [hn] at h1
  rw [inner_gradient_left] at h2
  simp only [Fin.sum_univ_two,inner_gradient_left] at h1 h2
  unfold directional at hd
  rw [hd] at h2
  simp only [spin,directional,inner_sub_right,real_inner_smul_right]
  have ht := OrthonormalBasis.sum_inner_mul_inner B v v
  rw [Fin.sum_univ_two,real_inner_self_eq_norm_sq] at ht
  by_cases h : inner ℝ e₀ v = 0
  · have h' : inner ℝ e₁ v ≠ 0 := by
      intro h'
      rw [h,h'] at ht
      nlinarith [norm_pos_iff.mpr hv]
    apply (mul_eq_zero.mp (show _ * inner ℝ e₁ v = 0 by
      linear_combination fderiv ℝ f x e₀ * h1 - inner ℝ n e₀ * h2)).resolve_right h'
  · apply (mul_eq_zero.mp (show _ * inner ℝ e₀ v = 0 by
      linear_combination inner ℝ n e₁ * h2 - fderiv ℝ f x e₁ * h1)).resolve_right h

theorem edge_derivative (hf : ContDiff ℝ ∞ f) (ht : ZeroTrace Ω f)
    (i : ι) (hx : x ∈ K) (hi : P.gap i x = 0) {y : V} (hy : y ∈ K) (hj : P.gap i y = 0) :
    D (y-x) f x = 0 := by
  let L := fun t : ℝ => x + t • (y-x)
  have he (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) : f (L t) = 0 := by
    have ha : 1-t+t = 1 := by ring
    have eq : L t = (1-t) • x + t • y := by unfold L; module
    rw [eq]
    apply ht _ (P.convex hx hy (sub_nonneg.mpr h.2) h.1 ha)
    intro hu
    have hp : 0 < P.gap i ((1-t) • x + t • y) := (P.inside _).mp hu i
    rw [P.gap_affine i ha,hi,hj] at hp
    linarith
  have hL : HasDerivAt L (y-x) 0 := by simpa [L] using
    ((hasDerivAt_id' (0:ℝ)).smul_const (y-x)).const_add x
  have h0 : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hd : HasDerivWithinAt (fun _ : ℝ => (0:ℝ)) (D (y-x) f (L 0)) (Icc 0 1) 0 :=
    ((diff hf (L 0)).hasFDerivAt.comp_hasDerivAt 0 hL).hasDerivWithinAt.congr
      (fun t ht => (he t ht).symm) (he 0 h0).symm
  have hu := uniqueDiffOn_Icc zero_lt_one 0 h0
  simpa [L] using hd.derivWithin hu |>.symm

def Sides := ∀ i, ∃ y ∈ K, P.gap i y = 0 ∧ y ≠ P.p i

theorem tangent_spin (hs : P.Sides) (hf : ContDiff ℝ ∞ f) (ht : ZeroTrace Ω f) :
    P.Tangent (spin f) := by
  intro x hx i hi
  have he : ∃ y ∈ K, P.gap i y = 0 ∧ y ≠ x := by
    by_cases h : x = P.p i
    · rw [h]; exact hs i
    exact ⟨P.p i,P.side i,by simp [gap,lin],Ne.symm h⟩
  obtain ⟨y,hy,hj,hn⟩ := he
  refine spin_orthogonal (sub_ne_zero.mpr hn) ?_ (P.edge_derivative hf ht i hx hi hy hj)
  simp only [gap,lin,inner_sub_right] at hi hj ⊢
  linarith

end Polygon

end RitzPk.PlanarV5.Regular
