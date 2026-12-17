import RitzPk.BoundedV5First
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

theorem lip_component (ha : WeakHessian u A)
    (hb : ∀ i j, ∀ᵐ x ∂μ, |A i j x| ≤ (C:ℝ))
    {h : ℝ} (hh : 0 < h) (hx : closedBall x h ⊆ (Ω : Set V)) (j : Fin 2) :
    ‖fderiv ℝ (conv (field u j) (rho h)) x‖₊ ≤ 2*C := by
  let p := conv (field u j) (rho h)
  apply NNReal.coe_le_coe.mp
  change ‖fderiv ℝ p x‖ ≤ ((2*C:ℝ≥0):ℝ)
  rw [← show ‖gradient p x‖ = ‖fderiv ℝ p x‖ by simp [gradient]]
  apply le_of_sq_le_sq _ (by positivity)
  rw [← real_inner_self_eq_norm_sq,inner_gradients_eq_sum B,Fin.sum_univ_two]
  have h0 := sq_le_sq.mpr ((field_bound ha hb hh hx 0 j).trans (le_abs_self _))
  have h1 := sq_le_sq.mpr ((field_bound ha hb hh hx 1 j).trans (le_abs_self _))
  push_cast
  unfold p
  nlinarith

include P in
theorem field_rep (ha : WeakHessian u A)
    (hb : ∀ i j, ∀ᵐ x ∂μ, |A i j x| ≤ (C:ℝ)) (j : Fin 2) :
    ∃ g : V → ℝ, LipschitzWith (2*C) g ∧ field u j =ᵐ[μ] g := by
  let F := fun h => conv (field u j) (rho h)
  let W := {x ∈ (Ω : Set V) | Tendsto (fun h => F h x) (𝓝[>] 0) (𝓝 (field u j x))}
  have hL : LipschitzOnWith (2*C) (field u j) W := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    let S := segment ℝ x y
    have hS : S ⊆ (Ω : Set V) := P.inside_convex.segment_subset hx.1 hy.1
    have hc : IsCompact S := by
      change IsCompact (segment ℝ x y)
      rw [segment_eq_image]
      exact isCompact_Icc.image
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))
    obtain ⟨δ,hδ,hsub⟩ := hc.exists_cthickening_subset_open Ω.isOpen hS
    apply le_of_tendsto (hx.2.dist hy.2)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with h hh hd
    have hD : Differentiable ℝ (F h) :=
      diff (conv_smooth (field_loc u j) (rho_compact hh) (rho_smooth h))
    have hbound (z : V) (hz : z ∈ S) : ‖fderiv ℝ (F h) z‖₊ ≤ 2*C := by
      apply lip_component ha hb hh _ j
      intro w hw
      exact hsub (mem_cthickening_of_dist_le w z δ S hz ((mem_closedBall.mp hw).trans hd.le))
    have hFn := (convex_segment (𝕜:=ℝ) x y).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun z _ => hD z) hbound
    exact hFn.dist_le_mul x (left_mem_segment ℝ x y) y (right_mem_segment ℝ x y)
  obtain ⟨g,hg,he⟩ := hL.extend_real
  refine ⟨g,hg,(ae_restrict_iff' Ω.isOpen.measurableSet).mpr ?_⟩
  filter_upwards [conv_tendsto (field_loc u j)] with x hx ho
  exact he ⟨ho,hx⟩

include P in
theorem grad_rep (ha : WeakHessian u A)
    (hb : ∀ i j, ∀ᵐ x ∂μ, |A i j x| ≤ (C:ℝ)) :
    ∃ G : V → V, LipschitzWith (4*C) G ∧ H01_gradient Ω u =ᵐ[μ] G := by
  choose g hl he using P.field_rep ha hb
  let G := fun x => ∑ j, g j x • B j
  refine ⟨G,?_,?_⟩
  · rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    unfold G
    rw [dist_eq_norm,← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have h (i : Fin 2) : ‖g i x • B i - g i y • B i‖ ≤ ↑(2*C:ℝ≥0) * dist x y := by
      rw [← sub_smul,norm_smul,OrthonormalBasis.norm_eq_one,mul_one,← dist_eq_norm]
      exact (hl i).dist_le_mul _ _
    apply (Finset.sum_le_sum fun i _ => h i).trans
    rw [Fin.sum_univ_two]
    push_cast
    exact le_of_eq (by ring)
  filter_upwards [ae_all_iff.mpr he] with x hx
  refine (OrthonormalBasis.sum_repr B (H01_gradient Ω u x)).symm.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [OrthonormalBasis.repr_apply_apply,real_inner_comm]
  exact congrArg (fun r : ℝ => r • B i) (hx i)

end Polygon

end RitzPk.PlanarV5.Regular
