import RitzPk.MirandaV5Distribution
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

variable [Fintype ι] [Nonempty ι]

theorem regularity (hs : P.Sides) {u : H01 Ω} {g : Lp ℝ 2 μ} (hu : Solves u g) :
    ∃ H : MatrixL2 Ω, WeakHessian u H ∧ (∑ i, ∑ j, ‖H i j‖^2) ≤ ‖g‖^2 ∧
      ∃ (s : ℕ → SmoothData Ω) (A : ℕ → MatrixL2 Ω), (∀ n, Entries (s n).f (A n)) ∧
        Tendsto (fun n => (s n).rhs) atTop (𝓝 (-g)) ∧
        Tendsto (fun n => H01_gradient Ω (s n).u) atTop (𝓝 (H01_gradient Ω u)) ∧
        Tendsto (fun n => H01_value Ω (s n).u) atTop (𝓝 (H01_value Ω u)) ∧
        ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (H i j)) := by
  obtain ⟨s,hr,hg,hv⟩ := P.sequence hu
  choose A ha using fun n => P.entries (s n).smooth
  have hc (i j : Fin 2) : CauchySeq (fun n => A n i j) := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hr.cauchySeq ε he
    exact ⟨N,fun m hm n hn => (P.hdist hs _ _ (ha m) (ha n) i j).trans_lt (hN m hm n hn)⟩
  choose H hh using fun i j => cauchySeq_tendsto_of_complete (hc i j)
  refine ⟨H,weak_limit ha hg hh,?_,s,A,ha,hr,hg,hv,hh⟩
  have hl : Tendsto (fun n => ∑ i, ∑ j, ‖A n i j‖^2) atTop (𝓝 (∑ i, ∑ j, ‖H i j‖^2)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hh i j).norm.pow 2
  have h := le_of_tendsto_of_tendsto hl (hr.norm.pow 2) (Eventually.of_forall fun n =>
    P.hbound hs (s n).smooth (s n).trace (s n).rhs_eq (ha n))
  rwa [norm_neg] at h

open InnerProductSpace

omit [Fintype ι] [Nonempty ι] in
include P in
theorem solve (g : Lp ℝ 2 μ) : ∃! u : H01 Ω, Solves u g := by
  have hb := P.compact.isBounded.subset (subset_closure (s:=(Ω : Set V)))
  letI := H01Energy_completeSpace (by decide) Ω hb
  let A := H01Energy_equiv (by decide) Ω hb
  let F := (toDual ℝ _ (extRhs g)).comp (H01_value Ω)
  let w := (toDual ℝ (H01Energy Ω)).symm (F.comp (A.symm : H01Energy Ω →L[ℝ] H01 Ω))
  have he : Solves (A.symm w) g := by
    intro v
    change inner ℝ (A (A.symm w)) (A v) = F v
    rw [A.apply_symm_apply]
    unfold w
    rw [toDual_symm_apply,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,A.symm_apply_apply]
  refine ⟨A.symm w,he,fun u hu => ?_⟩
  apply sub_eq_zero.mp
  apply (H01_dirichlet_self_eq_zero_iff (by decide) Ω hb _).mp
  let v := u - A.symm w
  have h := (hu v).trans (he v).symm
  change H01_dirichlet Ω (u-A.symm w) v = 0
  unfold H01_dirichlet at *
  rw [map_sub,inner_sub_left]
  exact sub_eq_zero.mpr h

theorem poisson_H2 (hs : P.Sides) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : Lp ℝ 2 μ, ∃ u : H01 Ω, Solves u g ∧
      (∀ v, Solves v g → v = u) ∧ ∃ H : MatrixL2 Ω, WeakHessian u H ∧
      (∑ i, ∑ j, ‖H i j‖^2) ≤ ‖g‖^2 ∧
      ‖H01_value Ω u‖^2 + ‖H01_gradient Ω u‖^2 + (∑ i, ∑ j, ‖H i j‖^2) ≤ C * ‖g‖^2 := by
  obtain ⟨C,hC,hp⟩ := exists_H01_poincare (by decide) Ω (P.compact.isBounded.subset subset_closure)
  refine ⟨C^4+C^2+1,by positivity,?_⟩
  intro g
  obtain ⟨u,hu,huniq⟩ := P.solve g
  obtain ⟨H,hH,hb,_⟩ := P.regularity hs hu
  refine ⟨u,hu,huniq,H,hH,hb,?_⟩
  have h1 : ‖H01_gradient Ω u‖ ≤ C * ‖g‖ := by
    have he : ‖H01_gradient Ω u‖^2 = inner ℝ (extRhs g) (H01_value Ω u) :=
      (real_inner_self_eq_norm_sq _).symm.trans (hu u)
    have hl := he.trans_le (real_inner_le_norm _ _)
    rw [extRhs,zeroExtendL2_norm] at hl
    nlinarith [mul_le_mul_of_nonneg_left (hp u) (norm_nonneg g),mul_nonneg hC.le (norm_nonneg g)]
  have h2 := (hp u).trans (mul_le_mul_of_nonneg_left h1 hC.le)
  linear_combination hb + pow_le_pow_left₀ (norm_nonneg _) h1 2 +
    pow_le_pow_left₀ (norm_nonneg _) h2 2

end Polygon

end RitzPk.PlanarV5.Regular
