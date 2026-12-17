import RitzPk.V05Triangle
import RitzPk.LocalLog
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace RitzPk.PlanarV5
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open scoped Classical ENNReal Topology
local notation "V" => E 2
local notation "P" => V →ᵃ[ℝ] ℝ
variable {K : Set V}

variable {Ω : TopologicalSpace.Opens V} (M : BoundaryFittedMesh Ω)
local notation "T" => simplicialTopCells M.complex
local notation "cell" => simplicialTopCellHull M.complex

open LocalEnergy Completion InnerProductSpace

theorem weak_solve (hΩ : Bornology.IsBounded (Ω : Set V)) (F : H01 Ω →L[ℝ] ℝ) :
    ∃! u : H01 Ω, ∀ v : H01 Ω, H01_dirichlet Ω u v = F v := by
  letI := H01Energy_completeSpace (by decide) Ω hΩ
  let A := H01Energy_equiv (by decide) Ω hΩ
  let w := (toDual ℝ (H01Energy Ω)).symm (F.comp (A.symm : H01Energy Ω →L[ℝ] H01 Ω))
  have he (v : H01 Ω) : H01_dirichlet Ω (A.symm w) v = F v := by
    change inner ℝ (A (A.symm w)) (A v) = F v
    rw [A.apply_symm_apply]
    unfold w
    rw [toDual_symm_apply,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,A.symm_apply_apply]
  refine ⟨A.symm w,he,fun u hu => ?_⟩
  apply sub_eq_zero.mp
  apply (H01_dirichlet_self_eq_zero_iff (by decide) Ω hΩ _).mp
  let v := u - A.symm w
  have h := (hu v).trans (he v).symm
  change H01_dirichlet Ω (u-A.symm w) v = 0
  unfold H01_dirichlet at *
  rw [map_sub,inner_sub_left]
  exact sub_eq_zero.mpr h

theorem cell_dual (hK : IsCompact K) (p : P) :
    ∃ g : Lp ℝ 2 (volume.restrict K), ‖g‖^2 = (∫ x in K, (p x)^2) ∧
      ∀ v : FunctionL2 2, inner ℝ g (restrictL2 K v) = (∫ x in K, p x * v x) := by
  have hp : MemLp p 2 (volume.restrict K) :=
    (memLp_two_iff_integrable_sq_norm p.continuous_of_finiteDimensional.aestronglyMeasurable).mpr
      ((p.continuous_of_finiteDimensional.norm.pow 2).continuousOn.integrableOn_compact hK)
  refine ⟨hp.toLp p,?_,fun v => ?_⟩
  · rw [lp_sq]
    apply integral_congr_ae
    filter_upwards [hp.coeFn_toLp] with x hx
    rw [hx,Real.norm_eq_abs,sq_abs]
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hp.coeFn_toLp,restrictL2_coeFn K v] with x hx hy
  rw [hx,hy,Real.inner_apply]

theorem green_exists (hΩ : Bornology.IsBounded (Ω : Set V)) (hK : IsCompact K)
    (p : P) : ∃! G : H01 Ω, ∀ v : H01 Ω,
      H01_dirichlet Ω G v = ∫ x in K, p x * H01_value Ω v x := by
  obtain ⟨g,_,hg⟩ := cell_dual hK p
  let F := (toDual ℝ _ g).comp ((restrictL2 K).comp (H01_value Ω))
  have he (v : H01 Ω) : F v = ∫ x in K, p x * H01_value Ω v x :=
    (toDual_apply_apply.trans (hg _))
  simp_rw [← he]
  exact weak_solve hΩ F

end RitzPk.PlanarV5
