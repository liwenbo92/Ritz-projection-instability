import RitzPk.PolyV5Kernel
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic
import RitzPk.PolyV5Convolve
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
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

open scoped Convolution
open ContinuousLinearMap MeasureTheory.Measure
variable {w : V → ℝ}

theorem conv_tendsto (hw : LocallyIntegrable w volume) :
    ∀ᵐ x ∂volume, Tendsto (fun h => conv w (rho h) x) (𝓝[>] 0) (𝓝 (w x)) := by
  filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_average_norm_sub hw] with x hx
  have hl := hx.comp (Besicovitch.tendsto_filterAt volume x)
  have hv : 0 < volume.real (ball (0:V) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have ha : Tendsto (fun h => ∫ y, rho h (x-y) • w y) (𝓝[>] 0) (𝓝 (w x)) := by
    apply tendsto_integral_smul_of_tendsto_average_norm_sub
      (g:=fun h y => rho h (x-y)) (volume.real (ball (0:V) 1) / mass) hl
    · exact Eventually.of_forall fun h => hw.integrableOn_isCompact (isCompact_closedBall _ _)
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with h hh
      rw [integral_sub_left_eq_self,rho_int hh]
    · filter_upwards [self_mem_nhdsWithin] with h hh
      intro y hy
      rw [mem_closedBall,dist_comm,dist_eq_norm]
      exact (lt_of_not_ge fun he => hy (rho_zero hh he)).le
    · filter_upwards [self_mem_nhdsWithin] with h hh
      change 0 < h at hh
      intro y
      rw [abs_of_nonneg (rho_nn _ _),addHaar_real_closedBall _ _ hh.le,
        show Module.finrank ℝ V = 2 by simp [E]]
      refine (rho_le _ _).trans (le_of_eq ?_)
      have hm := mass_pos
      field_simp
  exact ha.congr (fun h => by simp only [conv_eq,smul_eq_mul,mul_comm])

end RitzPk.PlanarV5.Regular
