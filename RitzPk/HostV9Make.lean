import RitzPk.HostV9Step
import RitzPk.HostV9Local
noncomputable section
set_option autoImplicit false
namespace RitzPk.Resolution.V09
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Completion Completion.Public Completion.Geometry Completion.Geometry.SuppliedFamily
open Completion.Geometry.SuppliedNormalized Set MeasureTheory Metric
open scoped Classical ENNReal Distributions Topology NNReal
variable {d k : ℕ} {Q D : TopologicalSpace.Opens (E d)}

variable {R : FixedRealization D} {i : Fin R.mesh.n} {h s c C κ L' : ℝ}

theorem make_step (hd : 2 ≤ d) (hC : 0 < C) (hh : 0 < h) (hs : 0 < s)
    (Y : LocalResult R i k h s c C κ L') {m ρ B γ c₀ E₀ : ℝ} {n : ℕ}
    (hmin : m * ρ^n ≤ c*h^3/s)
    (hen : C*s/h = E₀ * B^n) (hamp : c₀ * γ^n = (s/4)/C) :
    Nonempty (Step hd R i k n κ L' m ρ B γ c₀ E₀) := by
  let t := diam (R.mesh.T i).cell
  have ht : 0 < t := FixedChart.cell_diameter_pos (by omega) R.mesh i
  let w := Y.certificate.input
  let z : H01 D := Y.certificate.dual.val
  let g := H01_dirichlet D (H01_test D w) z
  obtain ⟨a,ha,hag⟩ := orient g (t^(d-2)/C) (by positivity)
  refine ⟨Y.changeHost,Y.selected,Y.children,Y.changeHost.fullSpace_le,polynomial Y.changeHost,
    ?_,w,Y.support,Y.positive,Y.certificate.unit,?_,?_,a • z,
    Submodule.smul_mem _ _ Y.certificate.dual.property,Y.compactDual.smul a,?_,?_⟩
  · apply le_trans _ Y.minimum
    apply min_le_min_left
    change m*t*ρ^n ≤ c*t*(h^3/s)
    calc
      _ = t*(m*ρ^n) := by ring
      _ ≤ t*(c*h^3/s) := mul_le_mul_of_nonneg_left hmin ht.le
      _ = _ := by ring
  · rw [hamp]
    exact Y.certificate.output_bound hd hC
  · rw [mul_comm E₀, mul_assoc,← hen]
    have hp : 0 ≤ scale d t := Real.rpow_nonneg ht.le _
    refine le_of_sq_le_sq ?_ (mul_nonneg hp (by positivity))
    rw [mul_pow,scale_sq hd diam_nonneg]
    exact Y.energy
  · rw [hamp,H01_dirichlet,map_smul,real_inner_smul_right]
    change s/4/C*t^(d-2) ≤ a*g
    rw [hag]
    have hx : s/4 ≤ |g| := Y.certificate.signal_bound
    calc
      _ = t^(d-2)/C*(s/4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)
  · have hr := Y.reaction.scale a
    rw [ha,div_mul_cancel₀ _ hC.ne'] at hr
    exact hr

end RitzPk.Resolution.V09
