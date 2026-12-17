import RitzPk.PolyV5Test
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic
import RitzPk.PolyV5Small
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

variable {w : V → ℝ}

theorem conv_far (hw : ∀ᵐ y ∂volume, y ∉ Ω → w y = 0)
    (hh : 0 < h) (i : ι) (hx : h ≤ P.gap i x) :
    conv w (rho h) (P.mirror i x) = 0 := by
  rw [conv_eq]
  apply integral_eq_zero_of_ae
  filter_upwards [hw] with y hy
  by_cases ho : y ∈ Ω
  · rw [rho_zero hh (P.far i hx (subset_closure ho)),mul_zero]; rfl
  · rw [hy ho,zero_mul]; rfl

theorem lap_integrable (hw : LocallyIntegrable w volume) (hh : 0 < h) (x : V) :
    Integrable (fun y => w y * lap (rho h) (x-y)) := by
  simp only [polynomialLaplacian,basisLaplacian,Finset.sum_apply,Finset.mul_sum]
  apply integrable_finsetSum
  intro i _
  exact conv_int hw (compactD (compactD (rho_compact hh) _) _)
    (smoothD (smoothD (rho_smooth h) _) _).continuous _

variable [Fintype ι]

theorem odd_integral (hw : LocallyIntegrable w volume) (hh : 0 < h) (x : V) :
    lap (P.oddPart (conv w (rho h))) x = ∫ y, w y * lap (P.test h x) y := by
  have hc := rho_compact hh
  have hs := rho_smooth h
  have hi (i : ι) (_ : i ∈ Finset.univ) := lap_integrable hw hh (P.mirror i x)
  rw [P.odd_lap (conv_smooth hw hc hs)]
  simp only [oddPart,Pi.sub_apply,Finset.sum_apply,Function.comp_apply,conv_lap hw hc hs,
    test_lap,mul_sub,Finset.mul_sum]
  rw [integral_sub (lap_integrable hw hh x) (integrable_finsetSum _ hi),
    integral_finsetSum _ hi]

theorem odd_limit (hw : LocallyIntegrable w volume) (hz : ∀ᵐ y ∂volume, y ∉ Ω → w y = 0) :
    ∀ᵐ x ∂volume, x ∈ Ω →
      Tendsto (fun h => P.oddPart (conv w (rho h)) x) (𝓝[>] 0) (𝓝 (w x)) := by
  filter_upwards [conv_tendsto hw] with x hx
  intro ho
  apply hx.congr'
  have ha : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i, h ≤ P.gap i x := by
    rw [eventually_all]
    exact fun i => mem_nhdsWithin_of_mem_nhds (ge_mem_nhds ((P.inside x).mp ho i))
  filter_upwards [ha,self_mem_nhdsWithin] with h he hh
  simp only [oddPart,Pi.sub_apply,Finset.sum_apply,Function.comp_apply,P.conv_far hz hh _ (he _),
    Finset.sum_const_zero,sub_zero]

theorem odd_small (hw : LocallyIntegrable w volume) (h2 : Integrable (fun y => w y ^ 2))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y ∈ K, h * P.oddPart (conv w (rho h)) y ≤ ε := by
  let n : ℝ := Fintype.card ι
  let a := ε/(1+n)
  have hn : 0 < 1+n := by unfold n; positivity
  have ha : 0 < a := div_pos he hn
  filter_upwards [conv_small hw h2 ha,self_mem_nhdsWithin] with h hb hh
  intro y _
  have h1 (u : V) : |h * conv w (rho h) u| ≤ a := by
    rw [abs_mul,abs_of_pos hh]
    exact hb u
  have hl : ∑ _i : ι, -a ≤ ∑ i, h * conv w (rho h) (P.mirror i y) :=
    Finset.sum_le_sum (fun i _ => (abs_le.mp (h1 _)).1)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hl
  simp only [oddPart,Pi.sub_apply,Finset.sum_apply,Function.comp_apply,mul_sub,Finset.mul_sum]
  have h2a : (1+n)*a = ε := mul_div_cancel₀ _ hn.ne'
  change n * -a ≤ _ at hl
  linarith [(abs_le.mp (h1 y)).2]

end Polygon

end RitzPk.PlanarV5.Regular
