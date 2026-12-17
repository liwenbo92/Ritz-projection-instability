import RitzPk.PolyV5Harmonic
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

namespace Polygon
variable {ι : Type} (P : Polygon Ω ι) {h : ℝ}
local notation "K" => closure (Ω : Set V)

variable [Fintype ι] [Nonempty ι] {w : V → ℝ}

def ZeroTrace (Ω : TopologicalSpace.Opens V) (f : V → ℝ) :=
  ∀ x ∈ closure (Ω : Set V), x ∉ Ω → f x = 0

include P in
theorem nonpos (hw : LocallyIntegrable w volume) (h2 : Integrable (fun y => w y ^ 2))
    (hz : ∀ᵐ y ∂volume, y ∉ Ω → w y = 0)
    (ho : ∀ f, ContDiff ℝ ∞ f → ZeroTrace Ω f → (∫ y, w y * lap f y) = 0) :
    ∀ᵐ x ∂volume, x ∈ Ω → w x ≤ 0 := by
  filter_upwards [P.odd_limit hw hz] with x hx
  intro hi
  refine P.limit_nonpos (u:=fun h => P.oddPart (conv w (rho h)))
    (fun h hh => P.odd_smooth (conv_smooth hw (rho_compact hh) (rho_smooth h)))
    ?_ (P.odd_small hw h2) hi (hx hi)
  intro h hh y hy hg
  refine ⟨fun hny => P.odd_zero hy hny hg (fun i => P.conv_far hz hh i),?_⟩
  rw [P.odd_integral hw hh]
  exact ho _ (P.test_smooth h y) fun _ => P.test_zero hh hy hg

include P in
theorem orthogonal_zero (hw : LocallyIntegrable w volume) (h2 : Integrable (fun y => w y ^ 2))
    (hz : ∀ᵐ y ∂volume, y ∉ Ω → w y = 0)
    (ho : ∀ f, ContDiff ℝ ∞ f → ZeroTrace Ω f → (∫ y, w y * lap f y) = 0) :
    w =ᵐ[volume] 0 := by
  have hn : ∀ᵐ x ∂volume, x ∈ Ω → -w x ≤ 0 := by
    refine P.nonpos (w:=fun x => -w x) hw.neg (by simpa) ?_ ?_
    · filter_upwards [hz] with x hx ho
      simp [hx ho]
    · intro f hf ht
      simp only [neg_mul,integral_neg,ho f hf ht,neg_zero]
  filter_upwards [hn,P.nonpos hw h2 hz ho,hz] with x hx hy hz'
  by_cases hi : x ∈ Ω
  · exact le_antisymm (hy hi) (neg_nonpos.mp (hx hi))
  · exact hz' hi

end Polygon

end RitzPk.PlanarV5.Regular
