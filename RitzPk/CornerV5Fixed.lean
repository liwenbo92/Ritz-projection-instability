import RitzPk.CornerV5Graph
import RitzPk.CornerV5Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 80000
namespace RitzPk.CornerV5
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Completion
open scoped Classical ENNReal Distributions
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  (hd : 2 ≤ d) (hΩ : Bornology.IsBounded (Ω : Set (E d))) (M : BoundaryFittedMesh Ω)

open Completion.Inputs
open scoped Topology

open RitzMain.Analysis.ScaleSelection

def error (w : BaireInput Ω) := (physicalEssentialSup Ω
  (w.sobolev - meshRitz hd Ω hΩ 1 M w.sobolev)).toReal

def logH (B : BoundaryFittedMesh Ω) := 1 + |Real.log B.minDiameter|

theorem realized (B : ℕ → BoundaryFittedMesh Ω) :
    Realized (Lp ℝ ∞ (volume.restrict (Ω : Set (E d)))) (fun i => error hd hΩ (B i)) := by
  refine ⟨fun i => errorMap hd hΩ (B i),fun i w => ?_⟩
  unfold error
  rw [errorMap_eq]

theorem fixed_graph (B : ℕ → BoundaryFittedMesh Ω) (f : ℕ → BaireInput Ω)
    (hx : Tendsto f atTop (𝓝 0))
    (hh : ∀ i, 0 < (B i).maxDiameter) {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hl : ∀ i : ℕ, 1 ≤ i → logH (B i) ≤ D*(1+(i:ℝ)))
    (he : ∀ i : ℕ, 1 ≤ i → c*(B i).maxDiameter^2*(3/2:ℝ)^i ≤
      error hd hΩ (B i) (f i)) :
    FixedResult (fun i => error hd hΩ (B i)) f (fun i => (B i).maxDiameter)
      (fun i => (B i).minDiameter) := by
  letI := BaireInput.complete hΩ
  exact fixed_of_realized (X:=BaireInput Ω) (Y:=Lp ℝ ∞ (volume.restrict (Ω : Set (E d))))
    (fun i => error hd hΩ (B i)) (realized hd hΩ B)
    f (fun i => (B i).maxDiameter)
    (fun i => (B i).minDiameter) hx hh hc hD hl he

end RitzPk.CornerV5
