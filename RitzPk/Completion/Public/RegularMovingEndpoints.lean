import RitzPk.Completion.Public.RegularMovingStages
import RitzPk.Completion.Public.RegularSecondProjection
import RitzPk.Completion.Public.RegularSecondFamily

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Metric Filter
open PolynomialHistory RegularPhysical RegularPhysical.Moving
open scoped Classical NNReal Topology

variable {d m : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def RegularPhysical.Moving.controlOsc (P : ClosedFaces Ω m) (α H : ℝ) : Property d :=
  fun κ s f => Osc s α (projectionOscCost P κ α H) f

theorem RegularPhysical.Moving.osc_rule (P : ClosedFaces Ω m)
    (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    (hm : 1 ≤ m) {α H : ℝ} (ha : 0 < α) (ha' : α ≤ 1) (hH : 0 ≤ H)
    (ho : ∀ i, Osc (P.realization.mesh.referenceFace (P.cell i) (P.face i))
      α H (P.extension i).map) :
    Rule P (controlOsc P α H) where
  restrict := by
    intro κ s t f h hs
    exact ⟨fun x hx => hs.reg x (h hx),fun x hx y hy => hs.bound x (h hx) y (h hy)⟩
  available := by
    intro κ hk
    refine ⟨κ,hk,?_⟩
    intro S hs hh hr
    exact project_osc P S reg hk hs hh le_rfl hr hm ha ha' hH ho

end RitzPk.Completion.Public
