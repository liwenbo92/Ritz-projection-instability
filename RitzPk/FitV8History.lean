import RitzPk.FitV8Lift

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Set Filter Metric MeasureTheory
open scoped Topology Classical ENNReal Distributions NNReal

variable {d k q start gap : ℕ} {Ω B : TopologicalSpace.Opens (E d)}
  {err : ℝ → ℝ} {H : PersistentHistoryConstants d k} {C : StructuralConstants d B}
  {W : Levels q err start gap} {β : ℝ}

variable {R : FixedRealization Ω} {seams : Set (E d)} {G : PolynomialGeometryConstants}
  {T : History Ω C H W β}

namespace LimitComparison
variable (A : LimitComparison T R seams G)

variable {ell Λ ν : ℝ} (S : Ready H β start gap) (hd : 2 ≤ d)
    (hell : 0 < ell) (hΛ : 0 < Λ) (hν : 1 < ν) (paid : W.Paid (charge H Λ ν) ν H.rho)

def lifted : MovingReferenceHistory (A.extras S hd hell hΛ hν paid) where
  reference := T.reference
  unchanged := A.unchanged
  nested := T.referenceNested
  fullLift J := by
    apply SetLike.ext
    intro v
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact (A.lift J).forward.full_inclusion ⟨u,hu⟩
    · intro hv
      exact ⟨(A.lift J).backward.map v,(A.lift J).backward.full_inclusion ⟨v,hv⟩,A.right J v⟩
  interstageFromInitial _ _ _ := rfl
  interstagePointwise _ _ _ _ _ := rfl

end LimitComparison
end RitzPk.Completion.Public.PolynomialHistory
