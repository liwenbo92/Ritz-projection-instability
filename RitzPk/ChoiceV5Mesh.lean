import RitzPk.ChoiceV5Series
import RitzPk.FixedV5Series
import RitzPk.MappedSequence
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace RitzPk.AffineInterior.Selection
open Finset Filter
open scoped Classical Topology
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Set MeasureTheory Completion Completion.Inputs
open scoped ENNReal Distributions
variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {hd : 2 ≤ d}
  {C : StructuralConstants d Ω} {ell Λ ν : ℝ}

def op (hd : 2 ≤ d) (k : ℕ) (M : MappedMesh Ω) :
    BaireInput Ω →L[ℝ] Lp ℝ ∞ (volume.restrict (Ω : Set (E d))) := by
  let T := M.pkStage k
  letI := T.finite
  exact (H01_finiteDimensionalLpTop T.D T.V T.supFinite).comp
    (((T.ritz hd).codRestrict T.V (T.ritz_mem hd)).comp (BaireInput.sobolevLinear Ω))

theorem op_norm (hd : 2 ≤ d) (k : ℕ) (M : MappedMesh Ω) (u : BaireInput Ω) :
    ‖op hd k M u‖ = (physicalEssentialSup Ω (mappedRitz hd k M u.sobolev)).toReal := by
  let T := M.pkStage k
  letI := T.finite
  exact H01_finiteDimensionalLpTop_norm T.D T.V T.supFinite
    ⟨T.ritz hd u.sobolev, T.ritz_mem hd u.sobolev⟩

theorem transfer (hd : 2 ≤ d) (k : ℕ) (M : MappedMesh Ω) (A : IntrinsicStage d)
    (h : A = IntrinsicStage.ofMesh M (fun _ => k)) (f : TestFunction A.domain ℝ ⊤) :
    ∃ g : TestFunction Ω ℝ ⊤, (g : E d → ℝ) = f ∧
      ‖op hd k M (BaireInput.ofTest g)‖ =
        (physicalEssentialSup A.domain (A.trial.ritz hd (H01_test _ f))).toReal ∧
      ‖H01_gradient Ω (H01_test Ω g)‖ = ‖H01_gradient A.domain (H01_test _ f)‖ ∧
      eLpNorm (g : E d → ℝ) ∞ (volume.restrict (Ω : Set (E d))) =
      eLpNorm (f : E d → ℝ) ∞ (volume.restrict (A.domain : Set (E d))) := by
  subst A
  exact ⟨f,rfl,op_norm hd k M (BaireInput.ofTest f),rfl,rfl⟩

end RitzPk.AffineInterior.Selection
