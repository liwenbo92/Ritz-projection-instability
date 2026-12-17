import RitzPk.UnchangedFixed
import RitzPk.Completion.Public.OneSidedRealization

noncomputable section
set_option autoImplicit false
namespace RitzPk
open Completion Completion.Public Completion.Geometry RitzMain.Analysis.Sobolev Set
open scoped NNReal
variable {d k : ℕ} {D : TopologicalSpace.Opens (E d)} {R : FixedRealization D}
    {C : StructuralConstants d D} {hd : 2 ≤ d} {ell Λ ν : ℝ}
    {F : StrongFamily D k hd .nonnegative C ell Λ ν} {M : ℕ → MappedMesh D}
def SameTopCells (P : MappedMesh D) (B : BoundaryFittedMesh D) : Prop :=
  range (fun i => (P.T i).cell) = range (simplicialTopCellHull B.complex)

end RitzPk
