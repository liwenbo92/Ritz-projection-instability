import RitzPk.Completion.Core.Domains

/-! The original layer requirements, independent of how a family is built. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter Metric MeasureTheory
open scoped Topology ENNReal Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def nonaffineCells (M : MappedMesh Ω) : Finset (Fin M.n) :=
  Finset.univ.filter (fun i => ¬ M.WholeMapAffine i)

structure BoundaryLayerGeometry (M : ℕ → MappedMesh Ω) where
  constant : ℝ
  positive : 0 < constant
  boundaryVertex : ∀ J i, ¬ (M J).WholeMapAffine i →
    ∃ a : Fin (d+1), ((M J).T i).forward ((M J).vertices i a) ∈ frontier (Ω : Set (E d))
  ownDiameterLayer : ∀ J i, ¬ (M J).WholeMapAffine i → ∀ x ∈ ((M J).T i).cell,
    infDist x (frontier (Ω : Set (E d))) ≤ Metric.diam ((M J).T i).cell
  countBound : ∀ J, 1 ≤ J →
    ((nonaffineCells (M J)).card : ℝ) ≤ constant * ((M J).maxDiameter)^((1 : ℝ)-(d : ℝ))
  volumeBound : ∀ J, 1 ≤ J →
    (volume (⋃ i ∈ nonaffineCells (M J), ((M J).T i).cell)).toReal ≤
      constant * (M J).maxDiameter
  eventuallyAffine : EventuallyAffineInterior M

end RitzPk.Completion.Public
