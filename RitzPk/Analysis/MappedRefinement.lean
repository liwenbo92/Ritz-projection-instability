import RitzPk.Analysis.FullMappedPk
import RitzPk.Polynomial.AffineSubstitution

noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev MeasureTheory Set

variable {d : ℕ} {ι κ ν : Type*}

/-- An affine reference subdivision of the specified original charts.
The identity of inverse coordinates is required on the actual fine cell,
so equality of geometric cell carriers alone is insufficient. -/
structure MappedSubdivision (coarseDegree : ι → ℕ) (coarse : ι → MappedCell d)
    (fineDegree : κ → ℕ) (fine : κ → MappedCell d) where
  parent : κ → ι
  reference : κ → E d →ᵃ[ℝ] E d
  subset : ∀ j, (fine j).cell ⊆ (coarse (parent j)).cell
  coordinate : ∀ j x, x ∈ (fine j).cell →
    (coarse (parent j)).inverse x = reference j ((fine j).inverse x)
  degree : ∀ j, coarseDegree (parent j) ≤ fineDegree j

namespace MappedSubdivision

def trans {degree₀ : ι → ℕ} {T₀ : ι → MappedCell d}
    {degree₁ : κ → ℕ} {T₁ : κ → MappedCell d}
    {degree₂ : ν → ℕ} {T₂ : ν → MappedCell d}
    (S : MappedSubdivision degree₀ T₀ degree₁ T₁)
    (T : MappedSubdivision degree₁ T₁ degree₂ T₂) :
    MappedSubdivision degree₀ T₀ degree₂ T₂ where
  parent := S.parent ∘ T.parent
  reference j := (S.reference (T.parent j)).comp (T.reference j)
  subset j := (T.subset j).trans (S.subset (T.parent j))
  coordinate j x hx := by
    rw [Function.comp_apply, S.coordinate (T.parent j) x (T.subset j hx),T.coordinate j x hx]
    rfl
  degree j := (S.degree (T.parent j)).trans (T.degree j)

/-- Produced full-space inclusion from a.e. physical representatives and
degree-preserving affine reference substitution. It makes no shared-face
nodal interpolation assumption. -/
theorem fullSpace_le (D : TopologicalSpace.Opens (E d))
    {coarseDegree : ι → ℕ} {coarse : ι → MappedCell d}
    {fineDegree : κ → ℕ} {fine : κ → MappedCell d}
    (S : MappedSubdivision coarseDegree coarse fineDegree fine) :
    fullMappedP D coarseDegree coarse ≤ fullMappedP D fineDegree fine := by
  intro u hu
  apply (mem_fullMappedP_iff D fineDegree fine u).mpr
  intro j
  obtain ⟨c,hc⟩ := (mem_fullMappedP_iff D coarseDegree coarse u).mp hu (S.parent j)
  have hp : (fun y => evalPolynomial c (S.reference j y)) ∈
      totalDegreeSpace d (fineDegree j) :=
    totalDegreeSpace_mono (S.degree j) (totalDegree_comp_affine ⟨c,rfl⟩ (S.reference j))
  obtain ⟨b,hb⟩ := (mem_totalDegreeSpace_iff _).mp hp
  refine ⟨b,?_⟩
  have hc' := hc.filter_mono (ae_mono (Measure.restrict_mono_set volume (S.subset j)))
  filter_upwards [hc',ae_restrict_mem (fine j).compactCell.isClosed.measurableSet] with x hx hxcell
  rw [hx]
  change evalPolynomial c ((coarse (S.parent j)).inverse x) =
    evalPolynomial b ((fine j).inverse x)
  rw [S.coordinate j x hxcell,hb]

end MappedSubdivision

/-- Original forward-map restriction actually implies the inverse
coordinate identity needed above, by the original chart inverse laws. -/
theorem inverse_coordinate_of_unchanged_map (coarse fine : MappedCell d)
    (A : E d →ᵃ[ℝ] E d) (hA : MapsTo A fine.refCell coarse.refCell)
    (hmap : EqOn fine.forward (coarse.forward ∘ A) fine.refCell) :
    ∀ x ∈ fine.cell, coarse.inverse x = A (fine.inverse x) := by
  intro x hx
  have hf := fine.mapsInverse hx
  have he := hmap hf
  have hinv := fine.rightInverse hx
  change fine.forward (fine.inverse x) = coarse.forward (A (fine.inverse x)) at he
  rw [hinv] at he
  calc
    coarse.inverse x = coarse.inverse (coarse.forward (A (fine.inverse x))) := congrArg coarse.inverse he
    _ = A (fine.inverse x) := coarse.leftInverse (hA hf)

/-- The corresponding whole-cell containment is produced from the same
map identity; it is not an extra consequence of polynomial geometry. -/
theorem cell_subset_of_unchanged_map (coarse fine : MappedCell d)
    (A : E d →ᵃ[ℝ] E d) (hA : MapsTo A fine.refCell coarse.refCell)
    (hmap : EqOn fine.forward (coarse.forward ∘ A) fine.refCell) :
    fine.cell ⊆ coarse.cell := by
  intro x hx
  have hf := fine.mapsInverse hx
  have he := hmap hf
  change fine.forward (fine.inverse x) = coarse.forward (A (fine.inverse x)) at he
  rw [fine.rightInverse hx] at he
  rw [he]
  exact coarse.mapsForward (hA hf)

/-- Build the complete nesting witness from retained forward charts. -/
def mappedSubdivisionOfUnchangedMaps
    (coarseDegree : ι → ℕ) (coarse : ι → MappedCell d)
    (fineDegree : κ → ℕ) (fine : κ → MappedCell d)
    (parent : κ → ι) (A : κ → E d →ᵃ[ℝ] E d)
    (hA : ∀ j, MapsTo (A j) (fine j).refCell (coarse (parent j)).refCell)
    (hmap : ∀ j, EqOn (fine j).forward ((coarse (parent j)).forward ∘ A j) (fine j).refCell)
    (hdegree : ∀ j, coarseDegree (parent j) ≤ fineDegree j) :
    MappedSubdivision coarseDegree coarse fineDegree fine where
  parent := parent
  reference := A
  subset j := cell_subset_of_unchanged_map _ _ _ (hA j) (hmap j)
  coordinate j := inverse_coordinate_of_unchanged_map _ _ _ (hA j) (hmap j)
  degree := hdegree

end RitzPk
