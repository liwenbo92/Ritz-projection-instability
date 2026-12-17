import RitzPk.Completion.Core.Domains
import RitzPk.Completion.Core.SignedCertificates
import RitzPk.Completion.Geometry.CalibratedClocks

/-!
# Exact one-host replacement interface

The original record and its subdivision/grading consequences are moved
verbatim from SuppliedMeshes. This light interface has no generic seed
or nonlinear realization producer dependency. Its mathematical contract
is unchanged; the actual affine-host constructor is a separate module.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter
open scoped Topology Distributions ENNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

structure OneHostReplacement {D : TopologicalSpace.Opens (E d)} (old : MappedMesh D) where
  host : Fin old.n
  mesh : MappedMesh D
  parent : Fin mesh.n → Fin old.n
  reference : Fin mesh.n → E d →ᵃ[ℝ] E d
  referenceInto : ∀ j, MapsTo (reference j) (mesh.T j).refCell (old.T (parent j)).refCell
  unchanged : ∀ j, EqOn (mesh.T j).forward
    ((old.T (parent j)).forward ∘ reference j) (mesh.T j).refCell
  everyExterior : ∀ i, i ≠ host → ∃ j, mesh.T j = old.T i
  noExtraExterior : ∀ j, parent j ≠ host → mesh.T j = old.T (parent j)
  wholeOuterFacets : ∀ s : Finset (Fin (d+1)), s.card = d →
    ∃ j t, (mesh.T j).cell ⊆ (old.T host).cell ∧
      mesh.physicalFace j t = old.physicalFace host s
  faceToFace : mesh.FaceToFace
  compatible : mesh.CompatibleMaps
  boundary : mesh.BoundaryFitted
  maximumUpper : mesh.maxDiameter ≤ old.maxDiameter
  maximumLower : old.maxDiameter/2 ≤ mesh.maxDiameter
  minimumUpper : mesh.minDiameter ≤ old.minDiameter

namespace OneHostReplacement
variable {D : TopologicalSpace.Opens (E d)} {old : MappedMesh D} (R : OneHostReplacement old)

def subdivision (k : ℕ) : MappedSubdivision (fun _ => k) old.T (fun _ => k) R.mesh.T :=
  mappedSubdivisionOfUnchangedMaps _ _ _ _ R.parent R.reference R.referenceInto
    R.unchanged (fun _ => le_rfl)

theorem fullSpace_le (k : ℕ) : (old.pkStage k).V ≤ (R.mesh.pkStage k).V :=
  (R.subdivision k).fullSpace_le D

theorem grading_converse (Λ ν : ℝ) (hΛ : 0 ≤ Λ) (hν : 0 ≤ ν)
    (hH : 0 ≤ old.maxDiameter)
    (hgrade : Λ*R.mesh.maxDiameter^ν ≤ R.mesh.minDiameter) :
    Λ*(old.maxDiameter/2)^ν ≤ old.minDiameter :=
  retained_minimum_converse Λ ν old.minDiameter old.maxDiameter
    R.mesh.minDiameter R.mesh.maxDiameter hΛ hν hH
    R.maximumLower R.minimumUpper hgrade

theorem grading_from_two_budgets (Λ ν hostBudget : ℝ) (hΛ : 0 ≤ Λ) (hν : 0 ≤ ν)
    (hH : 0 ≤ R.mesh.maxDiameter)
    (hold : Λ*old.maxDiameter^ν ≤ old.minDiameter)
    (hhost : Λ*old.maxDiameter^ν ≤ hostBudget)
    (hmin : min old.minDiameter hostBudget ≤ R.mesh.minDiameter) :
    Λ*R.mesh.maxDiameter^ν ≤ R.mesh.minDiameter :=
  retained_minimum_grading Λ ν old.minDiameter old.maxDiameter
    R.mesh.minDiameter R.mesh.maxDiameter hostBudget hΛ hν hH
    R.maximumUpper hold hhost hmin

end OneHostReplacement

/-- Geometry degree is preserved by the same literal affine-reference
restriction used for full-space inclusion. -/
theorem OneHostReplacement.preserves_polynomial_geometry
    {D : TopologicalSpace.Opens (E d)} {M : MappedMesh D}
    (R : OneHostReplacement M) (q : ℕ) (h : M.PolynomialGeometryOn q) :
    R.mesh.PolynomialGeometryOn q := by
  intro i a
  obtain ⟨p,hp,he⟩ := h (R.parent i) a
  refine ⟨fun x => p (R.reference i x),totalDegree_comp_affine hp (R.reference i),?_⟩
  intro x hx
  calc
    (R.mesh.T i).forward x a = (M.T (R.parent i)).forward (R.reference i x) a :=
      congrArg (fun y : E d => y a) (R.unchanged i hx)
    _ = p (R.reference i x) := he (R.referenceInto i hx)

end RitzPk.Completion.Public
