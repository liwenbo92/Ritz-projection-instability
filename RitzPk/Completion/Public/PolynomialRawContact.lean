import RitzPk.Completion.Public.PolynomialNodalSeams
import RitzPk.Completion.Public.RegularClosedFaces

/-! The polynomial specialization of the closed-face argument. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.FaceJet
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.OrderedRefinement
open RitzPk.Completion.Geometry PersistentFixed Set CompatibleNodal
open scoped Classical BigOperators

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

variable (P : BoundaryPresentation Ω q)
  (S : RawSubdivision P.realization.toRegularRealization.toFixedRealization)
  (a : Fin P.count) (i : Fin S.mesh.n)

def contact : Set (E d) :=
  {x | x ∈ (S.mesh.T i).refCell ∧ (S.mesh.T i).forward x ∈
    P.realization.mesh.physicalFace (P.cell a) (P.face a)}

private theorem transition (R : FixedRealization Ω) (j k : Fin R.mesh.n) :
    ∃ s : Finset (Fin (d+1)), ∃ A : E d →ᵃ[ℝ] E d,
      (∀ x ∈ (R.mesh.T j).refCell, (R.mesh.T j).forward x ∈ (R.mesh.T k).cell →
        x ∈ R.mesh.referenceFace j s) ∧
      MapsTo A (R.mesh.referenceFace j s) (R.mesh.T k).refCell ∧
      EqOn ((R.mesh.T k).forward ∘ A) (R.mesh.T j).forward (R.mesh.referenceFace j s) :=
  ClosedFaces.transition R j k

private theorem contact_form :
    ∃ s : Finset (Fin (d+1)), ∃ A : E d →ᵃ[ℝ] E d,
      MapsTo A (P.realization.mesh.referenceFace (S.parent i) s)
        (P.realization.mesh.T (P.cell a)).refCell ∧
      EqOn ((P.realization.mesh.T (P.cell a)).forward ∘ A) (S.mesh.T i).forward
        (P.realization.mesh.referenceFace (S.parent i) s) ∧
      contact P S a i = (S.mesh.T i).refCell ∩
        (P.realization.mesh.referenceFace (S.parent i) s ∩
          A ⁻¹' (P.realization.mesh.referenceFace (P.cell a) (P.face a))) :=
  ClosedFaces.contact_form (ClosedFaces.ofPresentation P) S a i

theorem raw_contact :
    Convex ℝ (contact P S a i) ∧
      ∃ A : E d →ᵃ[ℝ] E d,
        MapsTo A (contact P S a i) (P.realization.mesh.referenceFace (P.cell a) (P.face a)) ∧
        EqOn ((P.extension a).map ∘ A) (S.mesh.T i).forward (contact P S a i) :=
  ClosedFaces.raw_contact (ClosedFaces.ofPresentation P) S a i

theorem contact_subset :
    contact P S a i ⊆ S.mesh.referenceFace i
      (Finset.univ.filter (fun j => physicalVertex S.mesh i j ∈
        P.realization.mesh.physicalFace (P.cell a) (P.face a))) :=
  ClosedFaces.contact_subset (ClosedFaces.ofPresentation P) S a i

theorem contact_eq :
    contact P S a i = S.mesh.referenceFace i
      (Finset.univ.filter (fun j => physicalVertex S.mesh i j ∈
        P.realization.mesh.physicalFace (P.cell a) (P.face a))) :=
  ClosedFaces.contact_eq (ClosedFaces.ofPresentation P) S a i

end RitzPk.Completion.Public.PolynomialHistory.FaceJet
