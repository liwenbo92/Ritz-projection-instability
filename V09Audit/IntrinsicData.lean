import RitzPk.FitV8Incident
import V09Audit.InteriorJet
import V09Audit.IntrinsicPatch
import V09Audit.SimplexExt

noncomputable section
set_option autoImplicit false
namespace RitzPk.Presentation.IntrinsicData
open RitzMain.Analysis.Sobolev
variable {d N q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Extend the original presentation, with a single choice for all moduli and exponents. -/
theorem extend (B : IntrinsicData Ω q N) (hd : 0 < d) :
    ∃ D : Data Ω q N, D.facets = B.facets ∧ D.β = B.β ∧
      (∀ α, D.Holder α ↔ B.Holder hd α) ∧ D.modulus = B.modulus hd :=
  B.assemble hd (fun σ h => face_extension σ B.β (B.regular σ h))

open RitzMain.Geometry Completion Completion.Geometry Set
open scoped Classical
structure Branch (B : IntrinsicData Ω q N) (g : ℕ) where
  pieces : Finset (Finset (Fin N))
  original : pieces ⊆ B.facets.biUnion (fun σ => σ.powerset.erase σ)
  exact : ∀ τ ∈ pieces, ∀ j : Fin d, ∃ p ∈ totalDegreeSpace N g,
    EqOn (fun x => B.β x j) p (face τ)
  branch : Finset (Fin N) → E d → E d
  continuous : ∀ σ ∈ B.facets, ContinuousOn (branch σ) (B.β '' face σ)
  extendsNormal : ∀ σ ∈ B.facets, ∀ z ∈ face σ, (∀ i ∈ σ, 0 < z i) →
    ∀ n, IsOutwardNormal Ω (B.β z) n → branch σ (B.β z) = n
  agree : ∀ σ ∈ B.facets, ∀ τ ∈ B.facets, ∀ x ∈ B.β '' face σ, x ∈ B.β '' face τ →
    x ∉ B.β '' carrier pieces → branch σ x = branch τ x

/-- The selected seams and incident branches do not change under extension.
The same presentation supports the lower-degree and top-degree alternatives. -/
theorem extend_incident (B : IntrinsicData Ω q N) (hd : 0 < d) :
    ∃ D : Data Ω q N, D.facets = B.facets ∧ D.β = B.β ∧
      (∀ α, D.Holder α ↔ B.Holder hd α) ∧ D.modulus = B.modulus hd ∧
      (D.HolderBelowOne ↔ ∀ α : ℝ, 0 < α → α < 1 → B.Holder hd α) ∧
      (∀ g, ∀ I : B.Branch g, ∃ J : IncidentAt D g, J.pieces = I.pieces ∧ J.branch = I.branch) ∧
      (∀ I : B.Branch q, ∃ J : Incident D, J.pieces = I.pieces ∧ J.branch = I.branch) := by
  obtain ⟨D,hf,hb,hh,hm⟩ := B.extend hd
  have lift (g) (I : B.Branch g) :
      ∃ J : IncidentAt D g, J.pieces = I.pieces ∧ J.branch = I.branch := by
    refine ⟨⟨I.pieces,?_,?_,I.branch,?_,?_,?_⟩,rfl,rfl⟩
    · rw [Data.skeleton,hf]; exact I.original
    · rw [hb]; exact I.exact
    · rw [hf,hb]; exact I.continuous
    · rw [hf,hb]; exact I.extendsNormal
    · rw [hf,hb]; exact I.agree
  refine ⟨D,hf,hb,hh,hm,?_,lift,?_⟩
  · simp only [Data.HolderBelowOne,hh]
  · intro I
    obtain ⟨J,hj,hk⟩ := lift q I
    exact ⟨⟨J.pieces,J.original,J.exact,J.branch,J.continuous,J.extendsNormal,J.agree⟩,hj,hk⟩

end RitzPk.Presentation.IntrinsicData
end
