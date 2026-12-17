import RitzPk.Completion.Public.SuppliedNormalizedConstruction
import RitzPk.Completion.Public.SuppliedCofinalConstruction
import RitzPk.Completion.Public.SuppliedWindowConstruction

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.SuppliedMeshConstruction
open RitzMain.Analysis.Sobolev (E)
open Filter Set
open scoped Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem cofinalReplacement_exists (hd : 2≤d) (k : ℕ) (hk : 1≤k)
    (B : SuppliedMappedFamily Ω) (N : NormalizedSupply B)
    (ell : ℝ) (hell : 0<ell) (hsub : CofinalSubpower B ell) :
    Nonempty (CofinalReplacementFamily B k hd ell) := by
  obtain ⟨P⟩ := SuppliedNormalized.normalizedInsertionBank_exists hd k hk B N
  exact SuppliedCofinal.cofinalFamily_of_bank hd B N P ell hell hsub

theorem usefulWindows_strong (hd : 2≤d) (k : ℕ) (hk : 1≤k)
    (B : SuppliedMappedFamily Ω) (N : NormalizedSupply B)
    (ell : ℝ) (hell : 0<ell) (windows : UsefulWindows B ell)
    (coarseHost : ∃a:ℝ,0<a ∧ ∀ᶠi in atTop,
      a*(B.mesh i).maxDiameter≤Metric.diam ((B.mesh i).T (N.host i)).cell) :
    SuppliedStrong B k hd ell := by
  obtain ⟨P⟩ := SuppliedNormalized.normalizedInsertionBank_exists hd k hk B N
  exact SuppliedWindow.suppliedStrong_of_bank hd B N P ell hell windows coarseHost

end RitzPk.Completion.Public.SuppliedMeshConstruction
