import RitzPk.Completion.Public.OneHostInterface
import RitzPk.Completion.Public.SuppliedMeshesInterface
import RitzPk.Completion.Public.SuppliedMeshConstruction
import RitzPk.Completion.Public.FixedRealizations
import RitzPk.Completion.Core.SignedCertificates
import RitzPk.Completion.Geometry.CalibratedClocks

/-! Supplied meshes and the exact allowed one-host operation.  Sparse
sequences, useful windows and every-enumerated-member completions have
different rate contracts.  The grading converse is seed-free. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter
open scoped Topology Distributions ENNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/- The exact OneHostReplacement interface is imported from OneHostInterface. -/

theorem M06_sufficient (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (B : SuppliedMappedFamily Ω) (N : NormalizedSupply B)
    (ell : ℝ) (hell : 0 < ell) (hsub : CofinalSubpower B ell) :
    Nonempty (CofinalReplacementFamily B k hd ell) := by
  exact SuppliedMeshConstruction.cofinalReplacement_exists hd k hk B N ell hell hsub

/-- Seed-free cofinal necessity. Choose the old normalized multiplier
exactly as ell*(2/ell)^p, so the retained half-maximum comparison already
absorbs both the factor two and the fixed length unit. Only cofinality
and eventual grading are used; no source, seed or growth is a premise. -/
theorem M06_necessary (B : SuppliedMappedFamily Ω)
    (ell : ℝ) (hell : 0 < ell) (index : ℕ → ℕ)
    (cofinal : Tendsto index atTop atTop)
    (R : ∀ j, OneHostReplacement (B.mesh (index j)))
    (positiveOld : ∀ i, 0 < (B.mesh i).minDiameter ∧ 0 < (B.mesh i).maxDiameter)
    (grade : ∀ Λ ν : ℝ, 0 < Λ → 1 < ν → ∀ᶠ j in atTop,
      Λ*((R j).mesh.maxDiameter)^ν ≤ (R j).mesh.minDiameter) :
    CofinalSubpower B ell := by
  intro p hp N
  let multiplier : ℝ := ell*(2/ell)^p
  have hmul : 0 < multiplier := mul_pos hell
    (Real.rpow_pos_of_pos (div_pos (by norm_num) hell) p)
  have hgraded := grade multiplier p hmul hp
  have hindex : ∀ᶠ j in atTop, N ≤ index j :=
    cofinal.eventually (eventually_ge_atTop N)
  obtain ⟨j,hj,hN⟩ := (hgraded.and hindex).exists
  have hH : 0 < (B.mesh (index j)).maxDiameter := (positiveOld (index j)).2
  have old := (R j).grading_converse multiplier p hmul.le
    (by linarith : 0 ≤ p) hH.le hj
  refine ⟨index j,hN,(le_div_iff₀ hell).mpr ?_⟩
  have identity : ((B.mesh (index j)).maxDiameter/ell)^p*ell =
      multiplier*((B.mesh (index j)).maxDiameter/2)^p := by
    have hscalar : (B.mesh (index j)).maxDiameter/ell =
        (2/ell)*((B.mesh (index j)).maxDiameter/2) := by ring
    rw [hscalar,Real.mul_rpow (div_nonneg (by norm_num) hell.le)
      (div_nonneg hH.le (by norm_num))]
    dsimp [multiplier]
    ring
  rw [identity]
  exact old

theorem M07 (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (B : SuppliedMappedFamily Ω) (N : NormalizedSupply B)
    (ell : ℝ) (hell : 0 < ell) (windows : UsefulWindows B ell)
    (coarseHost : ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in atTop,
      a*(B.mesh i).maxDiameter ≤ Metric.diam ((B.mesh i).T (N.host i)).cell) :
    SuppliedStrong B k hd ell := by
  exact SuppliedMeshConstruction.usefulWindows_strong hd k hk B N ell hell windows coarseHost

/-- Literal retained-minimum facts, common to M02/M03 and the converse.
They do not by themselves construct a host or prove its availability. -/
theorem M02_minimum_grading {D : TopologicalSpace.Opens (E d)}
    (old : MappedMesh D) (R : OneHostReplacement old)
    (Λ ν hostBudget : ℝ) (hΛ : 0 ≤ Λ) (hν : 0 ≤ ν)
    (hH : 0 ≤ R.mesh.maxDiameter)
    (hold : Λ*old.maxDiameter^ν ≤ old.minDiameter)
    (hhost : Λ*old.maxDiameter^ν ≤ hostBudget)
    (hmin : min old.minDiameter hostBudget ≤ R.mesh.minDiameter) :
    Λ*R.mesh.maxDiameter^ν ≤ R.mesh.minDiameter :=
  R.grading_from_two_budgets Λ ν hostBudget hΛ hν hH hold hhost hmin

end RitzPk.Completion.Public
