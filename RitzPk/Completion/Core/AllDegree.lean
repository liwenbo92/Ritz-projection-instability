import RitzPk.Completion.Planar.All
import RitzPk.Completion.HighDim.Spectral

/-! The two dimension branches give a seed in every admissible dimension. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion

theorem enclosedSeedExists (d k : ℕ) (hd : 2 ≤ d) (hk : 1 ≤ k) :
    Nonempty (EnclosedSeed d k) := by
  by_cases h : d = 2
  · subst d
    exact Planar.enclosedSeedExists k hk
  · exact HighDim.enclosedSeedExists d k (by omega) hk

theorem physicalSeedExists (d k : ℕ) (hd : 2 ≤ d) (hk : 1 ≤ k) :
    PhysicalSeedExists d k := by
  obtain ⟨S⟩ := enclosedSeedExists d k hd hk
  exact S.physicalSeedExists

end RitzPk.Completion
