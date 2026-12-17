import RitzMain.Realization.H01SmoothScalarComposition
import RitzPk.Certificates.ReactionBound
import RitzPk.Geometry.LinearClocks

/-! The common global finish on actual finite trial spaces. These are
conditional consumers, not the public existence theorem. Concrete full
spaces and actual mesh extrema are instantiated in separate files. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev MeasureTheory Set Filter RitzMain.Analysis.ScaleSelection
open scoped ENNReal Distributions Topology
variable {d : ℕ}

structure TrialStage (d : ℕ) where
  D : TopologicalSpace.Opens (E d)
  bounded : Bornology.IsBounded (D : Set (E d))
  V : Submodule ℝ (H01 D)
  finite : FiniteDimensional ℝ V
  supFinite : ∀ v : V, physicalEssentialSup D v ≠ ⊤

namespace TrialStage
variable (T : TrialStage d)

def ritz (hd : 2 ≤ d) : H01 T.D →L[ℝ] H01 T.D := by
  letI := T.finite
  exact finiteTrialRitz T.D T.V hd T.bounded

theorem ritz_mem (hd : 2 ≤ d) (w : H01 T.D) : T.ritz hd w ∈ T.V := by
  letI := T.finite
  exact finiteTrialRitz_mem T.D T.V hd T.bounded w

theorem ritz_variational (hd : 2 ≤ d) (w : H01 T.D) (v : T.V) :
    H01_dirichlet T.D (T.ritz hd w) v = H01_dirichlet T.D w v := by
  letI := T.finite
  exact finiteTrialRitz_variational T.D T.V hd T.bounded w v

def ambientRitz (Ω : TopologicalSpace.Opens (E d)) (h : T.D ≤ Ω) (hd : 2 ≤ d) : H01 Ω →L[ℝ] H01 Ω := by
  letI := T.finite
  exact innerFiniteTrialRitz T.D Ω h T.V hd T.bounded

theorem ambientRitz_mem (Ω : TopologicalSpace.Opens (E d)) (h : T.D ≤ Ω) (hd : 2 ≤ d) (w : H01 Ω) :
    T.ambientRitz Ω h hd w ∈ extendedTrial T.D Ω h T.V := by
  letI := T.finite
  exact innerFiniteTrialRitz_mem T.D Ω h T.V hd T.bounded w

theorem ambientRitz_variational (Ω : TopologicalSpace.Opens (E d)) (h : T.D ≤ Ω) (hd : 2 ≤ d)
    (w : H01 Ω) (v : extendedTrial T.D Ω h T.V) :
    H01_dirichlet Ω (T.ambientRitz Ω h hd w) v = H01_dirichlet Ω w v := by
  letI := T.finite
  exact innerFiniteTrialRitz_variational T.D Ω h T.V hd T.bounded w v

theorem ambientSupFinite (Ω : TopologicalSpace.Opens (E d)) (h : T.D ≤ Ω)
    (v : extendedTrial T.D Ω h T.V) : physicalEssentialSup Ω v ≠ ⊤ := by
  obtain ⟨u,hu,he⟩ := v.property
  change H01_inclusion h u = (v : H01 Ω) at he
  unfold physicalEssentialSup
  rw [← he,inclusion_eLpNorm]
  exact T.supFinite ⟨u,hu⟩
end TrialStage

structure PositiveStageCertificate (T : TrialStage d) (K : Set (E d)) (signal reaction : ℝ) where
  input : TestFunction T.D ℝ ⊤
  support : tsupport (input : E d → ℝ) ⊆ K
  nonnegative : ∀ x, 0 ≤ input x
  unit : eLpNorm (input : E d → ℝ) ∞ (volume.restrict (T.D : Set (E d))) = 1
  dual : T.V
  signal_bound : signal ≤ |H01_dirichlet T.D (H01_test T.D input) dual|
  allProbe : ∀ v : T.V, |H01_dirichlet T.D v dual| ≤ reaction*(physicalEssentialSup T.D v).toReal

namespace PositiveStageCertificate
variable {T : TrialStage d} {K : Set (E d)} {s C : ℝ}

def output (P : PositiveStageCertificate T K s C) (hd : 2 ≤ d) : ℝ≥0∞ :=
  physicalEssentialSup T.D (T.ritz hd (H01_test T.D P.input))

theorem output_bound (P : PositiveStageCertificate T K s C) (hd : 2 ≤ d) (hC : 0 < C) :
    P.output hd ≠ ⊤ ∧ s/C ≤ (P.output hd).toReal :=
  reaction_lower_bound T.D T.V (T.ritz hd) (T.ritz_mem hd) (T.ritz_variational hd)
    T.supFinite P.dual hC P.allProbe _ P.signal_bound

/-- The exact same current physical certificate is valid when zero-extended
into a containing ambient domain. No restriction of an arbitrary ambient
input to H01(D) is used. -/
theorem ambient_output_bound (P : PositiveStageCertificate T K s C) (hd : 2 ≤ d) (hC : 0 < C)
    (Ω : TopologicalSpace.Opens (E d)) (h : T.D ≤ Ω) :
    physicalEssentialSup Ω (T.ambientRitz Ω h hd (H01_inclusion h (H01_test T.D P.input))) ≠ ⊤ ∧
    s/C ≤ (physicalEssentialSup Ω (T.ambientRitz Ω h hd (H01_inclusion h (H01_test T.D P.input)))).toReal := by
  let z : extendedTrial T.D Ω h T.V := ⟨H01_inclusion h P.dual,⟨P.dual,P.dual.property,rfl⟩⟩
  apply reaction_lower_bound Ω _ _ (T.ambientRitz_mem Ω h hd) (T.ambientRitz_variational Ω h hd)
    (T.ambientSupFinite Ω h) z hC
  · intro v
    obtain ⟨u,hu,he⟩ := v.property
    change H01_inclusion h u = (v : H01 Ω) at he
    rw [← he]
    change |H01_dirichlet Ω (H01_inclusion h u) (H01_inclusion h P.dual)| ≤ _
    simp only [H01_dirichlet,H01_inclusion_gradient]
    unfold physicalEssentialSup
    rw [inclusion_eLpNorm]
    exact P.allProbe ⟨u,hu⟩
  · change s ≤ |H01_dirichlet Ω (H01_inclusion h (H01_test T.D P.input)) (H01_inclusion h P.dual)|
    simpa only [H01_dirichlet,H01_inclusion_gradient] using P.signal_bound
end PositiveStageCertificate

/-- A whole selected family gives the same-sequence logarithmic-power
conclusion for every later p and C. Structural c and γ precede the family;
no reindexing is performed. `μ` must be instantiated by actual diameters. -/
theorem positiveStageFamily_polylog (hd : 2 ≤ d) (T : ℕ → TrialStage d) (K : Set (E d))
    (c γ C L : ℝ) (hc : 0 < c) (hγ : 1 < γ) (hC : 0 < C) (hL : 0 < L)
    (P : ∀ J : ℕ, PositiveStageCertificate (T J) K (c*γ^J) C)
    (μ : ℕ → ℝ) (hlog : ∀ J : ℕ, 1 ≤ J → 1+|Real.log (μ J)| ≤ L*(1+(J:ℝ))) :
    ∀ p : ℝ, 0 ≤ p → Tendsto (fun J => ((P J).output hd).toReal / (1+|Real.log (μ J)|)^p) atTop atTop ∧
      ∀ A : ℝ, 0 < A → ∀ᶠ J : ℕ in atTop, A*(1+|Real.log (μ J)|)^p < ((P J).output hd).toReal := by
  have hg (J : ℕ) : (c/C)*γ^J ≤ ((P J).output hd).toReal := by
    have h := ((P J).output_bound hd hC).2
    convert h using 1 <;> ring
  intro p hp
  simpa only [mul_one] using same_sequence_polylog (γ := γ) (c := c/C) (B := L)
    (hMin := μ) (inputNorm := fun _ => 1) (outputNorm := fun J => ((P J).output hd).toReal)
    hγ (div_pos hc hC) hL (fun _ _ => rfl) hlog (fun J _ => hg J) p hp
end RitzPk
