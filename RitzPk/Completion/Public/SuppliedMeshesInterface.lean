import RitzPk.Completion.Public.OneHostInterface
import RitzPk.Completion.Core.SignedCertificates
import RitzPk.Completion.Geometry.CalibratedClocks

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter
open scoped Topology Distributions ENNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/- The exact OneHostReplacement interface is imported from OneHostInterface. -/

/-- The supplied family is fixed first.  These normalized-host facts
are geometric premises, not completion or expansion hypotheses. -/
structure NormalizedSupply (B : SuppliedMappedFamily Ω) where
  compatible : ∀ i, (B.mesh i).CompatibleMaps ∧ (B.mesh i).BoundaryFitted
  host : ∀ i, Fin (B.mesh i).n
  L : ℝ
  L_pos : 0 < L
  normalized : ∀ i, ∀ x ∈ ((B.mesh i).T (host i)).refCell,
    ∀ y ∈ ((B.mesh i).T (host i)).refCell,
    (Metric.diam ((B.mesh i).T (host i)).cell/L)*dist x y ≤
      dist (((B.mesh i).T (host i)).forward x) (((B.mesh i).T (host i)).forward y) ∧
    dist (((B.mesh i).T (host i)).forward x) (((B.mesh i).T (host i)).forward y) ≤
      L*Metric.diam ((B.mesh i).T (host i)).cell*dist x y
  compact : Set (E d)
  compactness : IsCompact compact
  interior : compact ⊆ (Ω : Set (E d))
  hostInCompact : ∀ᶠ i in atTop, ((B.mesh i).T (host i)).cell ⊆ compact
  compactExhaustion : B.CompactExhaustion

def CofinalSubpower (B : SuppliedMappedFamily Ω) (ell : ℝ) : Prop :=
  ∀ p : ℝ, 1 < p → ∀ N : ℕ, ∃ i : ℕ, N ≤ i ∧
    ((B.mesh i).maxDiameter/ell)^p ≤ (B.mesh i).minDiameter/ell

def UsefulWindows (B : SuppliedMappedFamily Ω) (ell : ℝ) : Prop :=
  ∀ Λ ν : ℝ, 0 < Λ → 1 < ν → ∃ K A T0 : ℝ, 1 ≤ K ∧ 0 ≤ A ∧
    ∀ T : ℝ, T0 ≤ T → ∃ i : ℕ,
      T ≤ Real.log (ell/(B.mesh i).maxDiameter)/Real.log 2 ∧
      Real.log (ell/(B.mesh i).maxDiameter)/Real.log 2 ≤ K*T+A ∧
      Λ*((B.mesh i).maxDiameter)^ν ≤ (B.mesh i).minDiameter

/-- Sparse conclusion: one cofinal sequence meets all later grading
pairs and defeats all logarithmic powers; linear log in the index is
not a field.  The actual same replaced mesh is used throughout. -/
structure CofinalReplacementFamily (B : SuppliedMappedFamily Ω) (k : ℕ)
    (hd : 2 ≤ d) (ell : ℝ) where
  index : ℕ → ℕ
  cofinal : Tendsto index atTop atTop
  replace : ∀ j, OneHostReplacement (B.mesh (index j))
  support : Set (E d)
  compact : IsCompact support
  supportInside : support ⊆ (Ω : Set (E d))
  (signal growth reaction shape : ℝ)
  signal_pos : 0 < signal
  growth_gt_one : 1 < growth
  reaction_pos : 0 < reaction
  shape_pos : 0 < shape
  certificate : ∀ j, SignedStageCertificate ((replace j).mesh.pkStage k)
    support (signal*growth^j) reaction
  shapeBound : ∀ j, (replace j).mesh.ShapeBound shape
  supportInStage : ∀ j, support ⊆ (B.domain (index j) : Set (E d))
  everyGrading : ∀ Λ ν : ℝ, 0 < Λ → 1 < ν → ∀ᶠ j in atTop,
    Λ*((replace j).mesh.maxDiameter)^ν ≤ (replace j).mesh.minDiameter
  allLogPowers : ∀ p : ℝ, 0 ≤ p → Tendsto (fun j =>
    ((certificate j).output hd).toReal/(logScale ell (replace j).mesh.minDiameter)^p)
      atTop atTop
  (logSignal logExponent : ℝ)
  logSignal_pos : 0 < logSignal
  logExponent_pos : 0 < logExponent
  logarithmicGrowth : ∀ᶠ j in atTop,
    logSignal * Real.exp (logExponent * logScale ell (replace j).mesh.minDiameter /
      Real.log (2+logScale ell (replace j).mesh.minDiameter)) ≤
        ((certificate j).output hd).toReal
  energyConstant : ℝ
  energyConstant_nonneg : 0 ≤ energyConstant
  energy : 3 ≤ d → ∀ j,
    ‖H01_gradient (B.domain (index j)) (H01_test _ (certificate j).input)‖ ≤
      energyConstant*(1/2 : ℝ)^j

/-- Strong useful windows may depend on the requested grading pair.
The supplied family itself and its shape/normalization are fixed first. -/
def SuppliedStrong (B : SuppliedMappedFamily Ω) (k : ℕ) (hd : 2 ≤ d) (ell : ℝ) : Prop :=
  StrongTheorem Ω k hd .nonnegative ell (fun C Λ ν F =>
    ∃ index : ℕ → ℕ, Tendsto index atTop atTop ∧
      ∃ R : ∀ J, OneHostReplacement (B.mesh (index J)),
        ∀ J, F.stage J = .mapped (B.domain (index J)) (R J).mesh)

end RitzPk.Completion.Public
