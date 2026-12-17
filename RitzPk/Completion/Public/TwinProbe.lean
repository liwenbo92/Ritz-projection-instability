import RitzPk.Completion.Core.PhysicalFamilies
import RitzPk.Completion.Geometry.PersistentCommonInputLocality

/-! A local test and the actual full-space dual for one stage. No
identification with a particular existentially selected source is needed.
The ambient domain may contain both the physical stage and an original
domain with neither of the latter two included in the other. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Twin
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry
open RitzPk.Completion.Geometry.PersistentCommonInput
open Set MeasureTheory
open scoped Classical ENNReal Distributions

variable {d k j : ℕ} {B V : TopologicalSpace.Opens (E d)}
  {hd : 2 ≤ d} {C : StructuralConstants d B} {ell Λ ν : ℝ}

structure Probe (F : StrongFamily B k hd .nonnegative C ell Λ ν) (j : ℕ)
    (V : TopologicalSpace.Opens (E d)) where
  inside : V ≤ B
  profile : TestFunction V ℝ ⊤
  bounds : ∀ x, 0 ≤ profile x ∧ profile x ≤ 1
  peak : ∃ x, profile x = 1
  energy : 3 ≤ d → 1 ≤ j →
    ‖H01_gradient V (H01_test V profile)‖ ≤ C.sourceEnergy * (1/2 : ℝ)^j
  dual : (F.stage j).ambientSpace B (F.inner j)
  supported : SupportedDual B (dual : H01 B) (V : Set (E d))
  reaction : ℝ
  reaction_pos : 0 < reaction
  allProbe : ∀ v : (F.stage j).ambientSpace B (F.inner j),
    |H01_dirichlet B v dual| ≤ reaction * (physicalEssentialSup B v).toReal
  signal : H01_dirichlet B (H01_inclusion inside (H01_test V profile)) dual =
    C.signal * C.growth^j * reaction

namespace Probe
variable {F : StrongFamily B k hd .nonnegative C ell Λ ν} (P : Probe F j V)

theorem dual_gradient : ∀ᵐ x ∂volume, x ∉ (V : Set (E d)) →
    H01_gradient B (P.dual : H01 B) x = 0 :=
  P.supported.gradientZero

theorem source_supported :
    SupportedDual B (H01_inclusion P.inside (H01_test V P.profile)) (V : Set (E d)) :=
  inclusion_supported _ _

theorem cross_zero {U : TopologicalSpace.Opens (E d)} (hU : U ≤ B)
    (h : Disjoint (U : Set (E d)) (V : Set (E d))) (u : H01 U) :
    H01_dirichlet B (H01_inclusion hU u) P.dual = 0 :=
  dirichlet_cross_zero B _ _ (U : Set (E d)) (V : Set (E d)) h
    (inclusion_supported hU u).gradientZero P.dual_gradient

/-- Every ambient input is allowed. Only its pairing with this actual
dual enters the estimate for the physical gradient-load Ritz solve. -/
theorem output_lower (u : H01 B) {a : ℝ}
    (ha : a * P.reaction ≤ |H01_dirichlet B u P.dual|) :
    a ≤ (physicalEssentialSup B ((F.stage j).ambientOperator B (F.inner j) hd u)).toReal := by
  let T := (F.stage j).trial
  let v : (F.stage j).ambientSpace B (F.inner j) :=
    ⟨T.ambientRitz B (F.inner j) hd u,T.ambientRitz_mem B (F.inner j) hd u⟩
  have he : H01_dirichlet B v P.dual = H01_dirichlet B u P.dual :=
    T.ambientRitz_variational B (F.inner j) hd u P.dual
  have h := P.allProbe v
  rw [he,mul_comm P.reaction] at h
  exact le_of_mul_le_mul_right (ha.trans h) P.reaction_pos

end Probe

end RitzPk.Completion.Public.PolynomialHistory.Twin
