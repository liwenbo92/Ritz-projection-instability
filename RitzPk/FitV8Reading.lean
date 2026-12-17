import RitzPk.FitV8History
import RitzPk.FamilyBasic

noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8
open RitzMain.Analysis.Sobolev Completion Completion.Public Completion.Inputs Set MeasureTheory Filter
open scoped NNReal Topology Distributions
variable {d k : ℕ} {Ω B : TopologicalSpace.Opens (E d)}
    {hd : 2 ≤ d} {C : StructuralConstants d B} {ell Λ ν : ℝ}

structure Reading (R : FixedRealization Ω) (q : ℕ) (K : ℝ≥0)
    (G : PolynomialGeometryConstants) (F : StrongFamily B k hd .nonnegative C ell Λ ν) where
  motion : MovingPolynomialExtras Ω B q k hd C ell Λ ν F
  original : motion.original = R
  rate : QualitativePolynomialRates motion G
  history : MovingReferenceHistory motion
  complete : FullLimits motion history
  lip : ∀ j, LipschitzWith K (motion.globalHomeomorphism j)
  invLip : ∀ j, LipschitzWith K (motion.globalHomeomorphism j).symm
  neighborhood : ∃ U : Set (E d), IsOpen U ∧ C.support ⊆ U ∧
    ∀ j, EqOn (motion.globalHomeomorphism j) id U
  derivative : ∀ᵐ x ∂volume, x ∈ (Ω : Set (E d)) →
    Tendsto (fun j => fderiv ℝ (motion.globalHomeomorphism j) x) atTop
      (𝓝 (ContinuousLinearMap.id ℝ (E d)))
  grading : ∀ j, Λ * (F.stage j).maximum^ν ≤ (F.stage j).minimum
  positive : ∀ j, 0 < (F.stage j).minimum
  signal : ∀ j, C.signal*C.growth^j ≤ ((F.stage j).output hd (F.source j)).toReal
  energy : 3 ≤ d → ∀ j, ‖H01_gradient _ (H01_test _ (F.source j))‖ ≤ C.sourceEnergy*(1/2:ℝ)^j
  host : ℕ → Set (E d)
  separated : SeparatedHosts Ω C.support host
  support : ∀ j, tsupport (F.source j : E d → ℝ) ⊆ host j
  fixed : 3 ≤ d → ∃ D : DisjointPhysicalFamily B k,
    D.stage = F.stage ∧ D.host = host ∧ D.common = C.support ∧
    (∀ j x, D.source j x = F.source j x) ∧
    (∀ u j, familyOutput D hd u j =
      (physicalEssentialSup B ((F.stage j).ambientOperator B (F.inner j) hd u)).toReal) ∧
    D.γ = C.growth ∧ D.CE = 2 * C.sourceEnergy ∧ FamilyBasicRates D hd

end RitzPk.FitV8
namespace RitzPk.Completion.Public.QualitativeFlow
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentFixed PersistentReference FaithfulLift
open PolynomialHistory PolynomialHistory.NodalImage
open Set Metric Filter
open scoped NNReal Topology Classical

variable {d m q : ℕ} {Ω B : TopologicalSpace.Opens (E d)}

namespace Aligned
variable (V : Aligned Ω)

theorem interior_fixed {S : RawSubdivision V.R} {K : ℝ≥0} (Y : Stage S.realization q K)
    (x : E d) (hx : x ∈ interior (V.R.mesh.T (V.I.subdivision.parent V.I.cell)).cell ∩ (Ω : Set (E d))) : Y.home x = x := by
  have hx' := subset_closure hx.2
  rw [S.mesh.cover] at hx'
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
  have hparent : S.parent i = V.I.subdivision.parent V.I.cell := by
    by_contra h
    exact disjoint_left.mp (SuppliedNormalized.original_exterior_disjoint_interior V.R _ _ h)
      (S.physical_subset i hi) hx.1
  have ha : V.R.mesh.WholeMapAffine (S.parent i) := by rw [hparent]; exact V.affine
  obtain ⟨A,hA⟩ := ha
  refine Y.toMotion.fixed i ⟨A,?_⟩ hi
  change EqOn (S.mesh.T i).forward A (S.mesh.T i).refCell
  rw [S.forward_eq]
  exact hA.mono (S.referenceInto i)

end Aligned
end RitzPk.Completion.Public.QualitativeFlow
