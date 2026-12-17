import RitzPk.Completion.Public.PolynomialHolderVolumeLevels
import RitzPk.Completion.Public.PolynomialAssembly

/-! P10. One reference, one dilation, and one geometry clock, selected
before solution degree and grading. Both public options depend on the
same open construction. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Set Filter Metric MeasureTheory
open scoped Topology Classical ENNReal Distributions NNReal

variable {d k q start gap : ℕ} {Ω B : TopologicalSpace.Opens (E d)}
  {err : ℝ → ℝ} {H : PersistentHistoryConstants d k} {C : StructuralConstants d B}
  {W : Levels q err start gap} {β : ℝ}

def dilated (R : FixedRealization Ω) (q : ℕ) (D t : ℝ) := fullVolumeModulus R q (D*t)

structure Prepared (P : BoundaryPresentation Ω q) (joins : P.MixedJoins q) where
  R : ReconstructedBoundaryReference P
  B : TopologicalSpace.Opens (E d)
  contains : Ω ≤ B
  bounded : Bornology.IsBounded (B : Set (E d))
  D : ℝ
  dilation : 1 ≤ D
  reg : ∀ i, RegularCellExtension (R.realization.mesh.T i) q
  holder : ∀ α : ℝ, 0 < α → α < 1 → ∀ i, TopDerivativeHolder q α
    (R.realization.mesh.T i).forward (R.realization.mesh.T i).refCell
  supplies : ∀ k : ℕ, 1 ≤ k → Nonempty (Supply R.realization R.core joins.selected B q k
    (polynomialInterpolationError q (dilated R.realization q D)))

/-- One sufficient reconstruction target. The conditions on charts
and their top derivatives are geometric. The clocks still use the
literal full volume modulus. No favorable, Holder or universal clock
is part of this input. -/
structure CommonVolume (P : BoundaryPresentation Ω q) (joins : P.MixedJoins q) where
  R : ReconstructedBoundaryReference P
  B : TopologicalSpace.Opens (E d)
  contains : Ω ≤ B
  bounded : Bornology.IsBounded (B : Set (E d))
  D : ℝ
  dilation : 1 ≤ D
  reg : ∀ i, RegularCellExtension (R.realization.mesh.T i) q
  transfer : JetTransfer P R.realization
  supplies : ∀ k : ℕ, 1 ≤ k → Nonempty (Supply R.realization R.core joins.selected B q k
    (polynomialInterpolationError q (dilated R.realization q D)))

namespace CommonVolume
variable {P : BoundaryPresentation Ω q} {joins : P.MixedJoins q} (U : CommonVolume P joins)

def prepare (hP : P.HolderBelowOne) : Prepared P joins where
  R := U.R
  B := U.B
  contains := U.contains
  bounded := U.bounded
  D := U.D
  dilation := U.dilation
  reg := U.reg
  holder := fun α ha hb => U.transfer.holder ha hb.le (hP α ha hb)
  supplies := U.supplies

theorem favorable (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hgood : FavorableLowerDensity (commonBoundaryModulus P))
    (hk : 1 ≤ k) {ell : ℝ} (hell : 0 < ell) :
    PolynomialStrong U.R.realization U.R.core joins.selected U.B q k hd ell .holderBelowOne := by
  obtain ⟨Z⟩ := U.supplies k hk
  apply Z.strong hd hq hell .holderBelowOne
  intro A ν hA hv s g
  exact U.transfer.favorable_volume_levels hq hgood (zero_lt_one.trans_le U.dilation)
    hA Z.H.rho_pos hv s g

theorem holder (hd : 2 ≤ d) (hq : 1 ≤ q) {α : ℝ} (ha : 0 < α)
    (ha1 : α < 1) (hP : P.Holder α) (hk : 1 ≤ k) {ell : ℝ} (hell : 0 < ell) :
    PolynomialStrong U.R.realization U.R.core joins.selected U.B q k hd ell (.holder α) := by
  obtain ⟨Z⟩ := U.supplies k hk
  apply Z.strong hd hq hell (.holder α)
  intro A ν hA hv s g
  exact U.transfer.holder_volume_levels hq ha ha1 hP (zero_lt_one.trans_le U.dilation)
    hA Z.H.rho_pos hv.2.2 s g

theorem continuous (hd : 2 ≤ d) (hq : 2 ≤ q)
    (hk : 1 ≤ k) {ell : ℝ} (hell : 0 < ell) :
    PolynomialStrong U.R.realization U.R.core joins.selected U.B q k hd ell .topContinuous := by
  obtain ⟨Z⟩ := U.supplies k hk
  apply Z.strong hd (by omega) hell .topContinuous
  intro A ν hA hv s g
  exact continuous_levels U.R.realization hq U.reg (zero_lt_one.trans_le U.dilation)
    hA Z.H.rho_pos hv.2 s g

end CommonVolume

namespace Prepared
variable {P : BoundaryPresentation Ω q} {joins : P.MixedJoins q} (U : Prepared P joins)

theorem subpower : SubpowerModulus (dilated U.R.realization q U.D) := by
  simpa only [dilated,one_mul] using! fullVolumeModulus_scaled_subpower
    U.R.realization U.reg U.holder zero_lt_one (zero_lt_one.trans_le U.dilation)

/-- The unscaled public geometry clock and the internal dilated one
use exactly the same levels. Their error predicates differ. -/
def forgetDilation (L : UniversalPolynomialClock q (dilated U.R.realization q U.D) 1) :
    UniversalReferenceClock U.R.realization q := by
  have hw := fullVolumeModulus_subpower U.R.realization U.reg U.holder
  refine ⟨1,zero_lt_one,U.reg,hw,⟨L.level,L.finer,L.excessMonotone,L.sublinear,?_⟩⟩
  intro n
  let t := polynomialDyadicScale 1 (L.level n)
  have ht : 0 ≤ t := (polynomialDyadicScale_pos zero_lt_one _).le
  have hle : t ≤ U.D*t := by simpa only [one_mul] using mul_le_mul_of_nonneg_right U.dilation ht
  exact (mul_le_mul_of_nonneg_left (hw.monotone ht (ht.trans hle) hle)
    (pow_nonneg ht (q-1))).trans (L.errorBudget n)

end Prepared

end RitzPk.Completion.Public.PolynomialHistory
