import RitzPk.Completion.Public.PersistentPatchSurvival
import RitzPk.Completion.Public.PolynomialChartComparison
import RitzPk.Completion.Public.PolynomialCommonVolume

/-! A geometric inlet shared by the three interpolation budgets.
In the one-clock case only regular arithmetic progressions are needed.
The broader material keeps the full two-clock choice. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev Set Filter
open scoped Classical Topology

variable {n k q : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {core seams : Set (E (n+1))} {err : ℝ → ℝ}

def ClockRequest (q : ℕ) (err : ℝ → ℝ) :=
  ∀ {s g : ℕ}, Levels q err s g → Prop

def everyClock (q : ℕ) (err : ℝ → ℝ) : ClockRequest q err := fun _ => True
def singleClock (q : ℕ) : ClockRequest q (fun t => t^q) :=
  fun {s g} W => ∃ N M, g ≤ M ∧ W.m = coarse N M ∧ W.r = W.m

/-- The material is geometric apart from the fixed seed and catalogue.
In particular it contains no operator bound, convergence, strong family,
or successful full-space transport. -/
structure Construction (hd : 2 ≤ n+1) (R : FixedRealization Ω)
    (core seams : Set (E (n+1))) (B : TopologicalSpace.Opens (E (n+1)))
    (k : ℕ) (request : ClockRequest q err) where
  H : PersistentHistoryConstants (n+1) k
  A : Calibration H B
  G : PolynomialGeometryConstants
  support : A.support ⊆ core
  first : ℕ
  run : ∀ {s g : ℕ}, first ≤ s → H.minimumClockGap ≤ g →
    ∀ W : Levels q err s g, request W →
      ∃ Y : GeometricRun Ω A W, Y.Separated ∧ Nonempty (ChartComparison (Y.history hd) R seams G)

namespace Construction
variable {hd : 2 ≤ n+1}

def single (Z : Construction hd R core seams B k (singleClock q)) (hq : 1 ≤ q) :
    SingleSupply R core seams B q k := by
  refine geometricSingleSupply hd q Z.A Z.G Z.support Z.first ?_
  intro s g hs hg W N M hM hm hr
  obtain ⟨Y, _, ⟨Q⟩⟩ := Z.run hs hg W ⟨N, M, hM, hm, hr⟩
  exact ⟨Y, ⟨Q.comparison hd hq (Z.H.minimumClockGap_pos.trans_le hg)⟩⟩

def supply (Z : Construction hd R core seams B k (everyClock q err)) (hq : 1 ≤ q) :
    Supply R core seams B q k err := by
  refine geometricSupply hd q err Z.A Z.G Z.support Z.first ?_
  intro s g hs hg W
  obtain ⟨Y, _, ⟨Q⟩⟩ := Z.run hs hg W trivial
  exact ⟨Y, ⟨Q.comparison hd hq (Z.H.minimumClockGap_pos.trans_le hg)⟩⟩

theorem single_strong (Z : Construction hd R core seams B k (singleClock q))
    (hq : 1 ≤ q) {ell : ℝ} (hell : 0 < ell) :
    PolynomialSingleClockStrong R core seams B q k hd ell :=
  (Z.single hq).strong hd hell

theorem oneLess (Z : Construction hd R core seams B k
    (everyClock q (fun t => t^((q:ℝ)-1)))) (hq : 2 ≤ q) {ell : ℝ} (hell : 0 < ell) :
    PolynomialStrong R core seams B q k hd ell .oneLessLipschitz := by
  let S := Z.supply (by omega)
  apply S.strong hd (by omega) hell .oneLessLipschitz
  intro A ν hA hv start gap
  exact oneLess_levels hq hA S.H.rho_pos hv.2 start gap

end Construction

/-- The volume estimate and reconstruction are common to every solution
degree. No choice of a favorable grading or a geometry clock occurs here. -/
structure VolumeGeometry (hd : 2 ≤ n+1) (P : BoundaryPresentation Ω q)
    (joins : P.MixedJoins q) where
  R : ReconstructedBoundaryReference P
  B : TopologicalSpace.Opens (E (n+1))
  contains : Ω ≤ B
  bounded : Bornology.IsBounded (B : Set (E (n+1)))
  D : ℝ
  dilation : 1 ≤ D
  reg : ∀ i, RegularCellExtension (R.realization.mesh.T i) q
  transfer : JetTransfer P R.realization
  prepared : ∀ k : ℕ, 1 ≤ k → Nonempty (Construction hd R.realization R.core
    joins.selected B k (everyClock q (polynomialInterpolationError q (dilated R.realization q D))))

def VolumeGeometry.common {hd : 2 ≤ n+1} {P : BoundaryPresentation Ω q}
    {joins : P.MixedJoins q} (X : VolumeGeometry hd P joins) (hq : 1 ≤ q) :
    CommonVolume P joins where
  R := X.R
  B := X.B
  contains := X.contains
  bounded := X.bounded
  D := X.D
  dilation := X.dilation
  reg := X.reg
  transfer := X.transfer
  supplies k hk := (X.prepared k hk).map (fun Z => Z.supply hq)

end RitzPk.Completion.Public.PolynomialHistory
