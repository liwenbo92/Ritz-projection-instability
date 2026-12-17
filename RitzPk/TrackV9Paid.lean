import RitzPk.TrackV9Book
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace RitzPk.Completion.Public.PolynomialHistory.Centered
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzMain.Geometry.Collar
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open RitzPk.Completion.Geometry.PersistentReference
open Set Metric MeasureTheory SeedGrid
open scoped Classical

variable {n k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {S : EnclosedSeed (n+1) k} {hk : 0 < k} {K : S.CanonicalInputs hk}

open GridLedger
variable {D : Bank I K} {G : LocalGrids I}

open QualitativeFlow RitzMain.Geometry.OrderedRefinement

open RitzPk.FitV9.Tube.Fold
open RitzPk.FitV8.Step (p)
open Filter
open scoped Topology

open FaithfulLift AvailableScales
variable {Z : Roots I} {q : ℕ}

def Runs (U : Book Z k) (q : ℕ) (Λ ν : ℝ) (err : ℝ → ℝ)
    (test : (ℕ → ℕ) → (ℕ → ℕ) → Prop) : Prop :=
  ∃ W : Levels q err U.H.minimumClockGap U.H.minimumClockGap,
    W.Paid (charge U.H Λ ν) ν U.H.rho ∧ test W.m W.r ∧
    ∃ X : ReferenceRun R U.A W.m W.r, Recorded I k W.m W.r X.raw ∧
      Physical I k W.m W.r X.raw ∧ Exterior Z W.r X.raw ∧
      ∀ j, NodalImage.RefShape (X.raw j).mesh U.κ ∧
        (U.lo * dyadic (W.m j) ≤ (X.raw j).mesh.maxDiameter ∧
          (X.raw j).mesh.maxDiameter ≤ U.up * dyadic (W.m j)) ∧
        (∀ t, (((X.raw j).mesh.T t).cell ∩ frontier (Ω : Set (E (n+1)))).Nonempty →
          U.lo * dyadic (W.r j) ≤ diam ((X.raw j).mesh.T t).cell ∧
          diam ((X.raw j).mesh.T t).cell ≤ U.up * dyadic (W.r j)) ∧
        NodalImage.FineCurved (X.raw j).mesh (FixedChart.commonChartBound R * U.up) (dyadic (W.r j)) ∧
        physicalSectionScale (X.patch j).center (dyadic (W.m j) * U.A.η) ''
          closure (U.H.seed.geometry.outer : Set (E (n+1))) ⊆ hostAt U.chart (W.m j)

def Both (U : Book Z k) :=
  ∀ q : ℕ, 1 ≤ q → ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
    Runs U q Λ ν (fun t => t^q) (fun m r => r = m) ∧
    ∀ ω : ℝ → ℝ, SubpowerModulus ω →
      Runs U q Λ ν (polynomialInterpolationError q ω)
        (fun m r => ∃ a : ℝ, 1 < a ∧ a < ν ∧ r = shifted a 0 ∘ m ∧
          ∀ j, dyadic (r j) ≤ dyadic (m j)*U.H.rho^(j+1))

theorem both (U : Book Z k) : Both U := by
  intro q hq Λ ν hΛ hν
  let gap := U.H.minimumClockGap
  have hc := charge_pos (ν := ν) U.H hΛ
  constructor
  · obtain ⟨W,hw,_,_,_,_,he⟩ := single_levels hc U.H.rho_pos U.H.rho_lt_one.le hν q gap gap
    exact ⟨W,hw,he,U.place le_rfl le_rfl W⟩
  intro ω hw
  obtain ⟨L⟩ := universalPolynomialClock_exists q hq ω hw 1 zero_lt_one
  obtain ⟨W,hW,a,ha,ha',_,_,_,_,he,h⟩ := power_levels L hw hc U.H.rho_pos hν gap gap
  exact ⟨W,hW,⟨a,ha,ha',he,h⟩,U.place le_rfl le_rfl W⟩

end RitzPk.Completion.Public.PolynomialHistory.Centered
