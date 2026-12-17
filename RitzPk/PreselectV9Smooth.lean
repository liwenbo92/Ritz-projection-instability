import RitzPk.PreselectV9Main
import RitzPk.Completion.Public.TwinSmoothGeometry
import RitzPk.Completion.Public.TwinSmoothPlan
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.V09
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry Set MeasureTheory Filter Metric
open NodalImage RawSupply
open scoped Classical ENNReal Distributions Topology NNReal
variable {n q k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {hd : 2 ≤ n+1} {P : BoundaryPresentation Ω q} {J : P.MixedJoins q}
  {ω : ℝ → ℝ}

open PersistentFixed
/-- One smooth reference before the order is chosen. The reference of
each physical background is a raw subdivision of this very realization. -/
theorem smooth_preselection (hd : 2 ≤ n+1)
    (hΩ : Bornology.IsBounded (Ω : Set (E (n+1)))) (hne : (Ω : Set (E (n+1))).Nonempty)
    (hreg : OneSidedSmoothBoundary Ω) :
    ∃ (R : SmoothAffineCoreRealization Ω) (B : TopologicalSpace.Opens (E (n+1))),
    Bornology.IsBounded (B : Set (E (n+1))) ∧
    ∀ q : ℕ, 1 ≤ q → ∃ X : Row Ω B q,
    X.presentation.realization.toRegularRealization.toFixedRealization = Twin.underlying R ∧
    (∀ i, ∃ S : RawSubdivision (Twin.underlying R), X.base i = S.realization) ∧
    ∃ (hΩ : Ω ≤ B) (K : Set (E (n+1))), IsCompact K ∧ K ⊆ (Ω : Set (E (n+1))) ∧
      ∀ k : ℕ, 1 ≤ k → ∃ C : StructuralConstants (n+1) B, C.support = K ∧
        ∃ A : RegularGeometryConstants, ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
        ∃ F : StrongFamily B k hd .nonnegative C 1 Λ ν, Nonempty (X.Result hΩ A F) := by
  obtain ⟨R,I,hI,ha,ht⟩ := Twin.smooth_geometry_exact hd hΩ hne hreg
  obtain ⟨B,hB,hb,hbuf⟩ := buffer_exists hΩ
  refine ⟨R,B,hb,?_⟩
  intro q hq
  obtain ⟨P,J,he,hj,_,_,⟨tr⟩,hw⟩ := ht q
  let T := Twin.atOrder R tr
  rw [single_dilation] at hw
  obtain ⟨L⟩ := universalPolynomialClock_exists q hq _ hw 1 zero_lt_one
  obtain ⟨seed⟩ := enclosedSeedExists (n+1) 1 hd le_rfl
  obtain ⟨U,_⟩ := Twin.rated_grid (q := q) T I ha hd hB le_rfl seed
    (polynomialInterpolationError q (dilated (Twin.underlying R) q 1)) (Twin.local_grids (by omega) I)
  have hz := first_volume hd hq J (T := T) (I := I) hI.subset (R.regular q) hbuf U
  rw [single_dilation] at hz
  obtain ⟨Z⟩ := hz
  obtain ⟨X,hX,hS⟩ := preselect Z hj L
  exact ⟨X,by rw [hX]; exact he,hS,X.complete hd hq hb hne⟩
end RitzPk.Completion.Public.PolynomialHistory.V09
