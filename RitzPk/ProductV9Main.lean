import RitzPk.ProductV9Local
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace RitzPk.FitV9.Tube.Fold
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter MeasureTheory
open RitzMain.Geometry.AffineInterpolation
open Completion Completion.Geometry Completion.Public Completion.Geometry.Prism
open QualitativeFlow.OriginalTiles
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {O Ω : TopologicalSpace.Opens (E d)}

open QualitativeFlow PersistentReference PersistentFixed
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
variable {R : FixedRealization Ω}

open PolynomialHistory
variable {n m : ℕ} {D O' : TopologicalSpace.Opens (E (n+1))}
  {M : BoundaryFittedMesh O'} {L : Layer D O' M m} {A : Batch D L.G}

open P18 GaugeLevel Presentation Steps
open PolynomialHistory PolynomialHistory.NodalImage PolynomialHistory.V09
variable {q N : ℕ}

open Inter
namespace ProductError
open Fiber
theorem lipschitz (hd : 2 ≤ n+1) (hb : Bornology.IsBounded (D : Set (E (n+1))))
    (hn : (D : Set (E (n+1))).Nonempty)
    (hl : HasOneSidedLipschitzBoundary (D : Set (E (n+1)))) :
    ∃ (X : Base D) (O : TopologicalSpace.Opens (E (n+1)))
      (R : Row (innerDomain X.B) O 1) (i : ℕ) (J : Join X (R.Y i))
      (H : AffineHierarchy (R.Y i).domain (Plain.core (R.Y i))),
      Margin X ∧ SameTopCells (R.Y i).mesh (Plain.core (R.Y i)) ∧ Plain.Assembly J H ∧
      ∀ᶠ m in atTop, Protected (H.mesh m) ∧
      ∃ L : Layer D (R.Y i).domain (H.mesh m) m,
        L.r = depth X ∧ L.chart = J.prismMap (actual X) ∧ ∃ (A : Batch D L.G) (Y : L.Start A), Y.Insertions ∧ Foot.Projected Y ∧
          Foot.AllNodes Y ∧ ∀ q : ℕ, 0 < q → ∃ (C b : ℝ) (U : ℝ≥0), 0 < C ∧ 0 < b ∧
            ∀ᶠ j in atTop, ∃ Z : Height X U, Sampled Y.order q j Z ∧
              (∀ p ∈ Inter.edge X, |Z.z p - X.b p| ≤ C * dyadic j) ∧
              (∀ x ∈ frontier ((R.Y i).domain : Set (E (n+1))), ∀ s : ℝ, |s| ≤ X.B.T →
                dist (J.prismMap Z (x,s)) (J.prismMap (actual X) (x,s)) ≤
                  C * dyadic j * X.A.L) ∧
              Exact J Y Z q j ∧ Local J Y Z q j b ∧
              (∃ g : E (n+1) → ℝ, ∀ w ∈ L.band,
                approx Y.order q j g (L.chart w) = Z.z (Join.base (R.Y i) w.1)) ∧
              Lifted Y Z (move J.T Z) (J.prismMap Z) := by
  obtain ⟨X,O,R,i,J,H,hm,hs,ha,h⟩ := exact_lifted hd hb hn hl
  refine ⟨X,O,R,i,J,H,hm,hs,ha,?_⟩
  filter_upwards [h] with m th
  obtain ⟨hp,L,hr,hc,A,S,h₁,h₂,h₃,hh⟩ := th
  refine ⟨hp,L,hr,hc,A,S,h₁,h₂,h₃,?_⟩
  intro q hq
  obtain ⟨C,U,hC,h⟩ := hh q hq
  obtain ⟨b,hb,hu⟩ := local_model J S hq hr
  refine ⟨C,b,U,hC,hb,?_⟩
  filter_upwards [h] with j hj
  obtain ⟨Z,hz,he,hf,hex,⟨g,hg⟩,hlift⟩ := hj
  exact ⟨Z,hz,he,hf,hex,hu U Z j g hg,⟨g,hg⟩,hlift⟩

end ProductError
end RitzPk.FitV9.Tube.Fold
end
