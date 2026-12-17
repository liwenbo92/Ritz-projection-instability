import RitzPk.InnerV9Select
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RitzPk.FitV9.Tube.Fold
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter MeasureTheory
open RitzMain.Geometry.AffineInterpolation
open Completion Completion.Geometry Completion.Public Completion.Geometry.Prism
open QualitativeFlow PersistentReference PersistentFixed
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
open scoped Classical Topology NNReal ContDiff
variable {n m : ℕ} {D O : TopologicalSpace.Opens (E (n+1))}
  {M : BoundaryFittedMesh O} {L : Layer D O M m} {A : Batch D L.G}
attribute [local instance] ord
namespace Inner
open Foot Inter FullMappedNodal PolynomialNodal

open P18 GaugeLevel Presentation Steps
open PolynomialHistory PolynomialHistory.NodalImage PolynomialHistory.V09
variable {q : ℕ} {X : Base D} {R : FixedRealization (innerDomain X.B)} {V : Stage R 1}
  (J : Join X V) {M₀ : BoundaryFittedMesh V.domain} {W : Layer D V.domain M₀ m}
  {B : Batch D W.G}

open ProductError
abbrev Space (n : ℕ) := (E (n+1) × ℝ) × ℝ
abbrev Elt (n : ℕ) := E (n+1)
abbrev unit (n : ℕ) := affineBasisHull (FixedGrid.canonicalBasis (n+1))

theorem taylor (hq : 0 < q) {L : ℝ} (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 0 < H → ∀ (K : Set (Space n)) (G : Space n → Elt n)
      (v : Elt n → Space n), (∀ A : Space n →L[ℝ] ℝ, (fun x => A (v x)) ∈ totalDegreeSpace (n+1) q) →
      MapsTo v (unit n) K → Convex ℝ K →
      (∀ t ∈ K, DifferentiableAt ℝ G t) →
      (∀ a ∈ K, ∀ b ∈ K, dist (fderiv ℝ G a) (fderiv ℝ G b) ≤ L * dist a b) →
      (∀ x ∈ unit n, ∀ y ∈ unit n, dist (v x) (v y) ≤ L * H * dist x y) →
      ∀ x ∈ unit n, ∀ y ∈ unit n,
        dist (interp (FixedGrid.canonicalBasis (n+1)) q (G ∘ v) x - G (v x))
          (interp (FixedGrid.canonicalBasis (n+1)) q (G ∘ v) y - G (v y)) ≤
            C * H^2 * dist x y := by
  let D := diam (unit n)
  have hd : 0 ≤ D := diam_nonneg
  let A := L + 2*L*L*D
  have ha : 0 < A := by unfold A; positivity
  obtain ⟨C,hC,h⟩ := composition_secants (V:=Space n) (d:=n+1) hq ha
  refine ⟨C,hC,?_⟩
  intro H hH K G v hp hm hc hf hg hv
  let z := FixedGrid.canonicalBasis (n+1) 0
  have hz : z ∈ unit n := subset_convexHull ℝ _ (mem_range_self _)
  let r := L*H*D
  have hm' : MapsTo v (unit n) (K ∩ closedBall (v z) r) := by
    intro x hx
    exact ⟨hm hx,mem_closedBall.mpr ((hv x hx z hz).trans
      (mul_le_mul_of_nonneg_left (dist_le_diam_of_mem
        (affineBasisHull_isCompact _).isBounded hx hz) (by positivity)))⟩
  refine h H hH _ G v hp hm' (hc.inter (convex_closedBall _ _)) (fun t ht => hf t ht.1) ?_ ?_
  · intro a ha b hb
    rw [← dist_eq_norm]
    refine (hg a ha.1 b hb.1).trans ?_
    have he := (dist_triangle_right a b (v z)).trans
      (add_le_add (mem_closedBall.mp ha.2) (mem_closedBall.mp hb.2))
    refine (mul_le_mul_of_nonneg_left he hL.le).trans ?_
    unfold A r
    nlinarith only [mul_pos hL hH]
  intro x hx y hy
  exact (hv x hx y hy).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hH.le) dist_nonneg)

end Inner
end RitzPk.FitV9.Tube.Fold
end
