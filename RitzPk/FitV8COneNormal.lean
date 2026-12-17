import RitzPk.FitV8COneRates
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.NodalImage
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentFixed FaithfulLift Set Metric MeasureTheory Filter
open scoped Classical NNReal Topology

variable {d q k : ℕ} {Ω B : TopologicalSpace.Opens (E d)} {hd : 2 ≤ d}
    {C : StructuralConstants d B} {ell Λ ν : ℝ} {F : StrongFamily B k hd .nonnegative C ell Λ ν}
    (X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F)

def SmallNormals : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
    ∃ N : Set (E d), Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ) N = 0 ∧
    ∀ x ∈ frontier (Ω : Set (E d)), X.globalHomeomorphism j x ∉ N →
      ∃ n v : E d, IsOutwardNormal Ω x n ∧
        IsOutwardNormal (F.stage j).trial.D (X.globalHomeomorphism j x) v ∧ dist v n < ε ∧
        ∀ p ∈ frontier (Ω : Set (E d)),
          dist (X.globalHomeomorphism j x) p =
            infDist (X.globalHomeomorphism j x) (frontier (Ω : Set (E d))) →
          ∃ w : E d, IsOutwardNormal Ω p w ∧ dist v n + dist v w < ε

theorem normal_limit {P : BoundaryPresentation Ω 1} (J : P.MixedJoins 1)
    (hempty : J.selected = ∅) (b : ℕ → ℝ≥0)
    (hb : Tendsto (fun j => (b j:ℝ)) atTop (𝓝 0)) (K : ℝ)
    (hp : ∀ j x, dist (X.globalHomeomorphism j x) x ≤ K*(F.stage j).maximum)
    (hn : ∀ j, MatchedOnly J (F.stage j).trial.D (X.globalHomeomorphism j) (2*(b j:ℝ))) :
    SmallNormals X := by
  intro ε he
  have hc := P.realization.mesh.bounded.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure
  have hu := J.normalContinuous
  rw [hempty,sdiff_empty] at hu
  obtain ⟨r,hr,hr'⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hu) (ε/3) (by positivity)
  have ht : Tendsto (fun j => 2*(K*(F.stage j).maximum)) atTop (𝓝 0) := by
    simpa using (F.maximumTendsToZero.const_mul K).const_mul 2
  filter_upwards [ht.eventually (gt_mem_nhds hr),
    hb.eventually (gt_mem_nhds (show 0 < ε/6 by positivity))] with j hj hj'
  obtain ⟨N,hN,hjN⟩ := hn j
  refine ⟨N,hN,?_⟩
  intro x hx hy
  have hv := J.normalValid
  rw [hempty,sdiff_empty] at hjN hv
  obtain ⟨v,hv',hnear⟩ := hjN x hx hy
  refine ⟨J.normal x,v,hv x hx,hv',by linarith,?_⟩
  intro p hpm hp'
  have hdist := (nearest_distance_le_twice hx hp').trans_lt
    ((mul_le_mul_of_nonneg_left (hp j x) (by norm_num : (0:ℝ) ≤ 2)).trans_lt hj)
  have hd' := hr' x hx p hpm hdist
  exact ⟨J.normal p,hv p hpm,by linarith [dist_triangle v (J.normal x) (J.normal p)]⟩

end RitzPk.Completion.Public.PolynomialHistory.NodalImage
