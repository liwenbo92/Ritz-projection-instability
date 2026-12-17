import RitzPk.MatchV9Global
import RitzPk.ExteriorData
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
namespace Match
open Foot Inter FullMappedNodal PolynomialNodal

open P18 GaugeLevel Presentation Steps
open PolynomialHistory PolynomialHistory.NodalImage PolynomialHistory.V09
variable {q : ℕ} {X : Base D} {R : FixedRealization (innerDomain X.B)} {V : Stage R 1}
  (J : Join X V) {M₀ : BoundaryFittedMesh V.domain} {W : Layer D V.domain M₀ m}
  {B : Batch D W.G}

open ProductError

variable {K : ℝ≥0} {Z : Height X K} {j : ℕ}

open FixedChart
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

open Fiber
variable (S : W.Start B)

variable {U : FixedRealization Ω} {P : Order U.mesh}

theorem exterior (hb : Bornology.IsBounded (D : Set (E (n+1)))) :
    ∃ r : ℝ, 1 ≤ r ∧ (D : Set (E (n+1))) ⊆ ball 0 r ∧
      ∀ (K : ℝ≥0) (Z : Height X K), EqOn (move J.T Z) id (ball 0 r)ᶜ := by
  have ha := hb.subset X.B.proxy_subset
  have hf := ha.closure.subset (frontier_subset_closure (s := (X.B.proxy : Set (E (n+1)))))
  let f := fun w : E (n+1) × ℝ => X.A.ray w.1 w.2
  have h : Bornology.IsBounded (band X.B) := by
    apply ((((isCompact_iff_isClosed_bounded.mpr ⟨isClosed_frontier,hf⟩).prod
      (isCompact_Icc (a := -X.B.T) (b := X.B.T))).image
        (show Continuous f from X.A.ray_smooth.continuous)).isBounded).subset
    rintro _ ⟨p,hp,t,ht,rfl⟩
    exact ⟨(p,t),⟨(X.B.proxy_edge _).mpr hp,abs_le.mp ht⟩,rfl⟩
  have hc := (isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,h.closure⟩).image
    (J.full (actual X)).continuous
  obtain ⟨r,hr⟩ := (hb.union hc.isBounded).subset_ball (0 : E (n+1))
  have hs := hr.trans (ball_subset_ball (le_max_right 1 r))
  refine ⟨_,le_max_left _ _,subset_union_left.trans hs,?_⟩
  intro K Z x hx
  obtain ⟨y,rfl⟩ := (J.full (actual X)).surjective x
  have hy : y ∉ band X.B := fun h => hx (hs (Or.inr ⟨y,subset_closure h,rfl⟩))
  refine (congrArg (J.full Z) ((J.full (actual X)).symm_apply_apply y)).trans ?_
  change J.T (Z.lift y) = J.T ((actual X).lift y)
  rw [Z.off hy,(actual X).off hy]

open Inner
theorem truncate {A r : ℝ} {L : ℝ≥0} (ha : 0 < A) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∀ (U : FixedRealization D) (P : E (n+1) ≃ₜ E (n+1)),
      (D : Set (E (n+1))) ⊆ ball 0 r → EqOn P id (ball 0 r)ᶜ →
      Repair U q P A j L → ∃ e : Repair U q P C j L, EqOn e.map id (ball 0 (3*r))ᶜ := by
  obtain ⟨C,δ,hC,hδ,hx⟩ := SecantAmbient.exists_uniform (d:=n+1) (by omega) A ha.le L
  refine ⟨C,hC,?_⟩
  filter_upwards [dyadic_tendsto_zero.eventually (gt_mem_nhds (lt_min hδ zero_lt_one))] with j hj
  intro U P hD hp e
  have hb : P '' (D : Set (E (n+1))) ⊆ ball 0 r := by
    rintro _ ⟨x,hd,rfl⟩
    by_contra h
    have he : P x = x := P.injective (hp h)
    exact h (he.symm ▸ hD hd)
  have hc : ∀ x ∈ closure (P '' (D : Set (E (n+1)))), ‖x‖ ≤ r := by
    intro x h
    simpa using mem_closedBall.mp (closure_minimal (hb.trans ball_subset_closedBall) isClosed_closedBall h)
  have ht := (lt_min_iff.mp hj).2
  have hd := dyadic_pos j
  obtain ⟨Z,hin,hout,hv,hs⟩ := prescribe (zero_lt_one.trans_le hr) hc
    (mul_nonneg ha.le (sq_nonneg _)) (mul_nonneg ha.le hd.le)
    (fun x _ => e.displacement x) (fun x _ => (e.displacement x).trans (by
      rw [sq,← mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))) (fun x _ y _ => e.residual x y)
  obtain ⟨E⟩ := hx _ hd.le (lt_min_iff.mp hj).1.le _ Z hv hs
  exact ⟨{ E with agrees := fun _ h => (E.agrees (Or.inl h)).trans ((hin h).trans (e.agrees h)) },
    fun x h => (E.agrees (Or.inr (by simpa using h))).trans (hout x (by simpa using h))⟩

end Match
end RitzPk.FitV9.Tube.Fold
end
