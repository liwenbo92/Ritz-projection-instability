import RitzPk.InnerV9Transport
import RitzPk.Completion.Public.QualitativeR64TransportGluing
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

variable {K : ℝ≥0} {Z : Height X K} {j : ℕ}

open FixedChart
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

open Fiber
variable (S : W.Start B)

set_option maxHeartbeats 3800000 in
theorem comparison (hq : 0 < q) (hr : W.r = depth X) (hc : W.chart = J.prismMap (actual X))
    (hp : Pieces V M₀ m) (K : ℝ≥0) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ (j : ℕ) (Z : Height X K), Exact J S Z q j →
      (∃ g : E (n+1) → ℝ, ∀ w ∈ W.band, approx S.order q j g (W.chart w) = Z.z (Join.base V w.1)) →
      (mesh S j).maxDiameter ≤ b * dyadic j ∧
      CellComparison (stage S.order j).realization q (move J.T Z) C (dyadic j) := by
  obtain ⟨b,L,hb,hL,hu⟩ := uniform S
  obtain ⟨P,hP,hp'⟩ := outer J hp
  obtain ⟨E,hE,hm⟩ := W.metric
  let A := commonChartBound B.fixed
  have hA : 0 < A := commonChartBound_pos _
  let k := (1+4*(K:ℝ))*E*A*L
  let Q := max P k
  have hQ : 0 < Q := hP.trans_le (le_max_left _ _)
  obtain ⟨C,hC,ht⟩ := taylor (n:=n) hq hQ
  refine ⟨C*L*A*(A*b),b,by positivity,hb,?_⟩
  rintro j Z hex ⟨g,hg⟩
  obtain ⟨hmax,he⟩ := hu j
  refine ⟨hmax,hex.1,?_⟩
  intro i
  let T := stage S.order j
  let h := diam (T.mesh.T i).refCell
  obtain ⟨hh,hs,hn⟩ := he i
  rcases S.built.tags (T.parent i) with ⟨s,h₀⟩|⟨U,h₀⟩
  · intro x hx y hy
    change dist (NodalImage.nodal T.mesh q x - move J.T Z x)
      (NodalImage.nodal T.mesh q y - move J.T Z y) ≤ _
    rw [core_error J Z hq T i h₀ x hx,core_error J Z hq T i h₀ y hy,dist_self]
    have := dyadic_pos j
    positivity
  obtain ⟨hcv,G,hG,hder,hpair⟩ := hp' U
  obtain ⟨v,hpoly,hv⟩ := parameter J S hq hr hc hg i h₀.symm
  have into : MapsTo v (unit n) (box X U) := by
    intro x hx
    obtain ⟨w,hw,_,hw',_⟩ := hv x hx
    rw [hw']; exact (hpair _ Z w hw).1
  have eval (x) (hx : x ∈ unit n) : move J.T Z (source S j i x) = G (v x) := by
    obtain ⟨w,hw,_,hw',_,he⟩ := hv x hx
    rw [hw',he]; exact (hpair _ Z w hw).2
  have lip (x) (hx : x ∈ unit n) (y) (hy : y ∈ unit n) :
      dist (v x) (v y) ≤ Q*h*dist x y := by
    obtain ⟨w,_,hw,ew,sw,_⟩ := hv x hx
    obtain ⟨z,_,hz,ez,sz,_⟩ := hv y hy
    have hd := (bounds S hL i hn hx hy).1
    rw [sw,sz] at hd
    rw [ew,ez]
    refine (pair_bound Z hw hz).trans ?_
    have hl := (hm w hw z hz).2.trans (mul_le_mul_of_nonneg_left hd hE.le)
    refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 1+4*(K:ℝ))).trans ?_
    have heq : (1+4*(K:ℝ))*(E*(A*(L*h*dist x y))) = k*h*dist x y := by unfold k; ring
    exact heq.le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) hh.le) dist_nonneg)
  have ht' := ht h hh _ G v hpoly into hcv hG (fun a ha b hb => (hder a ha b hb).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)) lip
  have he' (x) (hx : x ∈ unit n) (y) (hy : y ∈ unit n) :
      dist (residual J S j q Z (source S j i x)) (residual J S j q Z (source S j i y)) ≤
        C*h^2*dist x y := by
    rw [value_on_unit J S hq hex i v G eval x hx,value_on_unit J S hq hex i v G eval y hy]
    exact ht' x hx y hy
  intro x hx y hy
  refine (from_unit J S hL hh hC i hn he' x hx y hy).trans ?_
  rw [mul_assoc (C*L*A) (A*b)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs
    (show 0 ≤ C*L*A by positivity)) dist_nonneg

end Inner
end RitzPk.FitV9.Tube.Fold
end
