import RitzPk.MatchV9Compact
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

open Inner

def Uniform (S : L.Start A) (q : ℕ) :=
  ∃ (r C a : ℝ) (b K : ℝ≥0), 0 < r ∧ 0 < C ∧ 0 < a ∧ 0 < (K:ℝ) ∧
    ∀ᶠ j in atTop, ∃ P : E (n+1) ≃ₜ E (n+1),
      LipschitzWith K P ∧ LipschitzWith K P.symm ∧ EqOn P id (ball 0 r)ᶜ ∧
      EqOn P id ((D : Set (E (n+1))) ∩ (O : Set (E (n+1)))) ∧
      HasUniformLipschitzBoundary (P '' (D : Set (E (n+1)))) a b ∧
      (∀ x, dist (P x) x ≤ C * dyadic j) ∧
      ∀ T : RawSubdivision A.fixed, Pattern S j T →
        EqOn P (NodalImage.nodal T.mesh q) (closure (D : Set (E (n+1))))

theorem uniform_maps (hq : 0 < q) (hb : Bornology.IsBounded (D : Set (E (n+1))))
    (hc : W.chart = J.prismMap (actual X)) (h : Realized J S q) : Uniform S q := by
  obtain ⟨r,L,K,C,b,A,F,_,_,_,_,hr,_,_,ha,hF,_,_,_,_,he⟩ := h
  obtain ⟨a,ha',hD,hs⟩ := exterior J hb
  obtain ⟨D₀,h₀,ht⟩ := truncate (D:=D) (L:=L) (q:=q) ha ha'
  have hL := X.A.L_pos
  have hap : 0 < a := zero_lt_one.trans_le ha'
  refine ⟨3*a,D₀+F*X.A.L,r/2,4*graphParameterFactor L,2*cost X K,by positivity,by positivity,
    half_pos hr,by exact_mod_cast (show (0:ℝ≥0) < 2*cost X K by unfold cost; positivity),?_⟩
  filter_upwards [he,ht,dyadic_tendsto_zero.eventually (gt_mem_nhds zero_lt_one)] with j hj htr hsmall
  obtain ⟨Z,_,hf,_,_,_,_,_,e,Y,hY,_,_,hu,_⟩ := hj
  obtain ⟨e',he'⟩ := htr _ _ hD (hs K Z) e
  obtain ⟨P,hP⟩ := Inner.motion J S hq hc e'
  refine ⟨P.home,P.lip,P.invLip,?_,?_,?_,?_,?_⟩
  · intro x hx
    have hh := hs K Z (show x ∈ (ball 0 a)ᶜ from fun h => hx (ball_subset_ball (by linarith : a ≤ 3*a) h))
    rw [hP,Homeomorph.trans_apply,hh]
    exact he' hx
  · intro x hx
    exact (P.agrees (subset_closure hx.1)).trans (constant_on_core S hq _ (subset_closure hx.1) hx.2)
  · rw [hP]
    have hw := e'.charts hu
    rw [Set.image_image] at hw
    exact hw
  · intro x
    rw [hP]
    refine (dist_triangle _ (move J.T Z x) _).trans ((add_le_add (e'.displacement _)
      (moved J Z (mul_pos hF (dyadic_pos j)) hf x)).trans ?_)
    have h₂ : dyadic j ^ 2 ≤ dyadic j := by rw [sq]; exact mul_le_of_le_one_right (dyadic_pos j).le hsmall.le
    nlinarith only [mul_le_mul_of_nonneg_left h₂ h₀.le]
  exact fun T hp => P.agrees.trans (unchanged S hq T hp).symm

end Match
end RitzPk.FitV9.Tube.Fold
end
