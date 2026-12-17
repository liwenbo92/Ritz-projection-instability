import RitzPk.MatchV9Direct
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
def Tied (q : ℕ) (T : Target D q) :=
  T.R = B.fixed ∧ HEq T.I S.I ∧ HEq T.roots S.roots ∧
  ∃ (K L : ℝ≥0) (C F A : ℝ), 0 < C ∧ 0 < F ∧ 0 < A ∧
    ∀ᶠ j in atTop, ∃ (Z : Height X K)
      (e : Repair (stage S.order j).realization q (move J.T Z) A j L),
      Sampled S.order q j Z ∧ (∀ p ∈ Inter.edge X, |Z.z p - X.b p| ≤ F * dyadic j) ∧
      Exact J S Z q j ∧ CellComparison (stage S.order j).realization q (move J.T Z) C (dyadic j) ∧
      T.P j = (move J.T Z).trans e.map

theorem tied (hq : 0 < q) (hb : Bornology.IsBounded (D : Set (E (n+1))))
    (hc : W.chart = J.prismMap (actual X)) (h : Realized J S q) :
    ∃ T : Target D q, Tied J S q T := by
  obtain ⟨r,L,K,C,b,A,F,_,_,_,_,hr,hC,_,ha,hF,_,_,_,_,he⟩ := h
  obtain ⟨a,ha',hD,hs⟩ := exterior J hb
  obtain ⟨D₀,h₀,ht⟩ := truncate (D:=D) (L:=L) (q:=q) ha ha'
  have hL := X.A.L_pos
  have aux : ∀ᶠ j in atTop, ∃ P : E (n+1) ≃ₜ E (n+1),
      (LipschitzWith (2*cost X K) P ∧ LipschitzWith (2*cost X K) P.symm ∧
      EqOn P id (ball 0 (3*a))ᶜ ∧ EqOn P id ((D : Set (E (n+1))) ∩ (V.domain : Set (E (n+1)))) ∧
      HasUniformLipschitzBoundary (P '' (D : Set (E (n+1)))) (r/2) (4*graphParameterFactor L) ∧
      (∀ x, dist (P x) x ≤ (D₀+F*X.A.L) * dyadic j) ∧
      ∀ T : RawSubdivision B.fixed, Pattern S j T →
        EqOn P (NodalImage.nodal T.mesh q) (closure (D : Set (E (n+1))))) ∧
      ∃ (Z : Height X K) (e : Repair (stage S.order j).realization q (move J.T Z) D₀ j L),
      Sampled S.order q j Z ∧ (∀ p ∈ Inter.edge X, |Z.z p - X.b p| ≤ F * dyadic j) ∧
      Exact J S Z q j ∧ CellComparison (stage S.order j).realization q (move J.T Z) C (dyadic j) ∧
      P = (move J.T Z).trans e.map := by
    filter_upwards [he,ht,dyadic_tendsto_zero.eventually (gt_mem_nhds zero_lt_one)] with j hj htr hsmall
    obtain ⟨Z,hz,hf,hex,_,_,_,hcomp,e,Y,hY,_,_,hu,_⟩ := hj
    obtain ⟨e',he'⟩ := htr _ _ hD (hs K Z) e
    obtain ⟨P,hP⟩ := Inner.motion J S hq hc e'
    refine ⟨P.home,⟨P.lip,P.invLip,?_,?_,?_,?_,?_⟩,Z,e',hz,hf,hex,hcomp,hP⟩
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

  obtain ⟨j₀,hj⟩ := eventually_atTop.mp aux
  choose P hP using fun j => hj (max j₀ j) (le_max_left _ _)
  have hi := S.I.subdivision.physical_subset S.I.cell
  rw [S.parent] at hi
  have hk : 0 < (2*cost X K:ℝ≥0) := by unfold cost; positivity
  refine ⟨⟨B.fixed,S.I,S.roots,by rw [S.parent]; exact S.affine,
    _,D.isOpen.inter V.domain.isOpen,subset_inter S.I.support_inside (hi.trans S.inside),
    inter_subset_left,P,3*a,2*cost X K,by exact_mod_cast hk,D₀+F*X.A.L,r/2,4*graphParameterFactor L,
    by positivity,half_pos hr,?_⟩,rfl,HEq.rfl,HEq.rfl,K,L,C,F,D₀,hC,hF,h₀,?_⟩
  · filter_upwards [eventually_ge_atTop j₀] with j h
    have hw := (hP j).1
    rw [max_eq_right h] at hw
    exact hw
  filter_upwards [eventually_ge_atTop j₀] with j h
  have hw := (hP j).2
  rw [max_eq_right h] at hw
  exact hw

end Match
end RitzPk.FitV9.Tube.Fold
end
