import RitzPk.HeightV9Main
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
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
namespace Fiber
open Foot Inter FullMappedNodal PolynomialNodal

open P18 GaugeLevel Presentation Steps
open PolynomialHistory PolynomialHistory.NodalImage PolynomialHistory.V09
variable {q : ℕ} {X : Base D} {R : FixedRealization (innerDomain X.B)} {V : Stage R 1}
  (J : Join X V) {M₀ : BoundaryFittedMesh V.domain} {W : Layer D V.domain M₀ m}
  {B : Batch D W.G}

theorem tip (hc : W.chart = J.prismMap (actual X)) {x : E (n+1)}
    (hx : x ∈ frontier (V.domain : Set (E (n+1)))) :
    W.chart (x,0) = Inter.chart X (Join.base V x) := by
  rw [hc,Join.prismMap,X.A.ray_zero]
  have h : (actual X).home (Join.base V x) ∈
      frontier ((actual X).home '' (X.B.proxy : Set (E (n+1)))) := by
    rw [← Homeomorph.image_frontier]
    exact mem_image_of_mem _ ((X.B.proxy_edge _).mpr (Join.base_label hx))
  exact J.fixed_graph (actual X) h

theorem field (hc : W.chart = J.prismMap (actual X)) :
    ∃ (g : E (n+1) → ℝ) (K : ℝ≥0), LipschitzWith K g ∧
      EqOn (g ∘ Inter.chart X) X.b (Inter.edge X) ∧
      ∀ w ∈ W.band, g (W.chart w) = X.b (Join.base V w.1) := by
  let f := fun u => X.b (Join.base V (Function.invFunOn W.chart W.band u).1)
  have he (w) (h : w ∈ W.band) : f (W.chart w) = X.b (Join.base V w.1) := by
    unfold f; rw [W.inj.leftInvOn_invFunOn h]
  obtain ⟨C,hC,hl⟩ := W.metric
  let K := X.K * 4 * Real.toNNReal C
  have hf : LipschitzOnWith K f (W.chart '' W.band) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨w,hw,rfl⟩ _ ⟨z,hz,rfl⟩
    rw [he w hw,he z hz]
    refine (X.lip.dist_le_mul _ (Join.base_label hw.1) _ (Join.base_label hz.1)).trans ?_
    have ht := (Join.bases (Y:=V) w.1 z.1).1.trans
      (mul_le_mul_of_nonneg_left ((show dist w.1 z.1 ≤ dist w z from
        le_max_left _ _).trans (hl w hw z hz).2) (by norm_num))
    refine (mul_le_mul_of_nonneg_left ht X.K.coe_nonneg).trans_eq ?_
    simp only [K,NNReal.coe_mul,NNReal.coe_ofNat,Real.coe_toNNReal _ hC.le]
    ring
  obtain ⟨g,hg,ha⟩ := hf.extend_real
  have eq (w) (hw : w ∈ W.band) : g (W.chart w) = X.b (Join.base V w.1) :=
    (ha (mem_image_of_mem _ hw)).symm.trans (he w hw)
  refine ⟨g,K,hg,?_,eq⟩
  intro p hp
  have h : Inter.chart X p ∈ frontier (D : Set (E (n+1))) := by
    rw [← Inter.image X]
    exact mem_image_of_mem _ hp
  rw [← W.ends] at h
  obtain ⟨⟨x,t⟩,⟨hx,ht⟩,he'⟩ := h
  have ht' : t = 0 := ht
  subst t
  have hp' := (Inter.chart X).injective ((tip J hc hx).symm.trans he')
  change g (Inter.chart X p) = X.b p
  rw [← he',eq _ (show (x,(0:ℝ)) ∈ W.band from ⟨hx,neg_nonpos.mpr W.pos.le,le_rfl⟩)]
  exact congrArg X.b hp'

end Fiber
end RitzPk.FitV9.Tube.Fold
end
