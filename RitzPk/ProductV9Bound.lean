import RitzPk.ProductV9Model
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
namespace ProductError
open Fiber
open Foot Inter FullMappedNodal PolynomialNodal

open P18 GaugeLevel Presentation Steps
open PolynomialHistory PolynomialHistory.NodalImage PolynomialHistory.V09
variable {q : ℕ} {X : Base D} {R : FixedRealization (innerDomain X.B)} {V : Stage R 1}
  (J : Join X V) {M₀ : BoundaryFittedMesh V.domain} {W : Layer D V.domain M₀ m}
  {B : Batch D W.G}

variable {K : ℝ≥0} {Z : Height X K} (S : W.Start B) {j : ℕ}

theorem scale (Z : Height X K) (hr : W.r = depth X) (w z : E (n+1) × ℝ)
    (hw : w ∈ W.band) (hz : z ∈ W.band) {v : E (n+1) × ℝ} (hv : v ∈ W.band)
    {h : ℝ} (ha : dist w v ≤ h) (hb : dist z v ≤ h) :
    dist (J.prismMap Z w - model V Z v w) (J.prismMap Z z - model V Z v z) ≤
      (8*(K:ℝ)*Bnd X) * h * dist w z := by
  have hs (x y) (hx : x ∈ W.band) (hy : y ∈ W.band) :
      |scalar V Z x - scalar V Z y| ≤ 4*(K:ℝ)*dist x y := by
    rw [← Real.dist_eq]
    refine (Z.lip.dist_le_mul _ (Join.base_label hx.1) _ (Join.base_label hy.1)).trans ?_
    refine (mul_le_mul_of_nonneg_left ((Join.bases (Y:=V) _ _).1.trans
      (mul_le_mul_of_nonneg_left (show dist x.1 y.1 ≤ dist x y from le_max_left _ _) (by norm_num)))
      K.coe_nonneg).trans_eq ?_
    ring
  have hh : 0 ≤ h := dist_nonneg.trans ha
  have he : 0 ≤ Bnd X := by unfold Bnd; positivity
  rw [identity J hr hw,identity J hr hz]
  apply (dist_triangle _ ((scalar V Z w - scalar V Z v) • (coef V z - coef V v)) _).trans
  simp only [dist_eq_norm,← smul_sub,← sub_smul,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs]
  have h1 := (hs w v hw hv).trans (mul_le_mul_of_nonneg_left ha (by positivity))
  have h2 := (lips V z v).trans (mul_le_mul_of_nonneg_left hb he)
  have h3 := lips V w z
  rw [dist_eq_norm] at h2 h3
  refine (add_le_add (mul_le_mul h1 h3 (norm_nonneg _) (by positivity))
    (mul_le_mul (hs w z hw hz) h2 (norm_nonneg _) (by positivity))).trans_eq ?_
  rw [dist_eq_norm]
  ring

theorem at_center (Z : Height X K) (hr : W.r = depth X)
    {v w : E (n+1) × ℝ} (hv : v ∈ W.band) (hw : w ∈ W.band)
    {h : ℝ} (ha : dist w v ≤ h) :
    ‖J.prismMap Z w - model V Z v w‖ ≤ (8*(K:ℝ)*Bnd X) * h^2 := by
  have hh : 0 ≤ h := dist_nonneg.trans ha
  have hs := scale J Z hr w v hw hv hv ha ((dist_self _).trans_le hh)
  have hz : J.prismMap Z v - model V Z v v = 0 := by rw [identity J hr hv]; simp
  rw [hz,dist_zero_right] at hs
  have he : 0 ≤ Bnd X := by unfold Bnd; positivity
  exact hs.trans ((mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 8*(K:ℝ)*Bnd X*h)).trans_eq
    (by ring))

end ProductError
end RitzPk.FitV9.Tube.Fold
end
