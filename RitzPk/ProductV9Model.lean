import RitzPk.FiberV9Main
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

def coef (V : Stage R 1) (w : E (n+1) × ℝ) :=
  X.W.χ w.2 • X.A.V (Join.base V w.1)

def scalar (V : Stage R 1) (Z : Height X K) (w : E (n+1) × ℝ) :=
  Z.z (Join.base V w.1)

def frozen (a : ℝ) (w : E (n+1) × ℝ) :=
  let p := Join.base V w.1
  X.A.ray p w.2 + X.W.ζ (-w.2) • (V.home (cut X.B p) - cut X.B p) + a • coef V w

def model (V : Stage R 1) (Z : Height X K) (v w : E (n+1) × ℝ) :=
  frozen (V:=V) (scalar V Z v) w + (scalar V Z w - scalar V Z v) • coef V v

theorem identity (hr : W.r = depth X) {w : E (n+1) × ℝ} (hw : w ∈ W.band)
    (v : E (n+1) × ℝ) :
    J.prismMap Z w - model V Z v w =
    (scalar V Z w - scalar V Z v) • (coef V w - coef V v) := by
  have hb : w.2 ∈ Icc (-W.r) 0 := hw.2
  rw [hr,depth] at hb
  have hs : |w.2| ≤ X.B.T := by
    rw [abs_le]
    constructor <;> linarith only [hb.1,hb.2,X.B.time_pos]
  rw [Join.prismMap,J.prism Z (Join.base_label hw.1) hs]
  simp only [model,frozen,coef,scalar,RoughGauge.ray,Height.v,vertical,add_smul,
    sub_smul,smul_sub,mul_smul]
  rw [smul_comm (X.W.χ w.2)]
  abel

def Bnd (X : Base D) := 4 * (X.A.L : ℝ) + X.W.L * (X.A.L : ℝ)

theorem lips (V : Stage R 1) (w z : E (n+1) × ℝ) :
    dist (coef V w) (coef V z) ≤ Bnd X * dist w z := by
  let p := Join.base V w.1
  let r := Join.base V z.1
  have h₁ : dist p r ≤ 4 * dist w z :=
    (Join.bases (Y:=V) _ _).1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  have h₂ : dist (X.W.χ w.2) (X.W.χ z.2) ≤ X.W.L * dist w z :=
    (X.W.lip.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) X.W.L.coe_nonneg)
  apply (dist_triangle _ (X.W.χ w.2 • X.A.V r) _).trans
  change dist (X.W.χ w.2 • X.A.V p) _ + dist _ (X.W.χ z.2 • X.A.V r) ≤ _
  rw [dist_eq_norm,← smul_sub,norm_smul,← dist_eq_norm,dist_eq_norm (X.W.χ w.2 • X.A.V r),
    ← sub_smul,norm_smul,← dist_eq_norm,Real.norm_eq_abs]
  refine (add_le_add ((mul_le_of_le_one_left dist_nonneg (X.W.range _)).trans
    ((X.A.vector_lip.dist_le_mul p r).trans (mul_le_mul_of_nonneg_left h₁ X.A.L.coe_nonneg)))
    (mul_le_mul h₂ (X.A.size r) (norm_nonneg _) (by positivity))).trans_eq ?_
  unfold Bnd
  ring

end ProductError
end RitzPk.FitV9.Tube.Fold
end
