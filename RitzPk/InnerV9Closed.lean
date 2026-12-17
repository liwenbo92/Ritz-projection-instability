import RitzPk.InnerV9Base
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

open AffineExpressions
variable (V : Stage R 1) (H : AffineHierarchy V.domain (Plain.core V))

open ProductError

def Pieces (V : Stage R 1) (M : BoundaryFittedMesh V.domain) (m : ℕ) :=
  ∀ U : Steps.Tile M m, ∃ F G : E (n+1) × ℝ → E (n+1),
    ∀ w ∈ U.cell (depth X), ContDiffAt ℝ 2 F w ∧ ContDiffAt ℝ 2 G w ∧
      ∀ a : ℝ, frozen (V:=V) a w = F w + a • G w

theorem pieces (hr : Smooth (X:=X) R) (m : ℕ) : Pieces V (H.mesh m) m := by
  intro U
  obtain ⟨i,hi⟩ := facet V H U
  obtain ⟨f,hf,hd⟩ := closed V hr i
  let p := fun w : E (n+1) × ℝ => f w.1
  let F := fun w : E (n+1) × ℝ => X.A.ray (p w) w.2 +
    X.W.ζ (-w.2) • (w.1 - cut X.B (p w))
  let G := fun w : E (n+1) × ℝ => X.W.χ w.2 • X.A.V (p w)
  refine ⟨F,G,?_⟩
  intro w hw
  have hx : w.1 ∈ (V.mesh.T i).cell := by
    apply hi
    rw [← U.projection (depth X)]
    exact mem_image_of_mem _ hw
  have hp : ContDiffAt ℝ 2 p w := (hd _ hx).comp w contDiff_fst.contDiffAt
  have hs : ContDiffAt ℝ 2 (fun t : E (n+1) × ℝ => t.2) w := contDiff_snd.contDiffAt
  have h₂ : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top (a:=(2:ℕ∞)))
  have hk : ContDiffAt ℝ 2 (fun t => cut X.B (p t)) w := by
    simp only [cut_apply]
    exact (X.A.ray_smooth.of_le h₂).contDiffAt.comp _ (hp.prodMk contDiffAt_const)
  refine ⟨((X.A.ray_smooth.of_le h₂).contDiffAt.comp _ (hp.prodMk hs)).add
    (((X.W.inner.of_le h₂).contDiffAt.comp _ hs.neg).smul (contDiff_fst.contDiffAt.sub hk)),
    ((X.W.smooth.of_le h₂).contDiffAt.comp _ hs).smul
      ((X.A.smooth.of_le h₂).contDiffAt.comp _ hp),?_⟩
  intro a
  have he : V.home (cut X.B (Join.base V w.1)) = w.1 := by
    simp [Join.base]
  simp only [frozen,coef,F,G,p,hf hx,he]

end Inner
end RitzPk.FitV9.Tube.Fold
end
