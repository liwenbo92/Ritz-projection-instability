import RitzPk.MassV9Main
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace RitzPk.FitV9.Tube.Fold
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter MeasureTheory
open RitzMain.Geometry.AffineInterpolation
open Completion Completion.Geometry Completion.Public Completion.Geometry.Prism
open QualitativeFlow.OriginalTiles
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {O Ω : TopologicalSpace.Opens (E d)}

open QualitativeFlow PersistentReference PersistentFixed
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
variable {R : FixedRealization Ω}

open PolynomialHistory
variable {n m : ℕ} {D O' : TopologicalSpace.Opens (E (n+1))}
  {M : BoundaryFittedMesh O'} {L : Layer D O' M m} {A : Batch D L.G}

open P18 GaugeLevel Presentation Steps
open PolynomialHistory PolynomialHistory.NodalImage PolynomialHistory.V09
variable {q N : ℕ}

open RitzPk.FitV9.Closed
namespace Finish

variable {G : E d × ℝ → E d} {S : Set (E d × ℝ)}
def change (X : Chart G S) (f : E d → E d)
    (he : EqOn f X.T.T.forward X.T.T.refCell) : Chart G S := by
  let T : MappedCell d := { X.T.T with
    forward := f
    mapsForward := fun x hx => by rw [he hx]; exact X.T.T.mapsForward hx
    leftInverse := fun x hx => by rw [he hx]; exact X.T.T.leftInverse hx
    rightInverse := fun x hx => by rw [he (X.T.T.mapsInverse hx)]; exact X.T.T.rightInverse hx
    forwardCont := X.T.T.forwardCont.congr he }
  let V : Completion.Geometry.Prism.Tile d :=
    ⟨T,X.T.basis,X.T.hull,by
      obtain ⟨K,hK⟩ := X.T.lip
      refine ⟨K,?_⟩
      intro x hx y hy
      change edist (f x) (f y) ≤ _
      rw [he hx,he hy]
      exact hK hx hy⟩
  refine ⟨V,?_,X.A,X.B,X.left,X.vertices,he.trans X.agrees⟩
  obtain ⟨C,hC,h⟩ := X.control
  refine ⟨C,hC,?_⟩
  intro x hx y hy
  change _ ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ _
  rw [he hx,he hy]
  exact h x hx y hy

variable {M₀ : BoundaryFittedMesh O} {L₀ : Layer Ω O M₀ m}
  {A₀ : Batch Ω L₀.G}

def replace (A : Batch Ω G) (f : Fin A.n → E d → E d)
    (he : ∀ i, EqOn (f i) (A.chart i).T.T.forward (A.chart i).T.T.refCell) :
    Batch Ω G :=
  { A with chart := fun i => change (A.chart i) (f i) (he i) }

theorem built (Y : L₀.Built A₀) (f : Fin A₀.n → E d → E d)
    (he : ∀ i, EqOn (f i) (A₀.chart i).T.T.forward (A₀.chart i).T.T.refCell) :
    L₀.Built (replace A₀ f he) := by
  refine ⟨Y.tags,?_,Y.prism⟩
  intro s
  obtain ⟨i,hi,g,hg⟩ := Y.affine s
  exact ⟨i,hi,g,(he i).trans hg⟩

theorem start (hd : 0 < d) (Y : L₀.Built A₀) (hp : Protected M₀) :
    Nonempty (L₀.Start A₀) := by
  obtain ⟨s,hs⟩ := hp
  obtain ⟨i,hi,ha⟩ := Y.affine s
  obtain ⟨P,hP⟩ := L₀.sort A₀.fixed
  obtain ⟨I,l,he,h⟩ := initial_dyadic hd A₀.fixed P i
  exact ⟨⟨Y,P,hP,i,hi.subset.trans hs,ha,I,l,he,h⟩⟩

end Finish
end RitzPk.FitV9.Tube.Fold
end
