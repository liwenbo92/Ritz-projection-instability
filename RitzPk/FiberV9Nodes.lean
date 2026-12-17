import RitzPk.FiberV9Band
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

variable {K : ℝ≥0} {Z : Height X K} (S : W.Start B) {j : ℕ}

def Exact (S : W.Start B) (Z : Height X K) (q j : ℕ) :=
  let M := (stage S.order j).mesh
  (∀ i (a : BaryIndex (n+1) q), move J.T Z (physicalNode M i a) = physicalNode M i a) ∧
  (∀ i, poly M q i = interp (CompatibleNodal.referenceBasis M i) q
    (move J.T Z ∘ (M.T i).forward))

theorem exact_nodes (hq : 0 < q) (hr : W.r = depth X) (hc : W.chart = J.prismMap (actual X))
    {g : E (n+1) → ℝ} (hg : ∀ w ∈ W.band, g (W.chart w) = X.b (Join.base V w.1) ∧
      approx S.order q j g (W.chart w) = Z.z (Join.base V w.1)) :
    Exact J S Z q j := by
  let T := stage S.order j
  have fix (i : Fin T.mesh.n) (a : BaryIndex (n+1) q) :
      move J.T Z (physicalNode T.mesh i a) = physicalNode T.mesh i a := by
    rcases S.built.tags (T.parent i) with ⟨s,he⟩|⟨U,he⟩
    · apply move_core Z J.core_image
      apply Layer.core s
      have hx := T.physical_subset i (physicalNode_mem T.mesh i hq a)
      have heq : (B.fixed.mesh.T (T.parent i)).cell = simplicialTopCellHull M₀.complex s := by
        change (B.chart (T.parent i)).T.T.cell = _
        rw [(B.chart (T.parent i)).cell,← he,W.bed_cell]
      exact heq.subset hx
    let x := latticeNode (CompatibleNodal.referenceBasis T.mesh i) a
    have hx : x ∈ (T.mesh.T i).refCell := by
      rw [← CompatibleNodal.referenceBasis_hull]
      exact latticeNode_mem _ hq a
    let w := (B.chart (T.parent i)).A x
    obtain ⟨hw,hf⟩ := tag (Y:=S) (j:=j) (t:=i) he.symm rfl hx
    have hn : physicalNode T.mesh i a = W.chart w := hf
    have hz : Z.z (Join.base V w.1) = X.b (Join.base V w.1) := by
      rw [← (hg w hw).2,← (hg w hw).1,← hn]
      exact interpolant_node T.realization q hq g i a
    have hb : w.2 ∈ Icc (-W.r) 0 := hw.2
    rw [hr,depth] at hb
    have hs : |w.2| ≤ X.B.T := by
      rw [abs_le]
      constructor <;> linarith only [hb.1,hb.2,X.B.time_pos]
    have hp := Join.base_label (Y:=V) (x:=w.1) hw.1
    rw [hn,hc,Join.prismMap]
    refine (congrArg (J.full Z) ((J.full (actual X)).symm_apply_apply _)).trans ?_
    rw [J.prism Z hp hs,J.prism (actual X) hp hs]
    unfold Height.v
    rw [hz]
    rfl
  refine ⟨fix,?_⟩
  intro i
  rw [← interp_mesh _ _ hq]
  exact interp_congr _ _ _ (fun a => (fix i a).symm)

end Fiber
end RitzPk.FitV9.Tube.Fold
end
