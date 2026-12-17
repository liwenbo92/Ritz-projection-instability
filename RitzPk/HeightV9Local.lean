import RitzPk.HeightV9Radius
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

namespace Inter
open FullMappedNodal PolynomialNodal
variable (P : Order R.mesh)

variable {f : E d → ℝ} {K : ℝ≥0}
def approx (q j : ℕ) (f : E d → ℝ) := interpolant (stage P j).mesh q f

theorem local_bounds (hd : 0 < d) (hq : 0 < q) (hf : LipschitzWith K f) :
    ∃ (C : ℝ) (U : ℝ≥0), 0 < C ∧ ∀ j (i : Fin (stage P j).mesh.n),
      let s := ((stage P j).mesh.T i).cell
      LipschitzOnWith U (approx P q j f) s ∧
      ∀ x ∈ s, ‖approx P q j f x - f x‖ ≤ C * dyadic j := by
  obtain ⟨A,ha,hval⟩ := exists_cardinalModel_value_bound d q
  obtain ⟨B,hb,hder⟩ := exists_cardinalModel_bound d q
  obtain ⟨a,hpos,hr⟩ := radius P hd
  obtain ⟨_,b,_,_,hsize,_,hu⟩ := (history hd P).bounds
  obtain ⟨M,hm⟩ := inverse P
  let N := (Fintype.card (BaryIndex d q) : ℝ)
  let V := N * B * (((d+1 : ℕ):ℝ)/a) * (K*b)
  have hv : 0 ≤ V := by unfold V N; positivity
  refine ⟨1+N*A*K*b,Real.toNNReal V*M,by unfold N; positivity,?_⟩
  intro j i
  let S := stage P j
  let T := S.mesh.T i
  have hj := dyadic_pos j
  have hh : diam T.cell ≤ b*dyadic j := (hu j i).2.1
  have he := interpolant_on_cell S.realization q hq f i
  constructor
  · have hc : Convex ℝ T.refCell := by
      unfold T; rw [S.mesh.refSimplex i]; exact convex_convexHull ℝ _
    have hl : LipschitzOnWith (Real.toNNReal V) (referencePiece S.mesh q f i).val T.refCell := by
      refine hc.lipschitzOnWith_of_nnnorm_fderiv_le
        (fun x _ => (referencePiece_contDiff S.mesh q f i).differentiable (by simp) x) ?_
      intro x hx
      let y := T.forward x
      have hy : y ∈ T.cell := T.mapsForward hx
      change ‖fderiv ℝ (referencePiece S.mesh q f i).val x‖ ≤ (Real.toNNReal V : ℝ)
      rw [Real.coe_toNNReal _ hv,referencePiece,latticeLift_fderiv_sub_constant _ hq _ (f y)]
      have hcoef (u : BaryIndex d q) :
          |f (physicalNode S.mesh i u) - f y| ≤ (K:ℝ)*(b*dyadic j) := by
        rw [← Real.dist_eq]
        exact (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
          ((dist_le_diam_of_mem T.compactCell.isBounded (physicalNode_mem S.mesh i hq u) hy).trans hh)
          K.coe_nonneg)
      refine (latticeLift_derivative_le hb.le (by positivity : 0 ≤ (K:ℝ)*(b*dyadic j))
        hder S.mesh i (mul_pos hpos hj) (hr j i) _ hcoef hx).trans_eq ?_
      unfold V N
      field_simp
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    change dist (interpolant S.realization.mesh q f x) (interpolant S.realization.mesh q f y) ≤ _
    rw [he hx,he hy]
    exact (hl.comp (hm j i) T.mapsInverse).dist_le_mul x hx y hy
  intro x hx
  change ‖interpolant S.realization.mesh q f x - f x‖ ≤ _
  rw [he hx]
  refine (sampledPiece_value_error q ha.le hval S.mesh hq i hf hx).trans ?_
  calc
    _ ≤ N*A*K*(b*dyadic j) := mul_le_mul_of_nonneg_left hh (by unfold N; positivity)
    _ ≤ _ := by linarith

end Inter
end RitzPk.FitV9.Tube.Fold
end
