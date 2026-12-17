import RitzPk.ProductV9Bound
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

theorem core_error (Z : Height X K) (hq : 0 < q)
    (T : RawSubdivision B.fixed) (i : Fin T.mesh.n)
    {s : simplicialTopCells M₀.complex} (he : W.bed s = B.nodes (T.parent i)) :
    ∀ x ∈ (T.mesh.T i).cell, NodalImage.nodal T.mesh q x - move J.T Z x = 0 := by
  let C := B.chart (T.parent i)
  let a := (LinearMap.fst ℝ (E (n+1)) ℝ).toAffineMap.comp C.A
  have hcell : (B.fixed.mesh.T (T.parent i)).cell = simplicialTopCellHull M₀.complex s := by
    change (B.chart (T.parent i)).T.T.cell = _
    rw [(B.chart (T.parent i)).cell,← he,W.bed_cell]
  have hh : EqOn (T.mesh.T i).forward a (T.mesh.T i).refCell := by
    intro x hx
    rw [T.forward_eq]
    refine (C.agrees (T.referenceInto i hx)).trans ?_
    have hu : C.A x ∈ convexHull ℝ (B.nodes (T.parent i)) := by
      rw [← C.full]; exact mem_image_of_mem _ (T.referenceInto i hx)
    rw [congrArg (convexHull ℝ) he.symm,Layer.bed,← AffineMap.image_convexHull] at hu
    obtain ⟨y,_,hy⟩ := hu
    change W.G (C.A x) = (C.A x).1
    rw [← hy,W.bottom]
    rfl
  intro x hx
  have h := move_core Z J.core_image (Layer.core s (hcell.subset (T.physical_subset i hx)))
  rw [h,id_eq,sub_eq_zero]
  exact (nodal_on T.realization hq i hx).trans (by
    change poly T.mesh q i ((T.mesh.T i).inverse x) = _
    rw [poly_affine _ hq _ a hh,← hh ((T.mesh.T i).mapsInverse hx),(T.mesh.T i).rightInverse hx])

theorem polynomial {g : E (n+1) → ℝ} (hq : 0 < q)
    (hg : ∀ w ∈ W.band, approx S.order q j g (W.chart w) = Z.z (Join.base V w.1))
    (i : Fin (stage S.order j).mesh.n) {U : Steps.Tile M₀ m}
    (hi : B.nodes ((stage S.order j).parent i) = U.nodes W.r) (v : E (n+1) × ℝ) :
    ∃ p : E (n+1) → E (n+1), VectorPolynomial q p ∧
      ∀ x ∈ ((stage S.order j).mesh.T i).refCell,
        let w := (B.chart ((stage S.order j).parent i)).A x
        model V Z v w = frozen (V:=V) (scalar V Z v) w + p x := by
  let T := stage S.order j
  let p := referencePiece T.mesh q g i
  refine ⟨fun x => (p.val x - scalar V Z v) • coef V v,?_,?_⟩
  · intro k
    have hp := (totalDegreeSpace (n+1) q).smul_mem (coef V v k)
      ((totalDegreeSpace (n+1) q).sub_mem p.property (const_mem _ _ (scalar V Z v)))
    change (fun x => (p.val x - scalar V Z v) * coef V v k) ∈ _
    simpa only [Pi.smul_def,Pi.sub_def,smul_eq_mul,mul_comm] using hp
  intro x hx
  let w := (B.chart (T.parent i)).A x
  obtain ⟨hw,he⟩ := tag (Y:=S) (j:=j) (t:=i) hi rfl hx
  have hp : scalar V Z w = p.val x := by
    change Z.z (Join.base V w.1) = _
    rw [← hg w hw,← he]
    change interpolant T.realization.mesh q g _ = _
    rw [interpolant_on_cell T.realization q (by omega) g i ((T.mesh.T i).mapsForward hx)]
    exact congrArg p.val ((T.mesh.T i).leftInverse hx)
  dsimp only [model]
  rw [hp]

end ProductError
end RitzPk.FitV9.Tube.Fold
end
