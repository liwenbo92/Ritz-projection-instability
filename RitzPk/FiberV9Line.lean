import RitzPk.FiberV9Cell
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

variable {i : Fin A.n} {U : Steps.Tile M m}

variable {d q : ℕ}

variable {j : ℕ} {Y : L.Start A} {t : Fin (stage Y.order j).mesh.n}
    {g : E (n+1) → ℝ}

open PolynomialHistory.NodalImage
variable (Y : L.Start A)

theorem repr (hq : 0 < q) (g : E (n+1) → ℝ)
    (j : ℕ) {w : E (n+1) × ℝ} (hw : w ∈ L.band)
    (hr : (O : Set (E (n+1))) = interior (closure (O : Set (E (n+1))))) :
    ∃ (t : Fin (stage Y.order j).mesh.n) (U : Steps.Tile M m) (x : E (n+1)),
      A.nodes ((stage Y.order j).parent t) = U.nodes L.r ∧
      (A.chart ((stage Y.order j).parent t)).A x = w ∧
      L.chart w ∈ closure (D : Set (E (n+1))) ∧
      approx Y.order q j g (L.chart w) = (referencePiece (stage Y.order j).mesh q g t).val x := by
  have hb : w ∈ ⋃ U : Steps.Tile M m, U.cell L.r := by
    rw [Steps.tiles M m hr L.pos]; exact hw
  obtain ⟨U,hU⟩ := mem_iUnion.mp hb
  obtain ⟨i,hi⟩ := indexed Y U
  have hc : w ∈ (A.chart i).A '' (A.fixed.mesh.T i).refCell := by
    change _ ∈ (A.chart i).A '' (A.chart i).T.T.refCell
    rw [(A.chart i).full,hi,L.stair]
    exact hU
  obtain ⟨x,hx,he⟩ := hc
  let S := stage Y.order j
  obtain ⟨t,ht,hx'⟩ := child_at_reference S i hx
  have hf : (S.mesh.T t).forward x = L.chart w := (tag (Y:=Y) (j:=j) hi ht hx').2.trans
    (congrArg _ he)
  refine ⟨t,U,x,ht.symm ▸ hi,?_,?_,?_⟩
  · rw [ht]; exact he
  · rw [S.mesh.cover,← hf]
    exact mem_iUnion.mpr ⟨t,(S.mesh.T t).mapsForward hx'⟩
  change interpolant S.realization.mesh q g _ = _
  rw [← hf,interpolant_on_cell S.realization q hq g t ((S.mesh.T t).mapsForward hx')]
  exact congrArg (referencePiece S.mesh q g t).val ((S.mesh.T t).leftInverse hx')

theorem vertical (hq : 0 < q) (hv : Vertical L g)
    (hr : (O : Set (E (n+1))) = interior (closure (O : Set (E (n+1))))) (j : ℕ) :
    Vertical L (approx Y.order q j g) := by
  rintro ⟨x,u⟩ ⟨hx,hu⟩ ⟨y,v⟩ ⟨_,hv'⟩ (rfl : x = y)
  let S := stage Y.order j
  let T := Icc (-L.r) 0
  let F := fun t => approx Y.order q j g (L.chart (x,t))
  let V := fun i : Fin S.mesh.n => {z : ℝ | ∃ (U : Steps.Tile M m) (p : E (n+1)),
    A.nodes (S.parent i) = U.nodes L.r ∧ projection A (S.parent i) p = x ∧
      z = (referencePiece S.mesh q g i).val p}
  have hfin (i) : (V i).Finite := by
    apply Set.Subsingleton.finite
    rintro _ ⟨U,p,hp,he,rfl⟩ _ ⟨_,r,_,hr',rfl⟩
    exact same (Y:=Y) (j:=j) (t:=i) hq hv hp rfl (he.trans hr'.symm)
  have hf : (F '' T).Finite := by
    apply (Set.finite_iUnion hfin).subset
    rintro _ ⟨s,hs,rfl⟩
    obtain ⟨i,U,p,hp,he,_,h⟩ := repr Y hq g j (w:=(x,s)) ⟨hx,hs⟩ hr
    exact mem_iUnion.mpr ⟨i,U,p,hp,congrArg Prod.fst he,h⟩
  have hc : ContinuousOn (approx Y.order q j g) (closure (D : Set (E (n+1)))) := by
    rw [S.mesh.cover]
    exact (locallyFinite_of_finite (fun i => (S.mesh.T i).cell)).continuousOn_iUnion
      (fun i => (S.mesh.T i).compactCell.isClosed)
      (fun i => (referencePiece_contDiff S.mesh q g i).continuous.comp_continuousOn
        (S.mesh.T i).inverseCont |>.congr (interpolant_on_cell S.realization q hq g i))
  obtain ⟨C,hC,h⟩ := L.metric
  have hl : LipschitzOnWith (Real.toNNReal C) L.chart L.band := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    rw [Real.coe_toNNReal _ hC.le]
    exact (h a ha b hb).1
  have hcont : ContinuousOn F T := by
    apply hc.comp (f:=fun t => L.chart (x,t))
    · exact hl.continuousOn.comp (f:=fun t => (x,t))
        (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hx,ht⟩)
    intro t ht
    obtain ⟨_,_,_,_,_,h',_⟩ := repr Y hq g j (w:=(x,t)) ⟨hx,ht⟩ hr
    exact h'
  by_contra hn
  exact (isPreconnected_Icc.image F hcont).infinite_of_nontrivial
    ⟨F u,mem_image_of_mem _ hu,F v,mem_image_of_mem _ hv',hn⟩ hf

end Fiber
end RitzPk.FitV9.Tube.Fold
end
