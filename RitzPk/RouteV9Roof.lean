import RitzPk.RouteV9Prune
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
namespace Route

open AffineExpressions Completion.HighDim.SourceRelative
variable {P : BoundaryPresentation Ω q} {B : Data Ω q N}

attribute [local instance] ord
open Geometry.Staircase

def roof : E d →ᵃ[ℝ] E d × ℝ :=
  ((LinearMap.id : E d →ₗ[ℝ] E d).prod (0 : E d →ₗ[ℝ] ℝ)).toAffineMap

theorem top (S : L.Start A) {s : Finset (E (n+1))} (hs : s ∈ M.complex.faces)
    (hd : s.card = n+1) (hb : hull s ⊆ frontier (O' : Set (E (n+1)))) :
    ∃ (i : Fin A.n) (t : Finset (Fin (n+1+1))), t.card = n+1 ∧
      (A.chart i).A '' A.fixed.mesh.referenceFace i t = roof '' hull s := by
  have hn := Finset.card_pos.mp (show 0 < s.card by omega)
  have hp : 0 < (2:ℕ)^m := by positivity
  let p : s := ⟨s.max' hn,s.max'_mem hn⟩
  let U : Steps.Tile M m := ⟨s,hs,hd,hb,p,⟨2^m-1,by omega⟩⟩
  obtain ⟨i,hi⟩ := Foot.indexed S U
  have h : roof '' (s : Set (E (n+1))) ⊆ A.nodes i := by
    rw [hi]
    rintro _ ⟨x,hx,rfl⟩
    let j : s := ⟨x,hx⟩
    have hv : (x,(1:ℝ)) ∈ pts s p := by
      rcases (show j ≤ p from Finset.le_max' s x hx).eq_or_lt with e|e
      · exact ⟨none,Prod.ext (congrArg Subtype.val e.symm) rfl⟩
      exact ⟨some j,Prod.ext rfl (if_pos e)⟩
    refine ⟨(x,1),hv,Prod.ext rfl ?_⟩
    change (((↑(2^m-1 : ℕ):ℝ)+1)*(L.r*dyadic m)-L.r) = 0
    rw [show (↑(2^m-1 : ℕ):ℝ)+1 = ↑(2^m : ℕ) by exact_mod_cast Nat.sub_add_cancel hp,
      Steps.total,sub_self]
  obtain ⟨t,ht⟩ := (A.chart i).part h
  refine ⟨i,t,?_,?_⟩
  · have hh := congrArg Set.ncard ht
    have hj : Function.Injective (roof (d:=n+1)) := fun _ _ he => congrArg Prod.fst he
    rw [Set.ncard_image_of_injective _ (A.chart i).left.injective,
      Set.ncard_image_of_injective _ (A.chart i).T.basis.ind.injective,
      Set.ncard_image_of_injective _ hj, Set.ncard_coe_finset, Set.ncard_coe_finset] at hh
    exact hh.trans hd
  change (A.chart i).A '' convexHull ℝ ((A.chart i).T.basis '' (t : Set _)) = _
  rw [hull,AffineMap.image_convexHull,ht,AffineMap.image_convexHull]

end Route
end RitzPk.FitV9.Tube.Fold
end
