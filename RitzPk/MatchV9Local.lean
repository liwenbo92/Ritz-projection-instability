import RitzPk.RoofV9Main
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
namespace Match
open Foot Inter FullMappedNodal PolynomialNodal

open P18 GaugeLevel Presentation Steps
open PolynomialHistory PolynomialHistory.NodalImage PolynomialHistory.V09
variable {q : ℕ} {X : Base D} {R : FixedRealization (innerDomain X.B)} {V : Stage R 1}
  (J : Join X V) {M₀ : BoundaryFittedMesh V.domain} {W : Layer D V.domain M₀ m}
  {B : Batch D W.G}

open ProductError

variable {K : ℝ≥0} {Z : Height X K} {j : ℕ}

open FixedChart
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

open Fiber
variable (S : W.Start B)

variable {U : FixedRealization Ω} {P : Order U.mesh}

theorem coincide (hq : 0 < q) (T E₀ : RawSubdivision U) (i : Fin T.mesh.n) (l : Fin E₀.mesh.n)
    (hp : T.parent i = E₀.parent l) (hr : (T.mesh.T i).refCell = (E₀.mesh.T l).refCell) :
    EqOn (NodalImage.nodal T.mesh q) (NodalImage.nodal E₀.mesh q) (T.mesh.T i).cell := by
  have hf : (T.mesh.T i).forward = (E₀.mesh.T l).forward := by
    rw [T.forward_eq,E₀.forward_eq,hp]
  intro x hx
  let y := (T.mesh.T i).inverse x
  have hy : y ∈ (T.mesh.T i).refCell := (T.mesh.T i).mapsInverse hx
  have he : (T.mesh.T i).forward y = x := (T.mesh.T i).rightInverse hx
  rw [← he]
  refine (nodal_chart T.realization hq i hy).trans ?_
  rw [hf]
  refine Eq.trans ?_ (nodal_chart E₀.realization hq l (hr ▸ hy)).symm
  change poly T.mesh q i y = poly E₀.mesh q l y
  ext t
  rw [poly_apply,poly_apply]
  let b := CompatibleNodal.referenceBasis T.mesh i
  let c := CompatibleNodal.referenceBasis E₀.mesh l
  let a := AffineMap.id ℝ (E d)
  have hb : convexHull ℝ (b '' (↑(Finset.univ : Finset (Fin (d+1))) : Set _)) = (T.mesh.T i).refCell := by
    rw [Finset.coe_univ,image_univ]; exact CompatibleNodal.referenceBasis_hull _ _
  have hc : convexHull ℝ (c '' (↑(Finset.univ : Finset (Fin (d+1))) : Set _)) = (T.mesh.T i).refCell := by
    rw [Finset.coe_univ,image_univ,hr]; exact CompatibleNodal.referenceBasis_hull _ _
  exact latticeLift_eqOn_affine_face b c hq Finset.univ Finset.univ a
    (by rw [hb,hc]; exact bijOn_id _) (fun x => (T.mesh.T i).forward x t)
    (fun x => (E₀.mesh.T l).forward x t) (by rw [hf]; exact fun _ _ => rfl) (hb.symm ▸ hy)

def canonical (P : Order U.mesh) (j : ℕ) :=
  Grid.rawFixedSubdivision U P (2^j) (by positivity)

theorem direct (hq : 0 < q) (T : RawSubdivision U) (Q : Order T.mesh) (i : Fin T.mesh.n)
    (h : State.Direct P j T Q i) :
    EqOn (NodalImage.nodal T.mesh q) (NodalImage.nodal (canonical P j).mesh q) (T.mesh.T i).cell := by
  obtain ⟨N,hN,z,rfl',hb,_⟩ := h
  subst N
  let l := Grid.labelIndex U P (2^j) hN (T.parent i) z
  apply coincide hq T _ i l (Grid.labelIndex_parent _ _ _ _ _ _).symm
  rw [← orderedReferenceBasis_hull T.mesh Q i,hb]
  exact (Grid.labelIndex_reference U P _ hN (T.parent i) z).symm

end Match
end RitzPk.FitV9.Tube.Fold
end
