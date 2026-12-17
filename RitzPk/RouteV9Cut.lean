import RitzPk.RouteV9Tests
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

abbrev hull (s : Finset (E d)) := convexHull ℝ (s : Set (E d))

structure Cuts (P : BoundaryPresentation Ω q) (M : BoundaryFittedMesh O)
    (f : E d → E d) : Prop where
  onto : ∀ i, ∀ u ∈ Refinement.refFace P i, ∃ s ∈ M.complex.faces,
    hull s ⊆ frontier (O : Set (E d)) ∧ f '' hull s ⊆ Refinement.refFace P i ∧ u ∈ f '' hull s
  linear : ∀ s ∈ M.complex.faces, ∃ a : E d →ᵃ[ℝ] E d, EqOn f a (hull s)

theorem resolve (hd : 2 ≤ d) (P : BoundaryPresentation Ω q)
    {tests₀ : Tests d} (hb : Bornology.IsBounded (O : Set (E d)))
    (hr : (O : Set (E d)) = interior (closure (O : Set (E d))))
    (hf : ∀ x ∈ frontier (O : Set (E d)), ∀ y, PreservesComparisons tests₀ x y →
      y ∈ frontier (O : Set (E d)))
    (e : Family d d)
    (he : ∀ i, Refinement.refFace P i ⊆ val e '' frontier (O : Set (E d))) :
    ∃ R : ResolvedDomain O tests₀, ∀ H : AffineHierarchy O R.mesh,
      ∀ m, Cuts P (H.mesh m) (val e) := by
  obtain ⟨U,hU,hx⟩ := tests P e
  let W := tests₀ ∪ U
  have weak {x y} (h : PreservesComparisons W x y) : PreservesComparisons tests₀ x y :=
    fun a ha => h a (Finset.mem_union.mpr (Or.inl ha))
  obtain ⟨R⟩ := ResolvedDomain.exists_resolved hd O hb hr W
    (fun x ha y h => hf x ha y (weak h))
  let R' : ResolvedDomain O tests₀ := ⟨R.mesh,fun s hs t ht =>
    R.uniform s hs t (Finset.mem_union.mpr (Or.inl ht))⟩
  refine ⟨R',?_⟩
  intro H j
  let V := refineCore R H j
  constructor
  · intro i u hu
    obtain ⟨x,hb',rfl⟩ := he i hu
    let K := frontier (O : Set (E d)) ∩ val e ⁻¹' Refinement.refFace P i
    have hp : ∀ x ∈ K, ∀ y, PreservesComparisons W x y → y ∈ K := by
      intro x h y h'
      exact ⟨hf x h.1 y (weak h'),hx i x h.2 y
        (fun a ha => h' a (Finset.mem_union.mpr (Or.inr ha)))⟩
    obtain ⟨_,_,_,_,s,hs,_,hsx,hk⟩ :=
      V.facet_subface hd hr hp inter_subset_left (show x ∈ K from ⟨hb',hu⟩)
    exact ⟨s,hs,hk.trans inter_subset_left,
      (show MapsTo (val e) (hull s) _ from fun _ h => (hk h).2).image_subset,
      mem_image_of_mem _ hsx⟩
  intro s hs
  exact affine_val e (fun a h => V.uniform s hs a (Finset.mem_union.mpr (Or.inr (hU h))))

variable [NeZero d] {X : Base Ω} (Y : (projected X B).Flattening)
    (Z : B.Flattening) (R₁ : ResolvedDomain Z.D Z.tests) (T : ResolvedDomain.FacetTable R₁.mesh)

def labels := val Z.P ∘ val Y.L

theorem matching (hd : 2 ≤ d) :
    ∃ R : ResolvedDomain Y.D Y.tests, ∀ H : AffineHierarchy Y.D R.mesh,
      ∀ m, Cuts (Z.presentation R₁ T) (H.mesh m) (labels Y Z) := by
  obtain ⟨e,he⟩ := family_comp Y.L Z.P
  have hf : ∀ x ∈ frontier (Y.D : Set (E d)), ∀ y, PreservesComparisons Y.tests x y →
      y ∈ frontier (Y.D : Set (E d)) := by
    rw [Y.frontier_eq]
    exact Y.preserve _ Subset.rfl
  unfold labels
  rw [← he]
  refine resolve hd _ Y.bounded Y.regular hf e ?_
  intro i
  rw [he]
  change (Z.realization R₁).mesh.referenceFace (T.cell i) (T.face i) ⊆ _
  rw [Z.reference]
  intro u hu
  have hb := T.source_frontier i hu
  rw [Z.frontier_eq] at hb
  obtain ⟨z,hz,rfl⟩ := hb
  rw [Y.frontier_eq]
  exact ⟨_,mem_image_of_mem (val Y.P) hz,by rw [Function.comp_apply,Y.left hz]⟩

end Route
end RitzPk.FitV9.Tube.Fold
end
