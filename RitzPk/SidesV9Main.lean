import RitzPk.BraidV9Main
noncomputable section
set_option autoImplicit false
namespace RitzPk.Presentation
open RitzMain.Analysis.Sobolev Completion Completion.Geometry Set Filter
open scoped Topology Classical
variable {N d q : ℕ} {Ω : TopologicalSpace.Opens (E d)} {B : Data Ω q N}

def patchInterior (B : Data Ω q N) (σ : Finset (Fin N)) :=
  B.β '' {z ∈ face σ | ∀ i ∈ σ, 0 < z i}

theorem interior_mem {σ : Finset (Fin N)} (hs : σ ∈ B.facets)
    {x} (hx : x ∈ B.β '' face σ) (ho : x ∉ B.β '' carrier B.skeleton) :
    x ∈ patchInterior B σ := by
  obtain ⟨z,hz,rfl⟩ := hx
  refine ⟨z,⟨hz,?_⟩,rfl⟩
  intro i hi
  by_contra! h
  apply ho
  have ht := (B.mem_skeleton (σ.erase i)).mpr ⟨σ,hs,Finset.erase_ssubset hi⟩
  refine ⟨z,face_subset ht ⟨hz.1,?_,hz.2.2⟩,rfl⟩
  intro j hj
  by_cases he : j = i
  · subst j; exact le_antisymm h (hz.1 i)
  exact hz.2.1 j (fun h' => hj (Finset.mem_erase.mpr ⟨he,h'⟩))

theorem same_interior (B : Data Ω q N) {x}
    (hx : x ∈ frontier (Ω : Set (E d)) \ B.β '' carrier B.skeleton) :
    ∃ σ ∈ B.facets, connectedComponentIn
      (frontier (Ω : Set (E d)) \ B.β '' carrier B.skeleton) x ⊆ patchInterior B σ := by
  let C := connectedComponentIn (frontier (Ω : Set (E d)) \ B.β '' carrier B.skeleton) x
  have member (y) (hy : y ∈ frontier (Ω : Set (E d))) :
      ∃ σ ∈ B.facets, y ∈ B.β '' face σ := by
    rw [← B.image] at hy
    obtain ⟨z,hz,rfl⟩ := hy
    obtain ⟨σ,hσ,ht⟩ := mem_iUnion₂.mp hz
    exact ⟨σ,hσ,mem_image_of_mem _ ht⟩
  obtain ⟨σ,hs,hσ⟩ := member x hx.1
  let V := ⋃ τ ∈ B.facets.erase σ, B.β '' face τ
  have closed (τ) (ht : τ ∈ B.facets) : IsClosed (B.β '' face τ) :=
    ((face_compact τ).image_of_continuousOn (B.continuous.mono (face_subset ht))).isClosed
  have hc : IsClosed V := (B.facets.erase σ).finite_toSet.isClosed_biUnion
    (fun τ hτ => closed τ (Finset.mem_erase.mp hτ).2)
  have cover : C ⊆ (B.β '' face σ) ∪ V := by
    intro y hy
    obtain ⟨τ,ht,ht'⟩ := member y (connectedComponentIn_subset _ _ hy).1
    by_cases e : τ = σ
    · subst τ; exact Or.inl ht'
    exact Or.inr (mem_iUnion₂.mpr ⟨τ,Finset.mem_erase.mpr ⟨e,ht⟩,ht'⟩)
  refine ⟨σ,hs,?_⟩
  intro y hy
  apply interior_mem hs _ (connectedComponentIn_subset _ _ hy).2
  rcases cover hy with hy'|hy'
  · exact hy'
  obtain ⟨w,hw,hw₁,hw₂⟩ := isPreconnected_closed_iff.mp isPreconnected_connectedComponentIn
    _ _ (closed σ hs) hc cover ⟨x,mem_connectedComponentIn hx,hσ⟩ ⟨y,hy,hy'⟩
  obtain ⟨τ,ht,hw'⟩ := mem_iUnion₂.mp hw₂
  obtain ⟨hne,ht'⟩ := Finset.mem_erase.mp ht
  exact (hne (B.unique_piece ht' hs hw' hw₁ (connectedComponentIn_subset _ _ hw).2)).elim

theorem empty_seams (J : Incident B) (he : B.β '' carrier J.pieces = ∅) :
    ∃ f : E d → E d, ContinuousOn f (frontier (Ω : Set (E d))) ∧
      ∀ σ ∈ B.facets, EqOn f (J.branch σ) (B.β '' face σ) := by
  have h (x : E d) : ∃ y : E d, ∀ σ ∈ B.facets, x ∈ B.β '' face σ → y = J.branch σ x := by
    by_cases hu : ∃ σ ∈ B.facets, x ∈ B.β '' face σ
    · obtain ⟨σ,hσ,hx⟩ := hu
      exact ⟨J.branch σ x,fun τ hτ hx' => J.agree σ hσ τ hτ x hx hx' (by simp [he])⟩
    exact ⟨0,fun τ hτ hx => (hu ⟨τ,hτ,hx⟩).elim⟩
  choose f hf using h
  refine ⟨f,?_,fun σ hs x hx => hf x σ hs hx⟩
  let U := fun i : B.facets => B.β '' face i.val
  have hc : ContinuousOn f (⋃ i, U i) := by
    refine (locallyFinite_of_finite U).continuousOn_iUnion ?_ ?_
    · intro i
      exact ((face_compact _).image_of_continuousOn (B.continuous.mono (face_subset i.property))).isClosed
    intro i
    exact (J.continuous i.val i.property).congr (fun x hx => hf x _ i.property hx)
  apply hc.mono
  rw [← B.image]
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨σ,hs,hz⟩ := mem_iUnion₂.mp hz
  exact mem_iUnion.mpr ⟨⟨σ,hs⟩,mem_image_of_mem _ hz⟩

end RitzPk.Presentation
end

noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV9.Linked
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Completion Completion.Public Completion.Inputs Completion.Geometry.PersistentReference
open Completion.Public.PolynomialHistory Completion.Public.PolynomialHistory.Twin
open Set Filter MeasureTheory
open scoped Topology NNReal Distributions Classical
variable {n q k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {hd : 2 ≤ n+1} {C : StructuralConstants (n+1) B} {G : PolynomialGeometryConstants}
  {H : PersistentHistoryConstants (n+1) k} {ell ε Λ ν b : ℝ} {K : ℝ≥0}

open QualitativeFlow Presentation Presentation.Refinement
variable {N : ℕ}
open Completion.Geometry Completion.Public.PolynomialHistory.NodalImage
theorem boundary_extremes (hd : 2 ≤ n+1) (hq : 1 ≤ q) (B : Data Ω q N)
    (h : B.HolderBelowOne) (J : Incident B) :
    ∃ (P : BoundaryPresentation Ω q) (R : Refinement B P),
      (∀ σ ∈ B.facets,
        (face σ = ⋃ i, ⋃ (_ : (R.part i).σ = σ), (R.part i).label '' refFace P i) ∧
        (B.β '' face σ = ⋃ i, ⋃ (_ : (R.part i).σ = σ), physFace P i)) ∧
      P.HolderBelowOne ∧ ∃ H : P.MixedJoins q, H.selected = B.β '' carrier J.pieces ∧
        (H.selected = ∅ → ∃ f : E (n+1) → E (n+1), ContinuousOn f (frontier (Ω : Set (E (n+1)))) ∧
          ∀ σ ∈ B.facets, EqOn f (J.branch σ) (B.β '' face σ)) ∧
        (H.selected = B.β '' carrier B.skeleton →
          ∀ x ∈ frontier (Ω : Set (E (n+1))) \ H.selected, ∃ σ ∈ B.facets,
            x ∈ patchInterior B σ ∧ ∀ p ∈ connectedComponentIn
              (frontier (Ω : Set (E (n+1))) \ H.selected) x, p ∈ patchInterior B σ) ∧
        ∀ ell : ℝ, 0 < ell → TiledDirect B hd H ell := by
  obtain ⟨P,R,c,hP,H,he,all⟩ := boundary_history_direct hd hq B h J
  refine ⟨P,R,c,hP,H,he,fun h' => empty_seams J (he.symm.trans h'),?_,all⟩
  intro hs
  rw [hs]
  intro x hx
  obtain ⟨σ,hσ,sub⟩ := same_interior B hx
  exact ⟨σ,hσ,sub (mem_connectedComponentIn hx),fun _ hp => sub hp⟩
end RitzPk.FitV9.Linked
end
