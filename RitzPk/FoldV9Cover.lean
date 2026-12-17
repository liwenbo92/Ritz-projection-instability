import RitzPk.FoldV9Joint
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

theorem cap {S : Set (E d × ℝ)} (h : ∀ x ∈ S, x.2 ≤ 0) :
    convexHull ℝ {x ∈ S | x.2 = 0} = {x ∈ convexHull ℝ S | x.2 = 0} := by
  let C := convexHull ℝ {x ∈ S | x.2 = 0}
  let D : Set (E d × ℝ) := {x | x.2 ≤ 0 ∧ (x.2 = 0 → x ∈ C)}
  have hd : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    have hx' := hx.1
    have hy' := hy.1
    change a*x.2+b*y.2 ≤ 0 ∧ (a*x.2+b*y.2 = 0 → _)
    refine ⟨by nlinarith,fun he => ?_⟩
    rcases ha.eq_or_lt with h0|ha
    · have h1 : b = 1 := by linarith
      simp only [← h0,h1,zero_mul,one_mul,zero_add,zero_smul,one_smul] at he ⊢
      exact hy.2 he
    rcases hb.eq_or_lt with h0|hb
    · have h1 : a = 1 := by linarith
      simp only [← h0,h1,zero_mul,one_mul,add_zero,zero_smul,one_smul] at he ⊢
      exact hx.2 he
    exact convex_convexHull ℝ _ (hx.2 (by nlinarith)) (hy.2 (by nlinarith)) ha.le hb.le hab
  have hs : S ⊆ D := fun x hx => ⟨h x hx,fun he => subset_convexHull ℝ _ ⟨hx,he⟩⟩
  apply Subset.antisymm
  · refine convexHull_min (fun x hx => ⟨subset_convexHull ℝ _ hx.1,hx.2⟩) ?_
    intro x hx y hy a b ha hb hab
    refine ⟨convex_convexHull ℝ _ hx.1 hy.1 ha hb hab,?_⟩
    change a*x.2+b*y.2 = 0
    rw [hx.2,hy.2]; ring
  exact fun _ hx => (convexHull_min hs hd hx.1).2 hx.2

namespace Layer
variable {M : BoundaryFittedMesh O} {m : ℕ} (L : Layer Ω O M m)

def sets := range L.bed ∪ range (fun U : Steps.Tile M m => U.nodes L.r)

theorem core (s : (simplicialTopCells M.complex)) : simplicialTopCellHull M.complex s ⊆ closure (O : Set (E d)) := by
  rw [← M.carrier_eq]
  exact fun _ hx => _root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨_,s.property.1,hx⟩

theorem has {x} (hx : x ∈ M.complex.space) : ∃ s : (simplicialTopCells M.complex), x ∈ simplicialTopCellHull M.complex s := by
  obtain ⟨s,hs,hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
  obtain ⟨t,ht⟩ := face_in_topCell M hs
  exact ⟨t,convexHull_mono (show (s : Set (E d)) ⊆ (t.val : Set (E d)) from ht) hxs⟩

def data : Cover Ω L.G where
  sets := L.sets
  finite := by
    letI := (simplicialTopCells_finite M.complex M.finite_faces).fintype
    letI : Finite (Steps.Tile M m) := Steps.Tile.finite
    exact (finite_range _).union (finite_range _)
  ne := by
    obtain ⟨x,hx⟩ := L.core_ne
    obtain ⟨s,_⟩ := has (M := M) (x := x) (by rw [M.carrier_eq]; exact subset_closure hx)
    exact ⟨_,Or.inl ⟨s,rfl⟩⟩
  charts := by
    rintro _ (⟨s,rfl⟩|⟨U,rfl⟩)
    · exact L.bed_chart s
    exact L.stair_chart U
  regular := L.regular
  cover := by
    rw [L.cover]
    ext x
    simp only [mem_union,mem_iUnion,exists_prop]
    constructor
    · rintro (hx|⟨U,hx⟩)
      · obtain ⟨s,h⟩ := has hx
        exact ⟨_,Or.inl ⟨s,rfl⟩,by rwa [L.bed_cell]⟩
      exact ⟨_,Or.inr ⟨U,rfl⟩,by rwa [L.stair_cell]⟩
    rintro ⟨_,(⟨s,rfl⟩|⟨U,rfl⟩),h⟩
    · rw [L.bed_cell] at h
      exact .inl (by rw [M.carrier_eq]; exact core s h)
    exact .inr ⟨U,by rwa [L.stair_cell] at h⟩
  common := by
    rintro _ (⟨s,rfl⟩|⟨U,rfl⟩) _ (⟨t,rfl⟩|⟨V,rfl⟩)
    · exact L.bed_bed s t
    · rw [inter_comm,L.joint,inter_comm]
    · exact L.joint U t
    exact L.stair_stair U V
  top := by
    rintro z hz _ (⟨s,rfl⟩|⟨U,rfl⟩) h
    · rw [L.bed_cell] at h
      exact (disjoint_left.mp L.away (core s h) hz).elim
    have hsub : convexHull ℝ (U.nodes L.r) ⊆ L.band := by rw [L.stair]; exact L.sub U
    refine ⟨{x ∈ U.nodes L.r | x.2 = 0},fun _ hx => hx.1,?_⟩
    rw [cap (fun x hx => (hsub (subset_convexHull ℝ _ hx)).2.2)]
    obtain ⟨x,hx,rfl⟩ := h
    refine ⟨⟨x,⟨hx,(L.boundary (hsub hx)).mp hz⟩,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact (L.boundary (hsub hy.1)).mpr hy.2

end Layer
end RitzPk.FitV9.Tube.Fold
end
