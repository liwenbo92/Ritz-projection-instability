import RitzPk.FoldV9Meet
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

structure Batch (Ω : TopologicalSpace.Opens (E d)) (G : (E d × ℝ) → E d) where
  n : ℕ
  pos : 0 < n
  nodes : Fin n → Set (E d × ℝ)
  chart : ∀ i, Chart G (nodes i)
  distinct : Function.Injective (fun i => (chart i).T.T.cell)
  cover : closure (Ω : Set (E d)) = ⋃ i, (chart i).T.T.cell
  common : ∀ i j, (chart i).T.T.cell ∩ (chart j).T.T.cell = G '' convexHull ℝ (nodes i ∩ nodes j)
  regular : interior (closure (Ω : Set (E d))) = (Ω : Set (E d))
  top : ∀ z ∈ frontier (Ω : Set (E d)), ∃ i, ∃ D ⊆ nodes i,
    z ∈ G '' convexHull ℝ D ∧ G '' convexHull ℝ D ⊆ frontier (Ω : Set (E d))

variable {G : (E d × ℝ) → E d}
namespace Batch
variable (A : Batch Ω G)

theorem matched (i j : Fin A.n) : (A.chart i).T.Meets (A.chart j).T :=
  (A.chart i).meet (A.chart j) (A.common i j)

theorem disjoint (i j : Fin A.n) (h : i ≠ j) :
    AEDisjoint volume (A.chart i).T.T.cell (A.chart j).T.T.cell :=
  (A.matched i j).ae (A.distinct.ne h)

def mesh : MappedMesh Ω where
  n := A.n
  nPos := A.pos
  bounded := by
    have hc : IsCompact (closure (Ω : Set (E d))) := by
      rw [A.cover]
      exact isCompact_iUnion (fun i => (A.chart i).T.T.compactCell)
    exact hc.isBounded.subset subset_closure
  T i := (A.chart i).T.T
  vertices i := (A.chart i).T.basis
  independent i := (A.chart i).T.basis.ind
  refSimplex i := (A.chart i).T.hull.symm
  interiorsFit i := by
    refine (interior_mono ?_).trans_eq A.regular
    rw [A.cover]
    exact subset_iUnion (fun j => (A.chart j).T.T.cell) i
  interiorsNonempty i :=
    interior_of_partition (fun j => (A.chart j).T) A.cover A.disjoint i (A.chart i).control
  cover := A.cover
  aeDisjoint := A.disjoint

def fixed : FixedRealization Ω where
  mesh := A.mesh
  faceToFace := by
    intro i j _
    obtain ⟨s,t,hs,hl⟩ := A.matched i j
    exact ⟨s,t,hs,hs.trans hl.1.eq⟩
  compatible := by
    intro i j _ s t hs ht
    exact (A.matched i j).transition (s := s) (t := t) hs ht
  boundaryFitted := by
    intro z hz
    obtain ⟨i,D,hd,hm,he⟩ := A.top z hz
    obtain ⟨s,hs⟩ := (A.chart i).part hd
    refine ⟨i,s,?_⟩
    change z ∈ (A.chart i).T.face s ∧ (A.chart i).T.face s ⊆ _
    rw [Chart.face_image,hs]
    exact ⟨hm,he⟩
  chartBound i := (A.chart i).control.choose
  chartBiLipschitz i := (A.chart i).control.choose_spec

end Batch

structure Cover (Ω : TopologicalSpace.Opens (E d)) (G : (E d × ℝ) → E d) where
  sets : Set (Set (E d × ℝ))
  finite : sets.Finite
  ne : sets.Nonempty
  charts : ∀ s ∈ sets, Nonempty (Chart G s)
  regular : interior (closure (Ω : Set (E d))) = (Ω : Set (E d))
  cover : closure (Ω : Set (E d)) = ⋃ s ∈ sets, G '' convexHull ℝ s
  common : ∀ s ∈ sets, ∀ t ∈ sets,
    G '' convexHull ℝ s ∩ G '' convexHull ℝ t = G '' convexHull ℝ (s ∩ t)
  top : ∀ z ∈ frontier (Ω : Set (E d)), ∀ s ∈ sets, z ∈ G '' convexHull ℝ s →
    ∃ D ⊆ s, z ∈ G '' convexHull ℝ D ∧ G '' convexHull ℝ D ⊆ frontier (Ω : Set (E d))

theorem realize (C : Cover Ω G) :
    ∃ A : Batch Ω G, (∀ i, A.nodes i ∈ C.sets) ∧
      ∀ s ∈ C.sets, ∃ i, (A.fixed.mesh.T i).cell = G '' convexHull ℝ s := by
  let F : Set (E d × ℝ) → Set (E d) := fun s => G '' convexHull ℝ s
  letI := (C.finite.image F).fintype
  let n := Fintype.card (F '' C.sets)
  let e : Fin n ≃ ↥(F '' C.sets) := (Fintype.equivFin _).symm
  have hn : 0 < n := Fintype.card_pos_iff.mpr (C.ne.image F).to_subtype
  choose S hs he using fun i => (e i).property
  let X := fun i => (C.charts (S i) (hs i)).some
  have hc (i) : (X i).T.T.cell = (e i).val := (X i).cell.trans (he i)
  have all (s) (h : s ∈ C.sets) : ∃ i, (X i).T.T.cell = F s := by
    obtain ⟨i,hi⟩ := e.surjective ⟨_,mem_image_of_mem F h⟩
    exact ⟨i,by rw [hc,hi]⟩
  have cov : closure (Ω : Set (E d)) = ⋃ i, (X i).T.T.cell := by
    rw [C.cover]
    apply Subset.antisymm
    · apply iUnion₂_subset
      intro s h
      obtain ⟨i,hi⟩ := all s h
      exact hi.symm.subset.trans (subset_iUnion (fun j => (X j).T.T.cell) i)
    exact iUnion_subset fun i => (X i).cell.subset.trans
      (subset_iUnion₂ (s := fun s _ => F s) (S i) (hs i))
  refine ⟨⟨n,hn,S,X,?_,cov,?_,C.regular,?_⟩,hs,all⟩
  · intro i j h
    exact e.injective (Subtype.ext ((hc i).symm.trans (h.trans (hc j))))
  · intro i j
    rw [(X i).cell,(X j).cell]
    exact C.common _ (hs i) _ (hs j)
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp (cov.subset (frontier_subset_closure hz))
  rw [(X i).cell] at hi
  exact ⟨i,C.top z hz _ (hs i) hi⟩

end RitzPk.FitV9.Tube.Fold
end
