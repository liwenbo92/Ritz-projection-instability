import RitzPk.Completion.Public.QualitativeR64OriginalTiles

/-!
# One fixed realization at the true Lipschitz height

Choose one representative per physical collar carrier before assigning
the combined index. The copied core charts keep their original ambient
representatives. Every remaining cell has its concrete facet, layer
and pivot with the original input basis. No refinement order is chosen.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.QualitativeFlow
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric MeasureTheory
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.Prism FixedFlowHeight
open scoped NNReal Classical Topology

variable {d m : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}
  {b : AffineBasis (Fin (d+1)) ℝ (E d)}

structure Original (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (m : ℕ) (b : AffineBasis (Fin (d+1)) ℝ (E d)) where
  R : FixedRealization Ω
  old : Fin (Q.mesh m).n → Fin R.mesh.n
  inj : Function.Injective old
  old_T : ∀ i, R.mesh.T (old i) = (Q.mesh m).T i
  old_vertices : ∀ i, R.mesh.vertices (old i) = (Q.mesh m).vertices i
  collar : ∀ i, i ∉ range old →
    ∃ (F : SurfaceFacet (P := P) Q m) (j : Fin (2^m)) (p : F.Idx),
      R.mesh.vertices i = b ∧ EqOn (R.mesh.T i).forward
        (F.chart P.height j ∘ F.param p b) (affineBasisHull b)

theorem Original.old_affine (X : Original P Q m b) (i : Fin (Q.mesh m).n)
    (h : (Q.mesh m).WholeMapAffine i) : X.R.mesh.WholeMapAffine (X.old i) := by
  unfold MappedMesh.WholeMapAffine
  rw [X.old_T]
  exact h

namespace OriginalTiles

structure Batch (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (m : ℕ) (b : AffineBasis (Fin (d+1)) ℝ (E d)) where
  n : ℕ
  piece : Fin n → Tile d
  distinct : Function.Injective (fun i => (piece i).T.cell)
  cover : P.closedStrip P.height = ⋃ i, (piece i).T.cell
  control : ∀ i, Controlled (piece i)
  rep : ∀ i, ∃ (F : SurfaceFacet (P := P) Q m) (j : Fin (2^m)) (p : F.Idx),
    F.Models P.height j p b (piece i)

theorem batch_exists (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (hd : 2 ≤ d) (m : ℕ) (b : AffineBasis (Fin (d+1)) ℝ (E d)) :
    Nonempty (Batch P Q m b) := by
  let S := SurfaceFacet.carriers (P := P) Q m P.height
  letI : Fintype S := (SurfaceFacet.carriers_finite (P := P) Q m P.height).fintype
  let e := (Fintype.equivFin S).symm
  have rep (i : Fin (Fintype.card S)) :
      ∃ X : Tile d, X.T.cell = (e i).val ∧ Controlled X ∧
        ∃ (F : SurfaceFacet (P := P) Q m) (j : Fin (2^m)) (p : F.Idx),
          F.Models P.height j p b X := by
    obtain ⟨⟨j,⟨F,p⟩⟩,he⟩ := (e i).property
    obtain ⟨X,hX,hr⟩ := true_tile (by omega) F j p b
    exact ⟨X,hX.cell_eq.trans he,hr,F,j,p,hX⟩
  choose X hs using rep
  have he := fun i => (hs i).1
  refine ⟨⟨_,X,?_,?_,fun i => (hs i).2.1,fun i => (hs i).2.2⟩⟩
  · intro i j hij
    exact e.injective (Subtype.ext ((he i).symm.trans (hij.trans (he j))))
  · rw [SurfaceFacet.union_carriers Q hd m P.actual_short]
    ext x
    constructor
    · intro hx
      obtain ⟨T,hT,hx⟩ := mem_sUnion.mp hx
      obtain ⟨i,hi⟩ := e.surjective ⟨T,hT⟩
      exact mem_iUnion.mpr ⟨i,by rw [he i,hi]; exact hx⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      rw [he i] at hi
      exact mem_sUnion.mpr ⟨(e i).val,(e i).property,hi⟩

namespace Batch
variable (W : Batch P Q m b)

abbrev Index := Fin (Q.mesh m).n ⊕ Fin W.n

def tile : W.Index → Tile d := Sum.elim (Tile.old Q m) W.piece

def label : W.Index ≃ Fin (Fintype.card W.Index) := Fintype.equivFin _

theorem metric (a : W.Index) : Controlled (W.tile a) := by
  cases a with
  | inl i => exact old_control Q m i
  | inr j => exact W.control j

theorem seam (j : Fin W.n) : (W.piece j).Attached Q m := by
  obtain ⟨_,_,_,h⟩ := W.rep j
  exact h.attached P.actual_short

theorem matched (i j : W.Index) : (W.tile i).Meets (W.tile j) := by
  cases i with
  | inl a =>
    cases j with
    | inl c => exact Tile.old_meets Q m a c
    | inr c => exact (W.seam c).meets a
  | inr a =>
    cases j with
    | inl c => exact ((W.seam a).meets c).symm
    | inr c =>
      obtain ⟨_,_,_,hi⟩ := W.rep a
      obtain ⟨_,_,_,hj⟩ := W.rep c
      exact hi.meets hj P.actual_short

theorem different (i : Fin (Q.mesh m).n) (j : Fin W.n) :
    ((Q.mesh m).T i).cell ≠ (W.piece j).T.cell := by
  intro he
  obtain ⟨x,hx⟩ := (Q.mesh m).interiorsNonempty i
  have hp := (Q.mesh m).interiorsFit i hx
  have hw : x ∈ P.closedStrip P.height := by
    rw [W.cover]
    exact mem_iUnion.mpr ⟨j,he ▸ (interior_subset hx)⟩
  have hf : x ∈ frontier (P.proxy : Set (E d)) := by
    rw [← P.actual_short.normalized_seam]
    exact ⟨hw,subset_closure hp⟩
  rw [P.proxy.isOpen.frontier_eq] at hf
  exact hf.2 hp

theorem disjoint (i j : W.Index) (h : i ≠ j) :
    AEDisjoint volume (W.tile i).T.cell (W.tile j).T.cell := by
  have hm := W.matched i j
  cases i with
  | inl a =>
    cases j with
    | inl c => exact (Q.mesh m).aeDisjoint (show a ≠ c from fun e => h (congrArg Sum.inl e))
    | inr c => exact hm.ae (W.different a c)
  | inr a =>
    cases j with
    | inl c => exact hm.ae (Ne.symm (W.different c a))
    | inr c => exact hm.ae (fun e => h (congrArg Sum.inr (W.distinct e)))

theorem cover_all : closure (Ω : Set (E d)) = ⋃ i, (W.tile i).T.cell := by
  have hΩ : (Ω : Set (E d)) = P.subgraph P.height := P.domain_eq
  rw [hΩ,P.actual_short.closure_eq,(Q.mesh m).cover,W.cover]
  ext x
  constructor
  · rintro (hx | hx)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨Sum.inl i,hi⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨Sum.inr i,hi⟩
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    cases i with
    | inl j => exact Or.inl (mem_iUnion.mpr ⟨j,hi⟩)
    | inr j => exact Or.inr (mem_iUnion.mpr ⟨j,hi⟩)

theorem top (z : E d) (hz : z ∈ frontier (Ω : Set (E d))) :
    ∃ i s, z ∈ (W.tile i).face s ∧ (W.tile i).face s ⊆ frontier (Ω : Set (E d)) := by
  have he : frontier (Ω : Set (E d)) =
      P.cap P.height '' frontier (P.proxy : Set (E d)) := P.boundary_eq
  rw [he] at hz ⊢
  obtain ⟨p,hp,rfl⟩ := hz
  have hm : P.cap P.height p ∈ P.closedStrip P.height :=
    ⟨(p,P.height p),⟨hp,(P.actual_short.pos p hp).le,le_rfl⟩,rfl⟩
  rw [W.cover] at hm
  obtain ⟨i,hi⟩ := mem_iUnion.mp hm
  obtain ⟨_,_,_,hX⟩ := W.rep i
  obtain ⟨s,hs⟩ := hX.cap_face P.actual_short
  refine ⟨Sum.inr i,s,?_⟩
  change P.cap P.height p ∈ (W.piece i).face s ∧ (W.piece i).face s ⊆ _
  rw [hs]
  exact ⟨⟨hi,mem_image_of_mem _ hp⟩,inter_subset_right⟩

def mesh (hd : 0 < d) : MappedMesh Ω where
  n := Fintype.card W.Index
  nPos := Fintype.card_pos_iff.mpr ⟨Sum.inl ⟨0,(Q.mesh m).nPos⟩⟩
  bounded := by
    have hc : IsCompact (closure (Ω : Set (E d))) := by
      rw [W.cover_all]
      exact isCompact_iUnion (fun i => (W.tile i).T.compactCell)
    exact hc.isBounded.subset subset_closure
  T i := (W.tile (W.label.symm i)).T
  vertices i := (W.tile (W.label.symm i)).basis
  independent i := (W.tile (W.label.symm i)).basis.ind
  refSimplex i := (W.tile (W.label.symm i)).hull.symm
  interiorsFit := by
    intro i
    have hs : (W.tile (W.label.symm i)).T.cell ⊆ closure (Ω : Set (E d)) := by
      rw [W.cover_all]
      exact subset_iUnion (fun j => (W.tile j).T.cell) _
    refine (interior_mono hs).trans_eq ?_
    have hΩ : (Ω : Set (E d)) = P.subgraph P.height := P.domain_eq
    rw [hΩ]
    obtain ⟨_,_,_,hg⟩ := P.uniform_subgraph_charts hd P.heightLip
    apply regular_open_of_boundaryGraphs (P.actual_short.isOpen hd)
    intro z hz
    obtain ⟨G,_⟩ := (hg _ P.actual_short).2 z hz
    exact ⟨G⟩
  interiorsNonempty i :=
    interior_of_partition W.tile W.cover_all W.disjoint _ (W.metric (W.label.symm i))
  cover := by
    change closure (Ω : Set (E d)) = ⋃ i, (W.tile (W.label.symm i)).T.cell
    rw [W.cover_all]
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨W.label j,by rwa [Equiv.symm_apply_apply]⟩
    · intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨W.label.symm j,hj⟩
  aeDisjoint := by
    intro i j hij
    exact W.disjoint _ _ (fun e => hij (W.label.symm.injective e))

def fixed (hd : 0 < d) : FixedRealization Ω where
  mesh := W.mesh hd
  faceToFace := by
    intro i j _
    obtain ⟨s,t,hs,hl⟩ := W.matched (W.label.symm i) (W.label.symm j)
    exact ⟨s,t,hs,hs.trans hl.1.eq⟩
  compatible := by
    intro i j _ s t hs ht
    exact (W.matched (W.label.symm i) (W.label.symm j)).transition (s := s) (t := t) hs ht
  boundaryFitted := by
    intro z hz
    obtain ⟨i,s,hs⟩ := W.top z hz
    refine ⟨W.label i,s,?_⟩
    change z ∈ (W.tile (W.label.symm (W.label i))).face s ∧
      (W.tile (W.label.symm (W.label i))).face s ⊆ _
    rw [Equiv.symm_apply_apply]
    exact hs
  chartBound i := (W.metric (W.label.symm i)).choose
  chartBiLipschitz i := (W.metric (W.label.symm i)).choose_spec

def result (hd : 0 < d) : Original P Q m b where
  R := W.fixed hd
  old i := W.label (Sum.inl i)
  inj := fun _ _ h => Sum.inl.inj (W.label.injective h)
  old_T i := by
    change (W.tile (W.label.symm (W.label (Sum.inl i)))).T = _
    rw [Equiv.symm_apply_apply] <;> rfl
  old_vertices i := by
    change (fun a => (W.tile (W.label.symm (W.label (Sum.inl i)))).basis a) = _
    rw [Equiv.symm_apply_apply] <;> rfl
  collar := by
    intro i hi
    have hex : ∃ a, W.label.symm i = Sum.inr a := by
      cases h : W.label.symm i with
      | inl a => exact (hi ⟨a,(congrArg W.label h.symm).trans (W.label.apply_symm_apply i)⟩).elim
      | inr a => exact ⟨a,rfl⟩
    obtain ⟨a,ha⟩ := hex
    obtain ⟨F,j,p,h⟩ := W.rep a
    refine ⟨F,j,p,?_⟩
    change (fun k => (W.tile (W.label.symm i)).basis k) = (fun k => b k) ∧
      EqOn (W.tile (W.label.symm i)).T.forward _ _
    rw [ha]
    refine ⟨?_,h.eq⟩
    change (fun k => (W.piece a).basis k) = _
    rw [h.basis]

end Batch
end OriginalTiles

def original (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (hd : 2 ≤ d) (m : ℕ) (b : AffineBasis (Fin (d+1)) ℝ (E d)) :
    Original P Q m b :=
  (Classical.choice (OriginalTiles.batch_exists P Q hd m b)).result (by omega)

end RitzPk.Completion.Public.QualitativeFlow
