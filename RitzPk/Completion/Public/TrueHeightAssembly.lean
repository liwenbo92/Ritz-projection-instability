import RitzPk.Completion.Public.TrueHeightTiles
import RitzPk.Completion.Public.StaircaseFitting

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.AffineInterpolation
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.Prism Set Metric MeasureTheory
open scoped NNReal Classical Topology BigOperators

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}
  {B : SplitBounds} {m : ℕ} {u : E d → ℝ} {L : ℝ≥0}

namespace FixedFlowHeight.SurfaceFacet

theorem assemble_C2 (hd : 2 ≤ d) (Q : SurfaceP1Hierarchy P.proxy)
    (B : SplitBounds) (m : ℕ) (H : P.ShortHeight u L)
    (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (build : ∀ (F : SurfaceFacet (P := P) Q m) (j : Fin (2^m)) (p : F.Idx),
      ∃ X : Tile d, F.Models u j p b X ∧
        (0 < physicalInradius X.T.cell ∧ diam X.T.cell / physicalInradius X.T.cell ≤ B.shape) ∧
        (B.a * heightScale m ≤ diam X.T.cell ∧ diam X.T.cell ≤ B.b * heightScale m) ∧
        CollarRegular X (prismScale m) B.curvature B.inverseCost ∧ CellwiseLift.Chart2 X.T) :
    ∃ W : CollarTiles P Q B m u, ∀ i, CellwiseLift.Chart2 (W.piece i).T := by
  let S := carriers Q m u
  letI : Fintype S := (carriers_finite Q m u).fintype
  let e := (Fintype.equivFin S).symm
  have rep (i : Fin (Fintype.card S)) :
      ∃ X : Tile d, X.T.cell = (e i).val ∧
        (∃ (F : SurfaceFacet (P := P) Q m) (j : Fin (2^m)) (p : F.Idx), F.Models u j p b X) ∧
        (0 < physicalInradius X.T.cell ∧ diam X.T.cell / physicalInradius X.T.cell ≤ B.shape) ∧
        (B.a * heightScale m ≤ diam X.T.cell ∧ diam X.T.cell ≤ B.b * heightScale m) ∧
        CollarRegular X (prismScale m) B.curvature B.inverseCost ∧ CellwiseLift.Chart2 X.T := by
    obtain ⟨⟨j,⟨F,p⟩⟩,he⟩ := (e i).property
    obtain ⟨X,hX,hr⟩ := build F j p
    exact ⟨X,hX.cell_eq.trans he,⟨F,j,p,hX⟩,hr⟩
  choose X hXspec using rep
  have he := fun i => (hXspec i).1
  have hm := fun i => (hXspec i).2.1
  have hshape := fun i => (hXspec i).2.2.1
  have hsizes := fun i => (hXspec i).2.2.2.1
  have hreg := fun i => (hXspec i).2.2.2.2
  have hc : P.closedStrip u = ⋃ i, (X i).T.cell := by
    rw [union_carriers Q hd m H]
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
  refine ⟨{
    n := Fintype.card S
    piece := X
    distinct := ?_
    seam := ?_
    meet := ?_
    cover := hc
    top := ?_
    shape := hshape
    sizes := hsizes
    regular := fun i => (hreg i).1 },fun i => (hreg i).2⟩
  · intro i j hij
    exact e.injective (Subtype.ext ((he i).symm.trans (hij.trans (he j))))
  · intro i
    obtain ⟨_,_,_,hi⟩ := hm i
    exact hi.attached H
  · intro i j _
    obtain ⟨_,_,_,hi⟩ := hm i
    obtain ⟨_,_,_,hj⟩ := hm j
    exact hi.meets hj H
  · intro z hz
    have hmz : P.cap u z ∈ P.closedStrip u :=
      ⟨(z,u z),⟨hz,(H.pos z hz).le,le_rfl⟩,rfl⟩
    rw [hc] at hmz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hmz
    obtain ⟨_,_,_,hX⟩ := hm i
    obtain ⟨s,hs⟩ := hX.cap_face H
    refine ⟨i,s,?_⟩
    rw [hs]
    exact ⟨⟨hi,mem_image_of_mem _ hz⟩,inter_subset_right⟩

end FixedFlowHeight.SurfaceFacet

theorem refinement_chart2 {D : TopologicalSpace.Opens (E d)}
    {R : FixedRealization D} {M : MappedMesh D} (A : FixedRefinement R M)
    (hr : ∀ j, CellwiseLift.Chart2 (R.mesh.T j)) (i : Fin M.n) :
    CellwiseLift.Chart2 (M.T i) := by
  obtain ⟨g,hg,he⟩ := hr (A.parent i)
  refine ⟨g ∘ A.reference i,?_,?_⟩
  · intro x hx
    exact (hg _ (A.referenceInto i hx)).comp x (CellwiseLift.affine_C2 (A.reference i)).contDiffAt
  · intro x hx
    exact (he (A.referenceInto i hx)).trans (A.forwardIdentity i hx).symm

namespace CollarTiles
variable (W : CollarTiles P Q B m u)

theorem split_C2 (H : P.ShortHeight u L) (hd : 0 < d)
    (hcore : ∀ i, CellwiseLift.Chart2 ((Q.mesh m).T i))
    (hcollar : ∀ i, CellwiseLift.Chart2 (W.piece i).T) :
    ∃ Z : SplitPrism P Q (B.withCore Q) m u,
      (∀ i, CellwiseLift.Chart2 (Z.M.T i)) ∧
      ∀ i, (∃ j, Z.M.T i = (Q.mesh m).T j) ∨ (Z.M.T i).cell ⊆ P.closedStrip u := by
  obtain ⟨R,M,_,hg⟩ := P.uniform_subgraph_charts hd L
  have hr : interior (closure (P.subgraph u)) = P.subgraph u := by
    apply regular_open_of_boundaryGraphs (H.isOpen hd)
    intro z hz
    obtain ⟨G,_⟩ := (hg u H).2 z hz
    exact ⟨G⟩
  let N := W.mesh H hd hr
  refine ⟨{
    U := ⟨P.subgraph u,H.isOpen hd⟩
    subgraph := rfl
    M := N
    faces := ?_
    compatible := ?_
    boundary := ?_
    shape := fun i => W.shape_all (W.label.symm i)
    sizes := fun i => W.sizes_all (W.label.symm i)
    pieces := ?_ },?_,?_⟩
  · intro i j hij
    obtain ⟨s,t,hs,hl⟩ := W.matched (W.label.symm i) (W.label.symm j)
      (fun e => hij (W.label.symm.injective e))
    exact ⟨s,t,hs,hs.trans hl.1.eq⟩
  · intro i j hij s t hs ht
    exact (W.matched (W.label.symm i) (W.label.symm j)
      (fun e => hij (W.label.symm.injective e))).transition (s := s) (t := t) hs ht
  · intro x hx
    change x ∈ frontier (P.subgraph u) at hx
    rw [H.frontier_eq hd] at hx
    obtain ⟨p,hp,rfl⟩ := hx
    obtain ⟨i,s,hi,hs⟩ := W.top p hp
    refine ⟨W.label (Sum.inr i),s,?_⟩
    change P.cap u p ∈ (W.tile (W.label.symm (W.label (Sum.inr i)))).face s ∧
      (W.tile (W.label.symm (W.label (Sum.inr i)))).face s ⊆ frontier (P.subgraph u)
    rw [Equiv.symm_apply_apply,H.frontier_eq hd]
    exact ⟨hi,hs⟩
  · intro i
    rcases W.classify (W.label.symm i) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.smooth,h.curvature,h.inverse⟩
  · intro i
    change CellwiseLift.Chart2 (W.tile (W.label.symm i)).T
    cases W.label.symm i with
    | inl j => exact hcore j
    | inr j => exact hcollar j
  · intro i
    change (∃ j, (W.tile (W.label.symm i)).T = (Q.mesh m).T j) ∨
      (W.tile (W.label.symm i)).T.cell ⊆ P.closedStrip u
    cases W.label.symm i with
    | inl j => exact Or.inl ⟨j,rfl⟩
    | inr j =>
      right
      rw [W.cover]
      exact subset_iUnion (fun a => (W.piece a).T.cell) j

end CollarTiles
end RitzPk.Completion.Public
