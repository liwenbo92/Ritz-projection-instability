import RitzPk.Completion.Geometry.PrismTile
import RitzPk.Completion.Public.NormalizedStrip
import RitzPk.Completion.Public.SplitRealization

/-!
# Assemble the complete mesh from the positive strip

Only the new collar cells are supplied. A bottom face in a single proxy
tile suffices for the cross intersections. No volume condition on the
interior of the old proxy is added. The top condition concerns precisely
the positive height image, independently of its frontier description.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.AffineInterpolation
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.Prism Set Metric MeasureTheory
open scoped NNReal Classical Topology BigOperators

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}
  {B : SplitBounds} {m : ℕ} {u : E d → ℝ} {L : ℝ≥0}

def SplitBounds.withCore (B : SplitBounds) (Q : SurfaceP1Hierarchy P.proxy) : SplitBounds where
  a := min Q.a B.a
  b := max Q.b B.b
  shape := max Q.shape B.shape
  curvature := B.curvature
  inverseCost := B.inverseCost
  a_pos := lt_min Q.a_pos B.a_pos
  b_pos := Q.b_pos.trans_le (le_max_left _ _)
  shape_pos := Q.shape_pos.trans_le (le_max_left _ _)

structure CollarRegular (X : Tile d) (H C J : ℝ≥0) : Prop where
  smooth : ∀ x, x ∈ X.T.refCell → DifferentiableAt ℝ X.T.forward x
  curvature : ∃ K : ℝ≥0,
    LipschitzOnWith K (fderiv ℝ X.T.forward) X.T.refCell ∧
      (K:ℝ) * diam X.T.refCell ^ 2 ≤ (↑(C * H^2) : ℝ)
  inverse : ∃ K : ℝ≥0, LipschitzOnWith K X.T.inverse X.T.cell ∧
    (∑ j, ‖coordDerivative X.basis j‖) * (K:ℝ) * (H:ℝ) ≤ (J:ℝ)

structure CollarTiles (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (B : SplitBounds) (m : ℕ) (u : E d → ℝ) where
  n : ℕ
  piece : Fin n → Tile d
  distinct : Function.Injective (fun i => (piece i).T.cell)
  seam : ∀ i, (piece i).Attached Q m
  meet : ∀ i j, i ≠ j → (piece i).Meets (piece j)
  cover : P.closedStrip u = ⋃ i, (piece i).T.cell
  top : ∀ p ∈ frontier (P.proxy : Set (E d)), ∃ i s,
    P.cap u p ∈ (piece i).face s ∧
    (piece i).face s ⊆ P.cap u '' frontier (P.proxy : Set (E d))
  shape : ∀ i, 0 < physicalInradius (piece i).T.cell ∧
    diam (piece i).T.cell / physicalInradius (piece i).T.cell ≤ B.shape
  sizes : ∀ i, B.a*heightScale m ≤ diam (piece i).T.cell ∧
    diam (piece i).T.cell ≤ B.b*heightScale m
  regular : ∀ i, CollarRegular (piece i) (prismScale m) B.curvature B.inverseCost

namespace CollarTiles
variable (W : CollarTiles P Q B m u)

abbrev Index := Fin (Q.mesh m).n ⊕ Fin W.n

def tile : W.Index → Tile d := Sum.elim (Tile.old Q m) W.piece

def label : W.Index ≃ Fin (Fintype.card W.Index) := Fintype.equivFin _

theorem cover_all (H : P.ShortHeight u L) :
    closure (P.subgraph u) = ⋃ i, (W.tile i).T.cell := by
  rw [H.closure_eq,(Q.mesh m).cover,W.cover]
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

theorem matched (i j : W.Index) (h : i ≠ j) : (W.tile i).Meets (W.tile j) := by
  cases i with
  | inl a =>
    cases j with
    | inl b => exact Tile.old_meets Q m a b
    | inr b => exact (W.seam b).meets a
  | inr a =>
    cases j with
    | inl b => exact ((W.seam a).meets b).symm
    | inr b => exact W.meet a b (fun e => h (congrArg Sum.inr e))

theorem different (H : P.ShortHeight u L) (i : Fin (Q.mesh m).n) (j : Fin W.n) :
    ((Q.mesh m).T i).cell ≠ (W.piece j).T.cell := by
  intro he
  obtain ⟨x,hx⟩ := (Q.mesh m).interiorsNonempty i
  have hp := (Q.mesh m).interiorsFit i hx
  have hw : x ∈ P.closedStrip u := by
    rw [W.cover]
    exact mem_iUnion.mpr ⟨j,he ▸ (interior_subset hx)⟩
  have hf : x ∈ frontier (P.proxy : Set (E d)) := by
    rw [← H.normalized_seam]
    exact ⟨hw,subset_closure hp⟩
  rw [P.proxy.isOpen.frontier_eq] at hf
  exact hf.2 hp

theorem disjoint (H : P.ShortHeight u L) (i j : W.Index) (h : i ≠ j) :
    AEDisjoint volume (W.tile i).T.cell (W.tile j).T.cell := by
  have hm := W.matched i j h
  cases i with
  | inl a =>
    cases j with
    | inl b => exact (Q.mesh m).aeDisjoint (show a ≠ b from fun e => h (congrArg Sum.inl e))
    | inr b => exact hm.ae (W.different H a b)
  | inr a =>
    cases j with
    | inl b => exact hm.ae (Ne.symm (W.different H b a))
    | inr b => exact hm.ae (fun e => h (congrArg Sum.inr (W.distinct e)))

theorem shape_all (i : W.Index) :
    0 < physicalInradius (W.tile i).T.cell ∧
    diam (W.tile i).T.cell / physicalInradius (W.tile i).T.cell ≤ (B.withCore Q).shape := by
  cases i with
  | inl j => exact ⟨(Q.shapes m j).1,(Q.shapes m j).2.trans (le_max_left _ _)⟩
  | inr j => exact ⟨(W.shape j).1,(W.shape j).2.trans (le_max_right _ _)⟩

theorem sizes_all (i : W.Index) :
    (B.withCore Q).a * heightScale m ≤ diam (W.tile i).T.cell ∧
    diam (W.tile i).T.cell ≤ (B.withCore Q).b * heightScale m := by
  have hp := (heightScale_pos m).le
  cases i with
  | inl j =>
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hp).trans (Q.sizes m j).1,
      (Q.sizes m j).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)⟩
  | inr j =>
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hp).trans (W.sizes j).1,
      (W.sizes j).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)⟩

/-- Reindex once. The exact copied fields of every old tile are kept. -/
def mesh (H : P.ShortHeight u L) (hd : 0 < d) (hr : interior (closure (P.subgraph u)) =
    P.subgraph u) : MappedMesh (⟨P.subgraph u,H.isOpen hd⟩ : TopologicalSpace.Opens (E d)) where
  n := Fintype.card W.Index
  nPos := Fintype.card_pos_iff.mpr ⟨Sum.inl ⟨0,(Q.mesh m).nPos⟩⟩
  bounded := by
    have hc : IsCompact (closure (P.subgraph u)) := by
      rw [H.closure_eq]
      exact P.proxyBounded.isCompact_closure.union H.strip_compact
    exact hc.isBounded.subset subset_closure
  T i := (W.tile (W.label.symm i)).T
  vertices i := (W.tile (W.label.symm i)).basis
  independent i := (W.tile (W.label.symm i)).basis.ind
  refSimplex i := (W.tile (W.label.symm i)).hull.symm
  interiorsFit := by
    intro i
    have hs : (W.tile (W.label.symm i)).T.cell ⊆ closure (P.subgraph u) := by
      rw [W.cover_all H]
      exact subset_iUnion (fun j => (W.tile j).T.cell) _
    exact (interior_mono hs).trans_eq hr
  interiorsNonempty := by
    intro i
    let X := W.tile (W.label.symm i)
    have hv : X.basis 0 ∈ X.T.refCell := by
      rw [← X.hull]
      exact subset_convexHull ℝ _ (mem_range_self _)
    exact tile_interior_nonempty X.T ⟨_,X.T.mapsForward hv⟩ (W.shape_all _).1
  cover := by
    change closure (P.subgraph u) = ⋃ i, (W.tile (W.label.symm i)).T.cell
    rw [W.cover_all H]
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
    exact W.disjoint H _ _ (fun e => hij (W.label.symm.injective e))

theorem classify (a : W.Index) :
    (∃ j, (W.tile a).T = (Q.mesh m).T j) ∨
    CollarRegular (W.tile a) (prismScale m) B.curvature B.inverseCost := by
  cases a with
  | inl j => exact Or.inl ⟨j,rfl⟩
  | inr j => exact Or.inr (W.regular j)

include W in
theorem split (H : P.ShortHeight u L) (hd : 0 < d) :
    Nonempty (SplitPrism P Q (B.withCore Q) m u) := by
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
    pieces := ?_ }⟩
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

end CollarTiles

/-- This is the remaining construction on the positive strip alone.
No choice of chart radius, ambient deformation, volume mesh or schedule
occurs in its statement. -/
def HasCollarTiles (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (B : SplitBounds) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (m : ℕ) (shift : ℝ), heightScale m ≤ δ →
    (∀ x ∈ frontier (P.proxy : Set (E d)),
      0 ≤ P.height x - (Q.nodal m P.height x - shift) ∧
      P.height x - (Q.nodal m P.height x - shift) ≤ δ) →
    Nonempty (CollarTiles P Q B m (fun x => Q.nodal m P.height x - shift))

theorem HasCollarTiles.split (h : HasCollarTiles P Q B) (hd : 2 ≤ d) :
    HasSplitPrisms P Q (B.withCore Q) := by
  obtain ⟨L,hL⟩ := Q.uniform_shifted_lipschitz hd (P.proxySmooth 2)
    P.height P.heightLipschitz
  obtain ⟨δ,hδ,build⟩ := h
  refine ⟨min δ (P.lower/2),lt_min hδ (half_pos P.lower_pos),?_⟩
  intro m shift hm hg
  obtain ⟨W⟩ := build m shift (hm.trans (min_le_left _ _))
    (fun p hp => ⟨(hg p hp).1,(hg p hp).2.trans (min_le_left _ _)⟩)
  exact W.split (L := L) ⟨hL m shift,fun p hp =>
    ⟨(hg p hp).1,(hg p hp).2.trans (min_le_right _ _)⟩⟩ (by omega)

theorem HasCollarTiles.fitted (h : HasCollarTiles P Q B) (hd : 2 ≤ d) :
    ∃ B₀ : PrismBounds, FitsNodalPrisms P Q B₀ :=
  (h.split hd).fitted hd

end RitzPk.Completion.Public
