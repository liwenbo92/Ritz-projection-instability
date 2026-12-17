import RitzPk.Completion.HighDim.PacketFrameRegularity
import Mathlib.Topology.Neighborhoods

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim.SourceRelative
open Set
open scoped Classical

variable {X : Type*} [TopologicalSpace X]

/-- A closed hole strictly contained in an open carrier has no hidden
extra boundary contribution to the closure of the remaining carrier. -/
theorem closure_sdiff_closed_inside {U C : Set X} (hU : IsOpen U) (hC : IsClosed C)
    (hCU : C ⊆ U) : closure (U \ C)=closure U \ interior C := by
  apply Subset.antisymm
  · intro x hx
    refine ⟨closure_mono (show U \ C ⊆ U from fun _ hy => hy.1) hx,?_⟩
    have hc : x ∈ closure Cᶜ :=
      closure_mono (show U \ C ⊆ Cᶜ from fun _ hy => hy.2) hx
    simpa only [closure_compl, Set.mem_compl_iff] using hc
  · rintro x ⟨hxU,hxC⟩
    have hc : x ∈ closure Cᶜ := by simpa only [closure_compl, Set.mem_compl_iff] using hxC
    change x ∈ closure (U ∩ Cᶜ)
    by_cases hx : x ∈ C
    · exact hU.inter_closure ⟨hCU hx,hc⟩
    · have h := hC.isOpen_compl.inter_closure ⟨hx,hxU⟩
      simpa only [inter_comm] using h

/-- Finite closed disjoint components cannot create new interior at a
contact: there are no such contacts. The proof isolates the chosen closed
component by the open complement of the finite union of the others. -/
theorem interior_iUnion_disjoint_closed {ι : Type*} [Fintype ι]
    (C : ι → Set X) (hC : ∀ i, IsClosed (C i))
    (hdis : Pairwise (fun i j => Disjoint (C i) (C j))) :
    interior (⋃ i, C i)=⋃ i, interior (C i) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i,hxi⟩ := mem_iUnion.mp (interior_subset hx)
    let D : Set X := ⋃ j : {j : ι // j ≠ i}, C j.val
    have hDclosed : IsClosed D := isClosed_iUnion_of_finite (fun j => hC j.val)
    have hxD : x ∉ D := by
      intro hd
      obtain ⟨j,hj⟩ := mem_iUnion.mp hd
      exact Set.disjoint_left.mp (hdis j.property) hj hxi
    have hsub : interior (⋃ j, C j) ∩ Dᶜ ⊆ C i := by
      rintro y ⟨hy,hyD⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp (interior_subset hy)
      by_cases hji : j=i
      · simpa only [hji] using hj
      · exact (hyD (mem_iUnion.mpr ⟨⟨j,hji⟩,hj⟩)).elim
    exact mem_iUnion.mpr ⟨i,
      interior_maximal hsub (isOpen_interior.inter hDclosed.isOpen_compl) ⟨hx,hxD⟩⟩
  · intro x hx
    obtain ⟨i,hx⟩ := mem_iUnion.mp hx
    exact interior_mono (subset_iUnion C i) hx

end RitzPk.Completion.HighDim.SourceRelative

namespace RitzPk.PacketPacking
open Set RitzMain.Analysis.Sobolev
open RitzPk.Completion.HighDim.SourceRelative
open scoped Classical

variable {p M : ℕ} (hp : 0 < p) (hlarge : 100*100^p < M)

theorem closedChildProduct_isClosed (i : Fin (childCount p M)) :
    IsClosed (closedChildProduct hp hlarge i) :=
  (childProduct hp hlarge i).isClosedMap _ isClosed_closure

theorem closedChildProduct_inside (i : Fin (childCount p M)) :
    closedChildProduct hp hlarge i ⊆ rootOpen p M := by
  intro x hx
  rw [closedChildProduct_eq_image] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  exact childInterior_physical hp hlarge i hy

theorem closedChildProduct_disjoint :
    Pairwise (fun i j : Fin (childCount p M) =>
      Disjoint (closedChildProduct hp hlarge i) (closedChildProduct hp hlarge j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  rw [closedChildProduct_eq_image] at hxi hxj
  obtain ⟨y,hy,rfl⟩ := hxi
  obtain ⟨z,hz,he⟩ := hxj
  have hzy : z=y := (coordHomeomorph p).injective he
  exact Set.disjoint_left.mp (childDisjoint_physical hp hlarge hij) hy (hzy ▸ hz)

theorem closedChildProduct_interior (i : Fin (childCount p M)) :
    interior (closedChildProduct hp hlarge i)=childProduct hp hlarge i '' rootOpen p M := by
  rw [closedChildProduct,← (childProduct hp hlarge i).image_interior,rootOpen_regularOpen]

theorem openChildProduct_subset_closed (i : Fin (childCount p M)) :
    childProduct hp hlarge i '' rootOpen p M ⊆ closedChildProduct hp hlarge i :=
  Set.image_mono subset_closure

theorem packetFrameProduct_isOpen : IsOpen (packetFrameProduct hp hlarge) := by
  apply (rootOpen_isOpen p M).sdiff
  exact isClosed_iUnion_of_finite (closedChildProduct_isClosed hp hlarge)

/-- Exact closed frame: only the interiors of the true children are
removed. All root and child contact faces remain in this carrier. -/
theorem closure_packetFrameProduct :
    closure (packetFrameProduct hp hlarge)=closure (rootOpen p M) \
      ⋃ i : Fin (childCount p M), childProduct hp hlarge i '' rootOpen p M := by
  have hclosed : IsClosed (⋃ i : Fin (childCount p M), closedChildProduct hp hlarge i) :=
    isClosed_iUnion_of_finite (closedChildProduct_isClosed hp hlarge)
  have hinside : (⋃ i : Fin (childCount p M), closedChildProduct hp hlarge i) ⊆ rootOpen p M := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact closedChildProduct_inside hp hlarge i hi
  rw [packetFrameProduct,closure_sdiff_closed_inside (rootOpen_isOpen p M) hclosed hinside,
    interior_iUnion_disjoint_closed (closedChildProduct hp hlarge)
      (closedChildProduct_isClosed hp hlarge) (closedChildProduct_disjoint hp hlarge)]
  simp only [closedChildProduct_interior]

theorem mem_childProduct_frontier_iff (i : Fin (childCount p M)) (x : Ambient p) :
    x ∈ childProduct hp hlarge i '' frontier (rootOpen p M) ↔
      x ∈ closedChildProduct hp hlarge i ∧ x ∉ childProduct hp hlarge i '' rootOpen p M := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [(rootOpen_isOpen p M).frontier_eq] at hy
    refine ⟨⟨y,hy.1,rfl⟩,?_⟩
    rintro ⟨z,hz,he⟩
    exact hy.2 ((childProduct hp hlarge i).injective he ▸ hz)
  · rintro ⟨⟨y,hy,rfl⟩,hout⟩
    refine ⟨y,?_,rfl⟩
    rw [(rootOpen_isOpen p M).frontier_eq]
    exact ⟨hy,fun hyopen => hout ⟨y,hyopen,rfl⟩⟩

/-- The entire frame frontier, with true notched child boundaries rather
than child envelopes. This identity includes all lower-dimensional edges. -/
theorem frontier_packetFrameProduct :
    frontier (packetFrameProduct hp hlarge)=frontier (rootOpen p M) ∪
      ⋃ i : Fin (childCount p M), childProduct hp hlarge i '' frontier (rootOpen p M) := by
  rw [(packetFrameProduct_isOpen hp hlarge).frontier_eq,closure_packetFrameProduct]
  ext x
  constructor
  · rintro ⟨⟨hxroot,hxopen⟩,hxframe⟩
    by_cases hx : x ∈ rootOpen p M
    · have hchildren : x ∈ ⋃ i : Fin (childCount p M), closedChildProduct hp hlarge i := by
        by_contra h
        exact hxframe ⟨hx,h⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hchildren
      exact Or.inr (mem_iUnion.mpr ⟨i,(mem_childProduct_frontier_iff hp hlarge i x).mpr
        ⟨hi,fun h => hxopen (mem_iUnion.mpr ⟨i,h⟩)⟩⟩)
    · left
      rw [(rootOpen_isOpen p M).frontier_eq]
      exact ⟨hxroot,hx⟩
  · rintro (hx|hx)
    · rw [(rootOpen_isOpen p M).frontier_eq] at hx
      refine ⟨⟨hx.1,?_⟩,fun h => hx.2 h.1⟩
      intro hchildren
      obtain ⟨i,hi⟩ := mem_iUnion.mp hchildren
      exact hx.2 (closedChildProduct_inside hp hlarge i
        (openChildProduct_subset_closed hp hlarge i hi))
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      obtain ⟨hiclosed,hinotopen⟩ := (mem_childProduct_frontier_iff hp hlarge i x).mp hi
      refine ⟨⟨subset_closure (closedChildProduct_inside hp hlarge i hiclosed),?_⟩,?_⟩
      · intro hchildren
        obtain ⟨j,hj⟩ := mem_iUnion.mp hchildren
        by_cases hji : j=i
        · subst j
          exact hinotopen hj
        · exact Set.disjoint_left.mp (closedChildProduct_disjoint hp hlarge hji)
            (openChildProduct_subset_closed hp hlarge j hj) hiclosed
      · intro hframe
        exact hframe.2 (mem_iUnion.mpr ⟨i,hiclosed⟩)

end RitzPk.PacketPacking
