import RitzPk.Completion.Geometry.ConnectedExhaustion

/-!
# Literal finite labels for actual selected components

A finite open partition is input ambient geometry.  Every selected
component is constructed inside its labelled ambient part.  Their actual
union is again the interior of a finite union of original whole cells.
No higher-topology or boundary-rate assertion is made.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry
open RitzMain.Geometry
open RitzMain.Analysis.Sobolev RitzMain.Geometry.OrderedRefinement Set Metric Filter
open scoped Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Degree-free ambient input, kept separate from the public record so
the constructed producer does not import its own consumer. -/
structure ConnectedOpenPartition (Ω : TopologicalSpace.Opens (E d)) where
  count : ℕ
  positive : 0 < count
  component : Fin count → TopologicalSpace.Opens (E d)
  connected : ∀ i, IsConnected (component i : Set (E d))
  disjoint : Pairwise (fun i j =>
    Disjoint (component i : Set (E d)) (component j : Set (E d)))
  union_eq : (⋃ i, (component i : Set (E d))) = (Ω : Set (E d))

namespace ConnectedOpenPartition
variable (P : ConnectedOpenPartition Ω)

theorem component_subset (i : Fin P.count) :
    (P.component i : Set (E d)) ⊆ (Ω : Set (E d)) := by
  rw [← P.union_eq]
  exact subset_iUnion (fun j => (P.component j : Set (E d))) i

include P in
theorem nonempty : (Ω : Set (E d)).Nonempty :=
  (P.connected ⟨0,P.positive⟩).nonempty.mono (P.component_subset _)

/-- A connected set cannot cross the disjoint open ambient labels. -/
theorem preconnected_subset_part {C : Set (E d)} (hC : IsPreconnected C)
    (hCΩ : C ⊆ (Ω : Set (E d))) (i : Fin P.count)
    (hmeet : (C ∩ (P.component i : Set (E d))).Nonempty) :
    C ⊆ (P.component i : Set (E d)) := by
  let V : Set (E d) := ⋃ j : {j : Fin P.count // j ≠ i},
    (P.component j.val : Set (E d))
  have hV : IsOpen V := isOpen_iUnion (fun j => (P.component j.val).isOpen)
  have hdis : Disjoint (P.component i : Set (E d)) V := by
    apply Set.disjoint_left.mpr
    intro x hxi hxV
    obtain ⟨j,hxj⟩ := mem_iUnion.mp hxV
    exact Set.disjoint_left.mp (P.disjoint (Ne.symm j.property)) hxi hxj
  have hcover : C ⊆ (P.component i : Set (E d)) ∪ V := by
    intro x hx
    have hxΩ := hCΩ hx
    rw [← P.union_eq] at hxΩ
    obtain ⟨j,hxj⟩ := mem_iUnion.mp hxΩ
    by_cases hij : j=i
    · exact Or.inl (hij ▸ hxj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j,hij⟩,hxj⟩)
  exact hC.subset_left_of_subset_union (P.component i).isOpen hV hdis hcover hmeet

theorem selected_component_subset (D : TopologicalSpace.Opens (E d))
    (hDΩ : (D : Set (E d)) ⊆ (Ω : Set (E d)))
    (i : Fin P.count) {p : E d} (hpD : p ∈ (D : Set (E d)))
    (hp : p ∈ (P.component i : Set (E d))) :
    (openComponent D p : Set (E d)) ⊆ (P.component i : Set (E d)) :=
  P.preconnected_subset_part isPreconnected_connectedComponentIn
    ((openComponent_subset D p).trans hDΩ) i
    ⟨p,mem_connectedComponentIn hpD,hp⟩

/-- Each ambient label is exhausted by its selected component of the
same original stage.  Intersections with ambient parts are used only to
prove this statement, never as unmeshed computational domains. -/
theorem selected_component_exhausts
    (D : ℕ → TopologicalSpace.Opens (E d))
    (hmono : Monotone (fun n => (D n : Set (E d))))
    (hex : ∀ K : Set (E d), IsCompact K → K ⊆ (Ω : Set (E d)) →
      ∀ᶠ n in atTop, K ⊆ (D n : Set (E d)))
    (i : Fin P.count) (p : E d)
    (hpD : ∀ n, p ∈ (D n : Set (E d)))
    (hp : p ∈ (P.component i : Set (E d)))
    (K : Set (E d)) (hK : IsCompact K) (hKP : K ⊆ (P.component i : Set (E d))) :
    ∀ᶠ n in atTop, K ⊆ (openComponent (D n) p : Set (E d)) := by
  let D' : ℕ → TopologicalSpace.Opens (E d) := fun n =>
    ⟨(D n : Set (E d)) ∩ (P.component i : Set (E d)),
      (D n).isOpen.inter (P.component i).isOpen⟩
  have hmono' : Monotone (fun n => (D' n : Set (E d))) := by
    intro n m hnm x hx
    exact ⟨hmono hnm hx.1,hx.2⟩
  have hex' : ∀ A : Set (E d), IsCompact A → A ⊆ (P.component i : Set (E d)) →
      ∀ᶠ n in atTop, A ⊆ (D' n : Set (E d)) := by
    intro A hA hAP
    filter_upwards [hex A hA (hAP.trans (P.component_subset i))] with n hn
    exact fun x hx => ⟨hn hx,hAP hx⟩
  have h := openComponent_exhausts (P.connected i) D'
    (fun _ _ hx => hx.2) hmono' hex' p (fun n => ⟨hpD n,hp⟩) K hK hKP
  filter_upwards [h] with n hn
  exact hn.trans (openComponent_mono p (fun _ hx => hx.1))

end ConnectedOpenPartition

variable {I L : Type*} [Fintype I] [Fintype L]
variable (b : I → AffineBasis (Fin (d+1)) ℝ (E d)) (p : L → E d)

def labelledConnectedCellBases
    (i : Σ l : L, connectedCellIndex b (p l)) : AffineBasis (Fin (d+1)) ℝ (E d) :=
  b i.2.val

def labelledConnectedCellDomain : TopologicalSpace.Opens (E d) :=
  basisUnionOpen (labelledConnectedCellBases b p)

theorem labelledConnectedCellDomain_eq :
    (labelledConnectedCellDomain b p : Set (E d)) =
      ⋃ l, (openComponent (basisUnionOpen b) (p l) : Set (E d)) := by
  have hsub : basisUnion (labelledConnectedCellBases b p) ⊆ basisUnion b := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i.2.val,hi⟩
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (interior_subset hx)
    apply mem_iUnion.mpr ⟨i.1,?_⟩
    apply openComponent_closure_inter (basisUnionOpen b) (p i.1)
    exact ⟨connectedCellHull_subset_closure b (p i.1) i.2 hi,interior_mono hsub hx⟩
  · intro x hx
    obtain ⟨l,hl⟩ := mem_iUnion.mp hx
    rw [← connectedCell_domain_eq b (p l)] at hl
    apply interior_mono _ hl
    intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨⟨l,i⟩,hi⟩

theorem labelledConnectedCellDomain_closure :
    closure (labelledConnectedCellDomain b p : Set (E d)) =
      basisUnion (labelledConnectedCellBases b p) := basisUnion_regular _

variable (hc : ∀ i j, basisHull b i ∩ basisHull b j =
  convexHull ℝ (range (b i) ∩ range (b j)))

def labelledConnectedCellMesh : BoundaryFittedMesh (labelledConnectedCellDomain b p) :=
  basisUnionMesh (labelledConnectedCellBases b p) (fun i j => hc i.2.val j.2.val)

theorem labelledConnectedCellMesh_bounds (a B κ : ℝ)
    (hb : ∀ i, a ≤ diam (basisHull b i) ∧ diam (basisHull b i) ≤ B ∧
      0 < physicalInradius (basisHull b i) ∧
      diam (basisHull b i)/physicalInradius (basisHull b i) ≤ κ) :
    (∀ s : simplicialTopCells (labelledConnectedCellMesh b p hc).complex,
      a ≤ diam (simplicialTopCellHull _ s) ∧
      diam (simplicialTopCellHull _ s) ≤ B) ∧
      (labelledConnectedCellMesh b p hc).ShapeBound κ := by
  have hcell (s : simplicialTopCells (labelledConnectedCellMesh b p hc).complex) :
      ∃ i : I, simplicialTopCellHull _ s=basisHull b i := by
    obtain ⟨i,rfl⟩ := basisTopIndex_surj (labelledConnectedCellBases b p)
      (fun i j => hc i.2.val j.2.val) s
    exact ⟨i.2.val,basisTopIndex_hull _ _ i⟩
  constructor
  · intro s
    obtain ⟨i,hi⟩ := hcell s
    rw [hi]
    exact ⟨(hb i).1,(hb i).2.1⟩
  · intro s
    obtain ⟨i,hi⟩ := hcell s
    rw [hi]
    exact (hb i).2.2

end RitzPk.Completion.Geometry
