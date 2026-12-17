import RitzPk.Completion.Geometry.TransitionLayers
import RitzPk.Completion.Geometry.OrderedGridParents
import RitzMain.Geometry.SimplexBoundaryComplex
import RitzMain.Geometry.FaceClosedPolytopalCover

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Transition
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar Set
open scoped Classical

variable {d k l a b : ℕ}

abbrev Mesh (d : ℕ) := _root_.Geometry.SimplicialComplex ℝ (Point d)
abbrev Order (d : ℕ) := Equiv.Perm (Fin d)
abbrev Cell (d : ℕ) := Set (Point d)

theorem count_pos (k : ℕ) : 0 < (2^k : ℕ) := by positivity

def standard (d k : ℕ) : Mesh d := cubeGridReferenceComplex (2^k) (count_pos k)
def basis (v : Addr d k) (σ : Order d) := gridCellBasis (2^k) (count_pos k) v σ
def cell (v : Addr d k) (σ : Order d) : Cell d := convexHull ℝ (range (basis v σ))

theorem standard_mem (s : Finset (Point d)) :
    s ∈ (standard d k).faces ↔
      s.Nonempty ∧ ∃ (v : Addr d k) (σ : Order d), (s : Cell d) ⊆ range (basis v σ) :=
  cubeGridReferenceComplex_mem_faces _ _ s

theorem mem_box {x : Point d} {v : Addr d k} :
    x ∈ box v ↔ localGridCoordinates v x ∈ unitCube d := by
  change (∀ i, (v i : ℝ) ≤ scale k * x i ∧ scale k * x i ≤ (v i : ℝ) + 1) ↔
    ∀ i, 0 ≤ scale k * x i - (v i : ℝ) ∧ scale k * x i - (v i : ℝ) ≤ 1
  exact forall_congr' fun i => by constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

theorem mem_cell {x : Point d} {v : Addr d k} {σ : Order d} :
    x ∈ cell v σ ↔ localGridCoordinates v x ∈ orderedUnitSimplex σ :=
  mem_gridCell_iff_localOrdered _ _ v σ x

theorem cell_subset (v : Addr d k) (σ : Order d) : cell v σ ⊆ box v :=
  fun _ hx => mem_box.mpr (mem_cell.mp hx).1

theorem cell_cover {v : Addr d k} {x : Point d} (hx : x ∈ box v) :
    ∃ σ : Order d, x ∈ cell v σ :=
  ⟨antitonePermutation (localGridCoordinates v x),mem_cell.mpr ⟨mem_box.mp hx,antitone_comp_antitonePermutation (localGridCoordinates v x)⟩⟩

theorem cell_nonempty (v : Addr d k) (σ : Order d) : (cell v σ).Nonempty :=
  ⟨basis v σ 0,subset_convexHull ℝ _ (mem_range_self _)⟩

theorem cell_poly (v : Addr d k) (σ : Order d) :
    ∃ V : Finset (Point d), convexHull ℝ (V : Cell d) = cell v σ :=
  ⟨basisCellVertices (basis v σ), by rw [coe_basisCellVertices] <;> rfl⟩

theorem cell_exposed (v w : Addr d k) (σ τ : Order d) :
    IsExposed ℝ (cell v σ) (cell v σ ∩ cell w τ) := by
  have hmeet : cell v σ ∩ cell w τ =
      convexHull ℝ (range (basis v σ) ∩ range (basis w τ)) :=
    gridBases_inter _ (count_pos k) (v,σ) (w,τ)
  let I := {i | basis v σ i ∈ range (basis w τ)}
  have hi : range (basis v σ) ∩ range (basis w τ) = basis v σ '' I := by
    ext x
    constructor
    · rintro ⟨⟨i,rfl⟩,hi⟩
      exact ⟨i,hi,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨mem_range_self i,hi⟩
  rw [hmeet,hi]
  exact simplex_vertex_face_isExposed _ _

/-- Stable sorting of the integer offsets gives one old chamber for
the entire simplex. Equal offsets retain the local ordering. -/
def chamber (v : Addr d k) (σ : Order d) : Order d :=
  (antitonePermutation (fun i => (v (σ i)).val)).trans σ

theorem chamber_contains (v : Addr d k) (σ : Order d) :
    cell v σ ⊆ orderedUnitSimplex (chamber v σ) := by
  intro x hx
  have hb := cell_subset v σ hx
  refine ⟨box_subset v hb,?_⟩
  let key := fun i => (v (σ i)).val
  let π := antitonePermutation key
  intro i j hij
  change x (σ (π j)) ≤ x (σ (π i))
  apply (mul_le_mul_iff_right₀ (scale_pos k)).mp
  have h : key (π j) ≤ key (π i) := antitone_comp_antitonePermutation key hij
  rcases lt_or_eq_of_le h with h | h
  · have hstep : (v (σ (π j)) : ℝ) + 1 ≤ v (σ (π i)) := by
      exact_mod_cast Nat.succ_le_of_lt h
    exact ((hb _).2.trans hstep).trans (hb _).1
  · have hp : π i ≤ π j := by
      rcases lt_or_eq_of_le hij with hh | rfl
      · exact (antitonePermutation_tie key i j hh h.symm).le
      · exact le_rfl
    have hs : (v (σ (π j)) : ℝ) = v (σ (π i)) := by exact_mod_cast h
    have ht := (mem_cell.mp hx).2 hp
    change scale k * x (σ (π j)) - (v (σ (π j)) : ℝ) ≤
      scale k * x (σ (π i)) - (v (σ (π i)) : ℝ) at ht
    linarith only [hs,ht]

/-- A once-finer cell is subordinate to an actual whole coarser
simplex, using the stable integer-remainder parent. -/
theorem one_step (v : Addr d (k+1)) (σ : Order d) :
    ∃ (w : Addr d k) (τ : Order d), cell v σ ⊆ cell w τ := by
  have h (n : ℕ) (hn : 0 < n) (he : n = 2^k * 2) (z : Fin d → Fin n) :
      ∃ (w : Addr d k) (τ : Order d),
        convexHull ℝ (range (gridCellBasis n hn z σ)) ⊆ cell w τ := by
    subst n
    exact ⟨_,_,OrderedGridParents.fine_cell_subset_coarse (count_pos k) (by decide : 0 < 2) z σ⟩
  exact h _ (count_pos (k+1)) (pow_succ 2 k) v

def tops (d a b k : ℕ) : Set (Cell d) :=
  {P | ∃ v : Addr d k, Leaf a b v ∧ ∃ σ : Order d, P = cell v σ}

def layer (d a b k : ℕ) := polytopalFaceClosure (tops d a b k)

theorem tops_poly (P : Cell d) (hP : P ∈ tops d a b k) :
    ∃ V : Finset (Point d), convexHull ℝ (V : Cell d) = P := by
  obtain ⟨v,_,σ,rfl⟩ := hP
  exact cell_poly v σ

theorem tops_meet (P : Cell d) (hP : P ∈ tops d a b k) (Q : Cell d) (hQ : Q ∈ tops d a b k) :
    IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q) := by
  obtain ⟨v,_,σ,rfl⟩ := hP
  obtain ⟨w,_,τ,rfl⟩ := hQ
  exact ⟨cell_exposed v w σ τ, by rw [inter_comm]; exact cell_exposed w v τ σ⟩

theorem layer_finite : (layer d a b k).Finite := by
  refine finite_polytopalFaceClosure ?_ tops_poly
  apply (finite_range (fun q : Addr d k × Order d => cell q.1 q.2)).subset
  rintro P ⟨v,_,σ,rfl⟩
  exact ⟨(v,σ),rfl⟩

theorem layer_poly (P : Cell d) (hP : P ∈ layer d a b k) :
    ∃ V : Finset (Point d), convexHull ℝ (V : Cell d) = P :=
  polytopalFaceClosure_finite_vertex_hull tops_poly hP

theorem layer_meet (P : Cell d) (hP : P ∈ layer d a b k) (Q : Cell d) (hQ : Q ∈ layer d a b k) :
    IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q) :=
  polytopalFaceClosure_inter_isExposed tops_poly tops_meet hP hQ

theorem layer_closed (P : Cell d) (hP : P ∈ layer d a b k) (F : Cell d)
    (hF : IsExposed ℝ P F) (hne : F.Nonempty) : F ∈ layer d a b k :=
  polytopalFaceClosure_closed_under_subfaces tops_poly hP hF hne

theorem in_layer {x : Point d} :
    x ∈ ⋃₀ layer d a b k ↔ ∃ v : Addr d k, Leaf a b v ∧ x ∈ box v := by
  rw [layer,sUnion_polytopalFaceClosure]
  constructor
  · rintro ⟨_,⟨v,hv,σ,rfl⟩,hx⟩
    exact ⟨v,hv,cell_subset v σ hx⟩
  · rintro ⟨v,hv,hx⟩
    obtain ⟨σ,hσ⟩ := cell_cover hx
    exact ⟨_,⟨v,hv,σ,rfl⟩,hσ⟩

/-- A region covered by same-grid boxes cuts a layer in whole exposed
faces. This includes vertex-only contacts. -/
theorem layer_cut {x : Point d} (hx : x ∈ ⋃₀ layer d a b k)
    {u : Addr d k} (hu : x ∈ box u) :
    ∃ P ∈ layer d a b k, P ⊆ box u ∧ x ∈ P := by
  obtain ⟨v,hv,hxv⟩ := in_layer.mp hx
  obtain ⟨σ,hσ⟩ := cell_cover hxv
  obtain ⟨τ,hτ⟩ := cell_cover hu
  exact ⟨cell v σ ∩ cell u τ, ⟨⟨x,hσ,hτ⟩,_,⟨v,hv,σ,rfl⟩,cell_exposed v u σ τ⟩,
    inter_subset_right.trans (cell_subset u τ),hσ,hτ⟩

end RitzPk.Completion.Geometry.Transition
