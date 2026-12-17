import RitzPk.TileV5Cut
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace RitzPk.CornerV5.Placing
open Finset RitzMain.Geometry.Collar
open scoped Classical Topology
variable {m : ℕ}
local notation "D" => Fin (m+2)
local notation "V" => EuclideanSpace ℝ D
local notation "J" => Option (Option (Fin (m+1)))

open RitzMain.Analysis.Sobolev RitzMain.Geometry MeasureTheory Filter
variable {ε : ℝ}

local notation "C" => _root_.Geometry.SimplicialComplex ℝ V
variable {r : ℝ} {K L : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (m+2)))}

theorem outside_trace (m : ℕ) : Trace (outside m) 1 := by
  constructor
  · have h : Legal (corners m) (order m) {none} := by
      intro w hw hn i hi
      cases i with
      | some i => exact hn _ (by simp)
      | none =>
        have h (i : bits m) : w (some i) = 0 := hi (some i) (ord_lt i)
        have ht := hw.1
        simp [Fintype.sum_option,h] at ht
        exact ht.ge
    rw [one_smul]
    letI : DecidableEq (E (m+2)) := fun _ _ => Classical.propDecidable _
    exact face_node (h.mem (singleton_nonempty none)) (mem_image.mpr ⟨none,by simp,rfl⟩)
  intro x hx ht
  obtain ⟨i,rfl⟩ := net_nodes _ _ hx
  cases i with
  | none => exact Or.inl (one_smul ℝ _).symm
  | some i => exact Or.inr (low_bit i.property ht)

theorem unit_cross (B : Block m) :
    ∀ s ∈ B.complex.faces, ∀ t ∈ (outside m).faces,
      convexHull ℝ (s : Set V) ∩ convexHull ℝ (t : Set V) =
        convexHull ℝ ((s : Set V) ∩ (t : Set V)) :=
  match_ends zero_lt_one B.trace (outside_trace m)
    (fun z h => (show z ∈ roof m 1 by rwa [← B.cover]).2)
    (fun z h => (show z ∈ cut m by rwa [← outside_space]).2)

def unit (B : Block m) := compatibleUnionComplex B.complex (outside m) (unit_cross B)

theorem unit_space (B : Block m) : (unit B).space = cube m 1 := by
  rw [unit,compatibleUnionComplex_space,B.cover,outside_space]
  ext x
  constructor
  · rintro (⟨hp,ht⟩|h)
    · exact fun i => ⟨hp i,(single_le_sum (f:=fun j => x j)
        (fun j _ => hp j) (mem_univ i)).trans ht⟩
    exact h.1
  intro hx
  rcases le_total (height x) 1 with h|h
  · exact Or.inl ⟨fun i => (hx i).1,h⟩
  exact Or.inr ⟨hx,h⟩

theorem unit_finite (B : Block m) : (unit B).faces.Finite :=
  B.finite_faces.union (finite _ _)

theorem cube_inside {x : V} (hx : x ∈ box (m+2)) : x ∈ interior (cube m 1) :=
  interior_maximal (show (box (m+2) : Set V) ⊆ cube m 1 from
    fun _ h i => ⟨(h i).1.le,(h i).2.le⟩) (box (m+2)).isOpen hx

theorem inside_cube {x : V} (hx : x ∈ interior (cube m 1)) : x ∈ box (m+2) := by
  have h (z : V) : ∃ t : ℝ, 0 < t ∧ x + t • z ∈ cube m 1 := by
    have hc : Continuous (fun t : ℝ => x + t • z) := by fun_prop
    have h0 : x + (0:ℝ) • z ∈ interior (cube m 1) := by simpa
    exact (Filter.Eventually.and self_mem_nhdsWithin (hc.continuousWithinAt.eventually
      (mem_interior_iff_mem_nhds.mp h0)) : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioi 0 ∧
        x + t • z ∈ cube m 1).exists
  intro i
  obtain ⟨s,hs,h1⟩ := h (axis 1 i)
  obtain ⟨t,ht,h2⟩ := h (axis (-1) i)
  have ha := (h1 i).2
  have hb := (h2 i).1
  simp [axis] at ha hb
  constructor <;> linarith

theorem box_closure (m : ℕ) : closure (box (m+2) : Set (E (m+2))) = cube m 1 := by
  have h : (box (m+2) : Set (E (m+2))) = interior (cube m 1) :=
    Set.Subset.antisymm (fun _ => cube_inside) (fun _ => inside_cube)
  have hc : IsClosed (cube m 1) := by
    simp only [cube,Set.setOf_forall,Set.setOf_and]
    exact isClosed_iInter fun i => (isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le (by fun_prop) continuous_const)
  rw [h,(convex_cube m 1).closure_interior_eq_closure_of_nonempty_interior
    ⟨_,cube_inside (center_inside _)⟩,hc.closure_eq]

def boxed (K : C) (hf : K.faces.Finite) (hc : K.space = cube m 1) :
    BoundaryFittedMesh (box (m+2)) := by
  have h : (box (m+2) : Set V) = interior (cube m 1) :=
    Set.Subset.antisymm (fun _ => cube_inside) (fun _ => inside_cube)
  exact fit (by rw [h]; exact (convex_cube m 1).interior) K hf
    (hc.trans (box_closure m).symm) (by rw [box_closure,h])

end RitzPk.CornerV5.Placing
