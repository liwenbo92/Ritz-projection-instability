import RitzPk.TileV5Host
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

open RitzMain.Analysis.ScaleSelection
open scoped Pointwise
variable {a b κ : ℝ}

def path (m : ℕ) (r : ℝ) (i : ℕ) := r • mark m i

theorem path_start (m : ℕ) (r : ℝ) : path m r 0 = r • top m := by simp [path,mark]
theorem path_inj (m : ℕ) (hr : 0 < r) : Function.Injective (path m r) := by
  intro i j h
  have h' := congrArg height (smul_right_injective _ hr.ne' h : mark m i = mark m j)
  rw [mark_height,mark_height] at h'
  exact (pow_right_strictAnti₀ (by norm_num : (0:ℝ)<1/16) (by norm_num)).injective h'

theorem path_inside (m : ℕ) (hr : 0 < r) (hl : r ≤ 1) (i : ℕ) : path m r i ∈ box (m+2) :=
  box_scale hr hl _ (mark_inside _ _)

theorem path_cell (hm : 0 < m) {n : ℕ} {he : 0 < ε} {hu : ε ≤ 11/32}
    {M : BoundaryFittedMesh (box (m+2))} (hh : Hosts (unit (stack m he hu n)) M.complex r)
    (hr : 0 < r) (hl : r ≤ 1) (i : ℕ) (hi : i ≤ n) :
    ∃ t : simplicialTopCells M.complex, path m r i ∈ t.val := by
  have hx := ((marks hm he hu n _).mpr ⟨i,hi,rfl⟩).1
  have hv : path m r i ∈ M.complex.vertices := by
    have h := hh.embed {mark m i} (Or.inl hx)
    rw [image_singleton] at h
    exact h
  obtain ⟨s,hs⟩ := Set.mem_iUnion.mp
    (simplicialTopCellHull_cover _ _ M.finite_faces M.carrier_eq (path_inside m hr hl i))
  exact ⟨s,(M.complex.vertex_mem_convexHull_iff hv s.property.1).mp hs⟩

theorem below (m : ℕ) {i : ℕ} (hi : 1 ≤ i) : height (mark m i) ≤ 1/16 := by
  rw [mark_height]
  simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num) hi

theorem tail_star {n : ℕ} {he : 0 < ε} {hu : ε ≤ 11/32}
    {M : BoundaryFittedMesh (box (m+2))} (hh : Hosts (unit (stack m he hu n)) M.complex r)
    (hr : 0 < r) (s : simplicialTopCells M.complex) {i : ℕ} (hi : 1 ≤ i) (hx : path m r i ∈ s.val) :
    interior (simplicialTopCellHull M.complex s) ⊆ r • (cavity m : Set V) := by
  obtain ⟨u,hu',heq⟩ := hh.lift _ s.property.1 _ (mark_inside m i) hx
  change r • mark m i ∈ s.val at hx
  rw [heq] at hx
  obtain ⟨z,hz,heqz⟩ := mem_image.mp hx
  have hz' := smul_right_injective _ hr.ne' heqz
  subst z

  have hf : u ∈ (stack m he hu n).complex.faces := by
    rcases hu' with h|h
    · exact h
    have ho : mark m i ∈ (outside m).space :=
      _root_.Geometry.SimplicialComplex.mem_space_iff.mpr
        ⟨u,h,subset_convexHull ℝ _ hz⟩
    rw [outside_space] at ho
    linarith [ho.2,below m hi]
  have hsub : convexHull ℝ (u : Set V) ⊆ roof m 1 := by
    rw [← (stack m he hu n).cover]
    exact fun _ h => _root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨u,hf,h⟩
  change interior (convexHull ℝ (s.val : Set V)) ⊆ r • interior (roof m 1)
  rw [heq,coe_image,← interior_smul₀ hr.ne']
  change interior (convexHull ℝ (dilate (m+2) r '' (u : Set V))) ⊆ _
  rw [← (dilate (m+2) r).image_convexHull]
  exact interior_mono (Set.image_mono hsub)

theorem mark_not_zone (m : ℕ) {i : ℕ} (hi : 1 ≤ i) : mark m i ∉ zone m := by
  intro h
  have hc : Continuous (fun t : ℝ => mark m i - t • top m) := by fun_prop
  have h0 : mark m i - (0:ℝ) • top m ∈ interior (band m) := by simpa [zone] using h
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, mark m i - t • top m ∈ band m :=
    hc.continuousWithinAt.eventually (mem_interior_iff_mem_nhds.mp h0)
  obtain ⟨t,ht,hp⟩ := (hh.and self_mem_nhdsWithin).exists
  have h1 := ht.2.1
  rw [show height (mark m i - t • top m) = height (mark m i) - t*height (top m) by
    simp [height,sum_sub_distrib,mul_sum],top_height] at h1
  linarith [below m hi,show 0 < t from hp]

end RitzPk.CornerV5.Placing
