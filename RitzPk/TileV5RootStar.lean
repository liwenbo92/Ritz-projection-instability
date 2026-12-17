import RitzPk.TileV5Star
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 240000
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

theorem root_faces {s : Finset V} (he : 0 < ε) (hu : ε ≤ 11/32) (n : ℕ) (hx : top m ∈ s) :
    s ∈ (unit (stack m he hu (n+1))).faces ↔
      s ∈ (layer m ε).faces ∨ s ∈ (outside m).faces := by
  change (s ∈ (innerBlock (stack m he hu n)).faces ∨ s ∈ (layer m ε).faces) ∨
    s ∈ (outside m).faces ↔ _
  have hn : s ∉ (innerBlock (stack m he hu n)).faces := by
    intro h
    have ht : top m ∈ (innerBlock (stack m he hu n)).space :=
      _root_.Geometry.SimplicialComplex.mem_space_iff.mpr
        ⟨s,h,subset_convexHull ℝ _ hx⟩
    rw [inner_cover] at ht
    linarith [ht.2,top_height m]
  simp [hn]

def spikeAt (p : V) (x : V) : ℝ := if x = p then 1 else 0

theorem hat_support (K : C) (p x : V) (hx : physicalNodalInterpolant K (spikeAt p) x ≠ 0) :
    ∃ t : simplicialTopCells K, x ∈ simplicialTopCellHull K t ∧ p ∈ t.val := by
  by_cases h : ∃ t : simplicialTopCells K, x ∈ simplicialTopCellHull K t
  · obtain ⟨t,ht⟩ := h
    refine ⟨t,ht,?_⟩
    by_contra hn
    rw [physicalNodalInterpolant_on_cell _ _ _ ht] at hx
    apply hx
    exact convexHull_min (fun z hz => show physicalCellNodalAffine K (spikeAt p) t z = 0 from
      (physicalCellNodalAffine_at_vertex _ _ _ hz).trans
        (if_neg (show z ≠ p by rintro rfl; exact hn hz)))
      ((convex_singleton (0:ℝ)).affine_preimage (physicalCellNodalAffine K (spikeAt p) t)) ht
  simp [physicalNodalInterpolant,h] at hx

theorem agree_scaled (K L : C) (hr : 0 < r) (p x : V)
    (s : simplicialTopCells K) (t : simplicialTopCells L)
    (he : t.val = s.val.image (fun z => r • z))
    (hx : x ∈ simplicialTopCellHull K s) :
    physicalNodalInterpolant L (spikeAt (r • p)) (r • x) =
      physicalNodalInterpolant K (spikeAt p) x := by
  have hy : r • x ∈ simplicialTopCellHull L t := by
    change r • x ∈ convexHull ℝ (t.val : Set V)
    rw [he,coe_image]
    change r • x ∈ convexHull ℝ (dilate (m+2) r '' (s.val : Set V))
    rw [← (dilate (m+2) r).image_convexHull]
    exact ⟨x,hx,rfl⟩
  rw [physicalNodalInterpolant_on_cell _ _ _ hy,physicalNodalInterpolant_on_cell _ _ _ hx]
  let a := (physicalCellNodalAffine L (spikeAt (r • p)) t).comp (dilate (m+2) r)
  have h : a = physicalCellNodalAffine K (spikeAt p) s := by
    have ha := (K.indep s.property.1)
    have hn : Nonempty ↥s.val := Finset.Nonempty.to_subtype
      (Finset.card_pos.mp (by rw [s.property.2]; omega))
    apply AffineMap.ext_on (s:=(s.val : Set V))
    · simpa using ha.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [s.property.2])
    intro z hz
    change physicalCellNodalAffine L (spikeAt (r • p)) t (r • z) = physicalCellNodalAffine K (spikeAt p) s z
    have h1 : r • z ∈ t.val := by rw [he]; exact mem_image_of_mem _ hz
    rw [physicalCellNodalAffine_at_vertex L _ t h1,physicalCellNodalAffine_at_vertex K _ s (show z ∈ s.val from hz)]
    simp only [spikeAt,(smul_right_injective V hr.ne').eq_iff]
  exact DFunLike.congr_fun h x

end RitzPk.CornerV5.Placing
