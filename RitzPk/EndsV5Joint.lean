import RitzPk.TileV5Limit
import RitzPk.TileV5Main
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

theorem free_vertices (hm : 0 < m) (he : 0 < ε) (x : V) :
    x ∈ (layer m ε).vertices ∧ (∀ i, 0 < x i) ↔ x = top m ∨ x = bot m := by
  constructor
  · rintro ⟨hx,hp⟩
    obtain ⟨i,rfl⟩ := net_nodes _ _ hx
    rcases (walls hm ε i).mp hp with rfl|rfl
    · exact Or.inl rfl
    exact Or.inr rfl
  rintro (rfl|rfl)
  · have h : (1:ℝ) • top m ∈ (layer m ε).vertices := (layer_trace m he true).center
    exact ⟨by simpa only [one_smul] using h,top_positive m⟩
  exact ⟨(layer_trace m he false).center, fun i => mul_pos
    (by norm_num : (0:ℝ)<1/16) (top_positive m i)⟩

theorem appendix_A3 (hm : 0 < m) (he : 0 < ε) (hu : ε < 11/32) :
    let K := (mesh m he hu.le).complex
    K.space = band m ∧
    (∀ x : V, x ∈ K.vertices ∧ (∀ i, 0 < x i) ↔ x = top m ∨ x = bot m) ∧
    (∀ s : Finset V, (∀ x ∈ s, height x = 1/16) →
      (s ∈ K.faces ↔ ∃ t ∈ K.faces, (∀ x ∈ t, height x = 1) ∧ s = t.image (shrink m))) ∧
    ∃ p : simplicialTopCells K, simplicialTopCellHull K p = thin m ε ∧
      ∀ s : simplicialTopCells K, s ≠ p →
        ∃ u : Finset (Nodes m), u.card = m+2+1 ∧ u.image (loc ε) = s.val ∧
          AffineIndependent ℝ (fun i : u => loc 0 (i.val : Nodes m)) ∧
          ∀ i ∈ u, Continuous (fun t : ℝ => loc t i) :=
  ⟨layer_space m he.le hu.le,free_vertices hm he,fun _ => homothetic he hu.le,
    needle m he hu.le,needle_hull m he hu.le,other_limit he hu⟩

end RitzPk.CornerV5.Placing
