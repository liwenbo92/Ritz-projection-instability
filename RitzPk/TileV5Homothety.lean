import RitzPk.TileV5End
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

theorem homothetic (he : 0 < ε) (hu : ε ≤ 11/32) {s : Finset V}
    (hs : ∀ z ∈ s, height z = 1/16) :
    s ∈ (layer m ε).faces ↔ ∃ u ∈ (layer m ε).faces,
      (∀ z ∈ u, height z = 1) ∧ s = u.image (shrink m) := by
  let B := append (plug m) he hu
  have h := equal_ends (by norm_num : (0:ℝ)<1/16) (inner_trace B) (layer_trace m he false)
    (fun z h => (show z ∈ roof m (1/16) by rwa [← inner_cover B]).2)
    (fun z h => (show z ∈ band m by rwa [← layer_space m he.le hu]).2.1)
    (by
      intro z hz
      rw [inner_cover,layer_space m he.le hu]
      exact ⟨fun a => ⟨a.1,hz.ge,by linarith⟩,fun a => ⟨a.1,hz.le⟩⟩) hs
  have eq : (fun a b : V => Classical.propDecidable (a=b)) = (inferInstance : DecidableEq V) :=
    Subsingleton.elim _ _
  rw [← h,innerBlock,simplicialComplexAffineImage_mem_faces,eq]
  constructor
  · rintro ⟨u,hu',rfl⟩
    have hh : ∀ z ∈ u, height z = 1 := by
      intro z hz
      have ht := hs _ (mem_image_of_mem (shrink m) hz)
      change height ((1/16:ℝ) • z) = _ at ht
      rw [scale_height] at ht
      linarith
    refine ⟨u,?_,hh,rfl⟩
    rcases hu' with hin|hout
    · obtain ⟨x,hx⟩ := (innerBlock (plug m)).nonempty_of_mem_faces hin
      have ht : x ∈ (innerBlock (plug m)).space := (innerBlock _).subset_space hin hx
      rw [inner_cover] at ht
      linarith [ht.2,hh _ hx]
    exact hout
  rintro ⟨u,hu',_,rfl⟩
  exact ⟨u,Or.inr hu',rfl⟩

end RitzPk.CornerV5.Placing
