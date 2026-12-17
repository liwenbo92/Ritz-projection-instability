import RitzPk.TileV5Homothety
import Mathlib.Tactic
import RitzPk.PlaceV5Uniform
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

theorem other_limit (he : 0 < ε) (hu : ε < 11/32)
    (s : simplicialTopCells (mesh m he hu.le).complex) (hne : s ≠ needle m he hu.le) :
    ∃ u : Finset (Nodes m), u.card = m+2+1 ∧ u.image (loc ε) = s.val ∧
      AffineIndependent ℝ (fun i : u => loc 0 (i.val : Nodes m)) ∧
      ∀ i ∈ u, Continuous (fun t : ℝ => loc t i) := by
  obtain ⟨u,hs,heq⟩ := extract (v:=loc (m:=m) ε) (p:=priority) s.property.1
  have hc := (image_count hs).symm.trans ((congrArg Finset.card heq).trans s.property.2)
  have eq : (fun a b : V => Classical.propDecidable (a=b)) = (inferInstance : DecidableEq V) :=
    Subsingleton.elim _ _
  rw [eq] at heq
  refine ⟨u,hc,heq,thick_independent he hu hs ?_,fun i _ => loc_cont i⟩
  intro hsub
  have heq' := eq_of_subset_of_card_le hsub (hc.trans (seed_card m).symm).le
  apply hne
  apply Subtype.ext
  rw [← heq,← heq',seed,image_image]
  change _ = (univ : Finset J).image (vertex ε)
  ext x
  simp only [mem_image,Function.comp_apply,core,loc]

end RitzPk.CornerV5.Placing
