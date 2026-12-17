import RitzPk.PlaceV5Space
import Mathlib.Tactic
import RitzPk.PlaceV5Fit
import RitzMain.Geometry.FiniteComplexPhysicalShape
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

open RitzMain.Analysis.Sobolev RitzMain.Geometry

def zone (m : ℕ) : TopologicalSpace.Opens (E (m+2)) :=
  ⟨interior (band m),isOpen_interior⟩

theorem inside {x : V} (hx : ∀ i, 0 < x i) (hl : 1/16 < height x)
    (hu : height x < 1) : x ∈ zone m := by
  have hc : Continuous (height (m:=m)) := by unfold height; fun_prop
  let S := {y : V | (∀ i, 0 < y i) ∧ 1/16 < height y ∧ height y < 1}
  have hS : IsOpen S := by
    simp only [S,Set.setOf_and,Set.setOf_forall]
    exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)).inter
      ((isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const))
  exact interior_maximal (show S ⊆ band m from fun _ h =>
    ⟨fun i => (h.1 i).le,h.2.1.le,h.2.2.le⟩) hS ⟨hx,hl,hu⟩

theorem band_closed (m : ℕ) : IsClosed (band m) := by
  have hc : Continuous (height (m:=m)) := by unfold height; fun_prop
  simp only [band,Set.setOf_and,Set.setOf_forall]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)).inter
    ((isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const))

theorem zone_closure (m : ℕ) : closure (zone m : Set (E (m+2))) = band m := by
  have h : (1/2 : ℝ) • top m ∈ zone m :=
    inside (fun i => mul_pos (by norm_num : (0:ℝ)<1/2) (top_positive m i))
      (by rw [scale_height,top_height]; norm_num) (by rw [scale_height,top_height]; norm_num)
  exact ((convex_band m).closure_interior_eq_closure_of_nonempty_interior
    ⟨_,h⟩).trans (band_closed m).closure_eq

def mesh (m : ℕ) {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 11/32) : BoundaryFittedMesh (zone m) :=
  fit (convex_band m).interior (layer m ε) (finite _ _)
    ((layer_space m he.le hu).trans (zone_closure m).symm) (by rw [zone_closure]; rfl)

def needle (m : ℕ) {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 11/32) :
    simplicialTopCells (mesh m he hu).complex :=
  ⟨_,seed_face he,by
    rw [card_image_of_injective _ (independent he).injective]
    simp [Nat.add_assoc]⟩

theorem needle_hull (m : ℕ) {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 11/32) :
    simplicialTopCellHull (mesh m he hu).complex (needle m he hu) = thin m ε :=
  seed_hull m ε

theorem mesh_shape (m : ℕ) {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 11/32) :
    ∃ κ : ℝ, 0 < κ ∧ (mesh m he hu).ShapeBound κ := by
  obtain ⟨b⟩ : Nonempty (AffineBasis (Fin (m+2+1)) ℝ (E (m+2))) :=
    AffineBasis.exists_affineBasis_of_finiteDimensional (by simp [E])
  obtain ⟨κ,hκ,h⟩ := exists_finite_complex_full_face_shape_bound b _
    (mesh m he hu).finite_faces
  exact ⟨κ,hκ,fun s => h s.val s.property.1 s.property.2⟩

end RitzPk.CornerV5.Placing
