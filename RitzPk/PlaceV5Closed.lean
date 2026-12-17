import RitzPk.PlaceV5Stack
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

def cavity (m : ℕ) : TopologicalSpace.Opens (E (m+2)) :=
  ⟨interior (roof m 1),isOpen_interior⟩

theorem roof_compact (m : ℕ) : IsCompact (roof m 1) := by
  rw [← roof_span m zero_lt_one,cap,space _ cap_inj]
  exact (Set.finite_range _).isCompact_convexHull ℝ

theorem roof_in {x : V} (hx : ∀ i, 0 < x i) (ht : height x < 1) : x ∈ cavity m := by
  have hc : Continuous (height (m:=m)) := by unfold height; fun_prop
  let S := {y : V | (∀ i, 0 < y i) ∧ height y < 1}
  have hS : IsOpen S := by
    simp only [S,Set.setOf_and,Set.setOf_forall]
    exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)).inter
      (isOpen_lt hc continuous_const)
  exact interior_maximal (show S ⊆ roof m 1 from fun _ h =>
    ⟨fun i => (h.1 i).le,h.2.le⟩) hS ⟨hx,ht⟩

theorem cavity_closure (m : ℕ) : closure (cavity m : Set (E (m+2))) = roof m 1 := by
  have h : bot m ∈ cavity m := roof_in
    (fun i => mul_pos (by norm_num : (0:ℝ)<1/16) (top_positive m i))
    (by rw [bot,scale_height,top_height]; norm_num)
  exact ((convex_roof m 1).closure_interior_eq_closure_of_nonempty_interior
    ⟨_,h⟩).trans (roof_compact m).isClosed.closure_eq

def fitted (B : Block m) : BoundaryFittedMesh (cavity m) :=
  fit (convex_roof m 1).interior B.complex B.finite_faces
    (B.cover.trans (cavity_closure m).symm) (by rw [cavity_closure]; rfl)

def capEnergy (m : ℕ) := energy (fitted (plug m)) up

theorem cap_nonneg (m : ℕ) : 0 ≤ capEnergy m := integral_nonneg (fun _ => sq_nonneg _)

theorem cap_quadratic (m : ℕ) (a : ℝ) :
    energy (fitted (plug m)) (a • up) = capEnergy m * a^2 := by
  simpa [Form.Q,physicalForm,capEnergy] using
    (physical_Q (fitted (plug m)) up up a 0).symm

theorem physical_step (m : ℕ) (hm : 0 < m) :
    ∃ ε : ℝ, ∃ he : 0 < ε, ∃ hu : ε ≤ 11/32, ∀ n : ℕ,
      let q := shellForm m he hu
      let r := (1/16 : ℝ)^m
      |2 + q.step r (q.Z r (capEnergy m) n)| ≤ 1/2 ∧
        3/2 ≤ |q.step r (q.Z r (capEnergy m) n)| := by
  obtain ⟨ε,he,hu,C₀,_,hl,ht,hb⟩ := select_layer m (capEnergy m)
  have hr := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num)
    (show 1 ≤ m from hm)
  norm_num at hr
  exact ⟨ε,he,hu,Form.step_large (by positivity) (by linarith) (cap_nonneg m)
    (div_pos (penalty_pos m) he) hl ht hb⟩

end RitzPk.CornerV5.Placing
