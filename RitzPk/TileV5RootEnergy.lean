import RitzPk.TileV5Hat
import Mathlib.Tactic
import RitzPk.ShellV5Family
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

open Completion.Inputs Completion.AffineInsertionScale
open scoped Distributions
variable {n : ℕ} {he : 0 < ε} {hu : ε ≤ 11/32}
variable {M : BoundaryFittedMesh (box (m+2))}
local notation "F" => simplicialFullPk (box (m+2)) 1 M.complex
local notation "valP" => rep (box_bounded (m+2)) M

def rootCost (m : ℕ) {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 11/32) :=
  ∫ x : E (m+2), ‖gradient (physicalNodalInterpolant
    (unit (stack m he hu 1)) (spikeAt (top m))) x‖^2

theorem root_test (hm : 0 < m) (hn : 1 ≤ n) (hr : 0 < r) (hl : r ≤ 1)
    (hh : Hosts (unit (stack m he hu n)) M.complex r) :
    ∃ φ : F, valP φ (path m r 0) = 1 ∧
      H01_dirichlet _ φ.val φ.val = rootCost m he hu * r^m := by
  let z := r • top m
  have hz : z ∈ box (m+2) := box_scale hr hl _ (root_inside m)
  have hv (x : V) (hx : x ∈ frontier (box (m+2) : Set V)) : spikeAt z x = 0 :=
    if_neg (by rintro rfl; exact hx.2 ((box (m+2)).isOpen.interior_eq.symm ▸ hz))
  obtain ⟨φ,hφ,_,hp⟩ := nodal_space (box_bounded _) M (spikeAt z) hv
  obtain ⟨t,ht⟩ := path_cell hm hh hr hl 0 (Nat.zero_le _)
  refine ⟨φ,by rw [hp t _ ht,path_start]; simp [spikeAt,z],?_⟩
  let g := valP φ
  have heq : (fun x => g (r • x)) =
      physicalNodalInterpolant (unit (stack m he hu 1)) (spikeAt (top m)) := by
    funext x
    unfold g
    rw [hφ]
    exact whole_hat he hu hn hh hr _
  have hi : H01_dirichlet _ φ.val φ.val = ∫ x, ‖gradient g x‖^2 := by
    rw [H01_dirichlet_eq_integral]
    apply integral_congr_ae
    filter_upwards [rep_grad (box_bounded _) M φ] with x hx
    rw [hx,real_inner_self_eq_norm_sq]
  have hx (x : V) : ‖gradient (fun z => g (r • z)) x‖^2 = r^2 * ‖gradient g (r • x)‖^2 := by
    unfold gradient
    rw [fderiv_comp_smul,map_smul,norm_smul,Real.norm_of_nonneg hr.le,mul_pow]
  unfold rootCost
  rw [hi,← heq]
  simp_rw [hx]
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume
    (fun x => ‖gradient g x‖^2) r (hR:=hr.le),smul_eq_mul,
    show Module.finrank ℝ (E (m+2)) = m+2 by simp [E],pow_add]
  field_simp

end RitzPk.CornerV5.Placing
