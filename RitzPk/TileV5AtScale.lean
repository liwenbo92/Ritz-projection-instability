import RitzPk.TileV5RootEnergy
import Mathlib.Tactic
import RitzPk.TileV5Replace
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

theorem all_scales (m : ℕ) (hm : 0 < m) :
    ∃ (f : TestFunction (box (m+2)) ℝ ⊤) (κ a b c : ℝ),
      0 < κ ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ (∀ x, 0 ≤ f x) ∧ (∃ x, 0 < f x) ∧
      UnitHessian f ∧ tsupport f ⊆ zone m ∧
      ∀ p n : ℕ, 1 ≤ p → 1 ≤ n → ∃ M, AtScale (by omega) f κ a b c p n M := by
  obtain ⟨ε,he,hu,A,_,hl,ht,hsmall⟩ := select_layer m (capEnergy m)
  obtain ⟨f,hf,hp,hunit,hsup,α,ha,hload⟩ := physical_load hm he hu
  obtain ⟨a,b,κ,ha',hb,hκ,hmesh⟩ := meshes m he hu
  let B := |rootCost m he hu| + 1
  have hB : 0 < B := by unfold B; positivity
  refine ⟨f,κ,a,b,|α|/(B*b^2),hκ,ha',hb,by positivity,hf,hp,hunit,hsup,?_⟩
  intro p n _ hn
  obtain ⟨M,hh,hshape,hmin,hmax⟩ := hmesh n p
  have hs := dyadic_pos p
  have hu' := dyadic_le_one p
  obtain ⟨φ,hφ,heφ⟩ := root_test hm hn hs hu' hh
  have henergy : H01_dirichlet _ φ.val φ.val ≤ B*dyadic p^(m+2-2) := by
    rw [heφ,Nat.add_sub_cancel]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (le_add_of_nonneg_right zero_le_one)) (by positivity)
  have hv : source f hs hu' (path m (dyadic p) n) = 0 := by
    change dyadic p ^ 2 * f ((dyadic p)⁻¹ • dyadic p • mark m n) = 0
    rw [inv_smul_smul₀ hs.ne']
    have hz : f (mark m n) = 0 := by
      by_contra h
      exact mark_not_zone m hn (hsup (subset_tsupport f h))
    rw [hz,mul_zero]
  have hi : included (mesh m he hu) M (dyadic p) := by
    cases n with
    | zero => omega
    | succ n => exact first_included m n he hu M (inner_included _ hh)
  have hmax' : 0 ≤ M.maxDiameter :=
    (le_trans (by positivity) hmin).trans
      (((M.maxDiameter_isGreatest ⟨_,center_inside _⟩).2) ((M.minDiameter_isLeast ⟨_,center_inside _⟩).1))
  refine ⟨M,hshape,hmin,hmax,?_⟩
  apply scaled_ritz_lower (by omega) (box_bounded _) M (by omega) (source f hs hu')
    (path m (dyadic p)) n φ ha.ne' hB hs hb hmax hmax' henergy hφ hv ?_
    (cap_nonneg m) (div_pos (penalty_pos m) he) hl ht ?_ ?_
  · intro w
    rw [path_start]
    exact hload _ hs hu' M hi w
  · rw [Nat.add_sub_cancel]
    exact hsmall
  rw [Nat.add_sub_cancel]
  exact replace hm hs hu' hh

end RitzPk.CornerV5.Placing
