import RitzPk.LoadV5Physical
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

open scoped Distributions ContDiff RealInnerProductSpace

theorem physical_load (hm : 0 < m) (he : 0 < ε) (hu : ε ≤ 11/32) :
    ∃ f : TestFunction (box (m+2)) ℝ ⊤, (∀ x, 0 ≤ f x) ∧ (∃ x, 0 < f x) ∧
      UnitHessian f ∧ tsupport f ⊆ zone m ∧ ∃ α : ℝ, 0 < α ∧
      ∀ (s : ℝ) (hs : 0 < s) (hl : s ≤ 1) (M : BoundaryFittedMesh (box (m+2))),
        included (mesh m he hu) M s →
        ∀ u : simplicialFullPk (box (m+2)) 1 M.complex,
          H01_dirichlet (box (m+2)) (H01_test (box (m+2)) (source f hs hl)) u.val =
            α*s^(m+2) * rep (box_bounded (m+2)) M u (s • top m) := by
  obtain ⟨f,hf,hp,hn,ht,α,ha,hw⟩ := source_exists hm he hu
  refine ⟨f,hf,hp,hn,ht,α,ha,?_⟩
  intro s hs hl M hi u
  let w := fun x => rep (box_bounded (m+2)) M u (s • x)
  let v := datum (m:=m) (w (top m)) (w (bot m))
  have hz : wallZero w := by
    intro z h
    apply exterior_zero M (box_bounded (m+2)) (fun _ hx j => (hx j).1) u
    intro hh
    exact h fun j => pos_of_mul_pos_right (show 0 < s*z j from hh j) hs.le
  have hv : Set.EqOn w (physicalNodalInterpolant (layer m ε) v) (zone m) :=
    pull_values (mesh m he hu) M u hs hi v (fun x hx => common_values hm w hz _ hx)
  have hh : (∫ x, ⟪gradient f x,gradient w x⟫) = α * w (top m) := by
    rw [← pair_restrict f (gradient w) ht,← hw (w (top m)) (w (bot m))]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (zone m).isOpen.measurableSet] with x hx
    have h : w =ᶠ[𝓝 x] physicalNodalInterpolant (layer m ε) v :=
      Filter.eventuallyEq_of_mem ((zone m).isOpen.mem_nhds hx) hv
    unfold grad gradient
    rw [h.fderiv_eq]
    rfl
  rw [test_pull,hh]
  unfold w
  ring

theorem first_included (m n : ℕ) (he : 0 < ε) (hu : ε ≤ 11/32)
    (M : BoundaryFittedMesh (box (m+2)))
    (h : included (fitted (stack m he hu (n+1))) M r) :
    included (mesh m he hu) M r := by
  intro t
  exact h ⟨t.val,Or.inr t.property.1,t.property.2⟩

end RitzPk.CornerV5.Placing
