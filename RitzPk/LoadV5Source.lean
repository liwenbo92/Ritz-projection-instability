import RitzPk.LoadV5Positive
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

theorem source_exists (hm : 0 < m) (he : 0 < ε) (hu : ε ≤ 11/32) :
    ∃ f : TestFunction (box (m+2)) ℝ ⊤, (∀ x, 0 ≤ f x) ∧ (∃ x, 0 < f x) ∧
      UnitHessian f ∧ tsupport f ⊆ zone m ∧
      ∃ α : ℝ, 0 < α ∧ ∀ u v,
        (∫ x in zone m, ⟪gradient f x,grad (mesh m he hu) (datum u v) x⟫) = α*u := by
  obtain ⟨k,hk⟩ := last_exists m
  obtain ⟨j,l,hj,hl,hjl⟩ := two_others hm k
  obtain ⟨ρ,hρ,hc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((room_open k j).mem_nhds (ridge_in hj))
  let f := bumpTest (ridge k) hρ (hc.trans (room_box _ _))
  have hs : tsupport f ⊆ room k j := (bump_support _ hρ).trans hc
  have hf : 0 < f (ridge k) := expNegInvGlue.pos_of_pos (by
    change 0 < ρ^2 - ‖ridge k - ridge k‖^2
    simp; positivity)
  obtain ⟨c,hc',hn⟩ := CornerV5.normalize f (zero_out (by omega)) ⟨_,hf.ne'⟩
  let g := c • f
  have hg : tsupport g ⊆ tsupport f := by
    apply closure_mono
    intro x hx
    exact fun h => hx (show c * f x = 0 by rw [h,mul_zero])
  let α := ∫ x in zone m, ⟪gradient f x,gradient (hat m ε) x⟫
  have ha : 0 < α := positive hm he hu hk hj hl hjl hρ hc
  refine ⟨g,fun x => mul_nonneg hc'.le (expNegInvGlue.nonneg _),
    ⟨_,mul_pos hc' hf⟩,hn,hg.trans (hs.trans (room_zone _ _)),c*α,mul_pos hc' ha,?_⟩
  intro u v
  rw [local_pair hm he hu hk g (hg.trans hs)]
  have heq (x : V) : gradient g x = c • gradient f x := by
    change gradient (c • (f : V → ℝ)) x = _
    unfold gradient
    rw [fderiv_const_smul (f.contDiff.differentiable (by simp) x),map_smul]
  simp_rw [heq,real_inner_smul_left]
  rw [integral_const_mul]

end RitzPk.CornerV5.Placing
