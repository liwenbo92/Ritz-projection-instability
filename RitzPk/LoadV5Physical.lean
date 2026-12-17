import RitzPk.LoadV5Source
import Mathlib.Tactic
import RitzPk.HatV5Replace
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

open RitzMain.Analysis.Poincare
open scoped Pointwise
variable {d : ℕ}

theorem scaled_source_grad (f : TestFunction (box d) ℝ ⊤) {s : ℝ}
    (hs : 0 < s) (hu : s ≤ 1) (x : E d) :
    gradient (source f hs hu) (s • x) = s • gradient f x := by
  have hd : Differentiable ℝ (fun y : E d => f (s⁻¹ • y)) :=
    (f.contDiff.differentiable (by simp)).comp (show Differentiable ℝ (fun y : E d => s⁻¹ • y) by fun_prop)
  change gradient (s^2 • (fun y : E d => f (s⁻¹ • y))) _ = _
  unfold gradient
  rw [fderiv_const_smul (hd _),fderiv_comp_smul,inv_smul_smul₀ hs.ne',
    smul_smul,show s^2 * s⁻¹ = s by field_simp,map_smul]

theorem test_pull (f : TestFunction (box d) ℝ ⊤) {s : ℝ}
    (hs : 0 < s) (hu : s ≤ 1) (M : BoundaryFittedMesh (box d))
    (u : simplicialFullPk (box d) 1 M.complex) :
    H01_dirichlet (box d) (H01_test (box d) (source f hs hu)) u.val =
      s^d * ∫ x, ⟪gradient f x,gradient (fun y => rep (box_bounded d) M u (s • y)) x⟫ := by
  let g := rep (box_bounded d) M u
  let F := fun z => ⟪gradient (source f hs hu) z,gradient g z⟫
  have h : H01_dirichlet (box d) (H01_test (box d) (source f hs hu)) u.val =
      ∫ z, F z := by
    rw [H01_dirichlet_eq_integral]
    apply integral_congr_ae
    have hh : H01_gradient (box d) (H01_test (box d) (source f hs hu)) =ᵐ[volume]
        gradient (source f hs hu) := testPairLinear_gradient_ae _ _
    filter_upwards [hh,rep_grad (box_bounded d) M u] with x hx hy
    rw [hx,hy]
  have ha := Measure.integral_comp_smul_of_nonneg volume F s (hR:=hs.le)
  rw [show Module.finrank ℝ (E d) = d by simp [E],smul_eq_mul] at ha
  rw [h,← mul_inv_cancel_left₀ (pow_ne_zero d hs.ne') (∫ z, F z),← ha]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  unfold F
  rw [scaled_source_grad,real_inner_smul_left]
  have he : gradient (fun y => g (s • y)) x = s • gradient g (s • x) := by
    unfold gradient
    rw [fderiv_comp_smul,map_smul]
  rw [he,real_inner_smul_right]

theorem pull_values {Ω : TopologicalSpace.Opens (E d)} (M : BoundaryFittedMesh Ω)
    (N : BoundaryFittedMesh (box d)) (u : simplicialFullPk (box d) 1 N.complex)
    (hr : 0 < r) (hi : included M N r) (v : E d → ℝ)
    (hv : ∀ z ∈ M.complex.vertices, rep (box_bounded d) N u (r • z) = v z) :
    Set.EqOn (fun y => rep (box_bounded d) N u (r • y))
      (physicalNodalInterpolant M.complex v) Ω := by
  intro x hx
  obtain ⟨s,hs⟩ := Set.mem_iUnion.mp
    (simplicialTopCellHull_cover _ _ M.finite_faces M.carrier_eq hx)
  obtain ⟨t,ht,hp⟩ := scaled_cell M N hr hi v _ hv s
  obtain ⟨p,ha⟩ := cell_affine (box_bounded d) N u t
  have he : p = physicalCellNodalAffine N.complex (rep (box_bounded d) N u) t :=
    ext_cell N t (fun y hy => (ha (subset_convexHull ℝ _ hy)).symm.trans
      (physicalCellNodalAffine_at_vertex _ _ _ hy).symm)
  rw [physicalNodalInterpolant_on_cell _ _ s hs,hp,← he]
  exact ha (show r • x ∈ simplicialTopCellHull N.complex t by rw [ht]; exact ⟨x,hs,rfl⟩)

end RitzPk.CornerV5.Placing
