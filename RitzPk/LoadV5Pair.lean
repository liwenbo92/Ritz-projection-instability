import RitzPk.LoadV5Slope
import Mathlib.Tactic
import RitzMain.Analysis.BoundedDomainPoincare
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

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem pair_const (f : TestFunction Ω ℝ ⊤) (v : E d) :
    Integrable (fun x => ⟪gradient f x,v⟫) volume := by
  have hi := (RitzMain.Analysis.Poincare.test_memLp_function_gradient Ω f 1).2
  exact (memLp_one_iff_integrable.mp hi).inner_const _

theorem pair_zero (f : TestFunction Ω ℝ ⊤) (v : E d) :
    (∫ x : E d, ⟪gradient f x,v⟫) = 0 := by
  let g : TestFunction (⊤ : TopologicalSpace.Opens (E d)) ℝ ⊤ :=
    ⟨f,f.contDiff,f.hasCompactSupport,fun _ _ => trivial⟩
  have h := affine_integral_gradient_test (AffineMap.const ℝ (E d) (1:ℝ)) g v
  simp [affineRieszGradient] at h
  simp only [inner_gradient_left]
  exact h

theorem pair_restrict (f : TestFunction Ω ℝ ⊤) (v : E d → E d)
    {S : Set (E d)} (hs : tsupport f ⊆ S) :
    (∫ x in S, ⟪gradient f x,v x⟫) = ∫ x, ⟪gradient f x,v x⟫ := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [grad_off (fun ha => hx (hs ha)),inner_zero_left]

theorem pair_finite (M : BoundaryFittedMesh Ω) (f : TestFunction (box d) ℝ ⊤)
    (v : E d → ℝ) :
    IntegrableOn (fun x => ⟪gradient f x,grad M v x⟫) Ω := by
  letI := (simplicialTopCells_finite _ M.finite_faces).fintype
  apply IntegrableOn.mono_set _ (simplicialTopCellHull_cover Ω _ M.finite_faces M.carrier_eq)
  rw [integrableOn_finite_iUnion]
  intro s
  apply (pair_const f (affineRieszGradient
    (physicalCellNodalAffine M.complex v s))).integrableOn.congr
  filter_upwards [grad_on M v s] with x hx
  rw [hx]

theorem room_zone (k j : D) : room k j ⊆ zone m :=
  fun _ hx => inside hx.1 hx.2.1 hx.2.2.1

theorem local_pair (hm : 0 < m) (he : 0 < ε) (hu : ε ≤ 11/32) {k j : D} (hl : Last k)
    (f : TestFunction (box (m+2)) ℝ ⊤) (hf : tsupport f ⊆ room k j) (u v : ℝ) :
    (∫ x in zone m, ⟪gradient f x,grad (mesh m he hu) (datum u v) x⟫) =
      (∫ x in zone m, ⟪gradient f x,gradient (hat m ε) x⟫) * u := by
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [hat_diff m he hu] with x hd
  by_cases hx : x ∈ tsupport f
  · have hh : physicalNodalInterpolant (layer m ε) (datum u v) =ᶠ[𝓝 x]
        (fun y => u * hat m ε y) := by
      filter_upwards [(room_open _ _).mem_nhds (hf hx)] with y hy
      exact ((contact hm he hu hl hy).2.2 u v).trans (mul_comm _ _)
    change ⟪gradient f x,gradient (physicalNodalInterpolant (layer m ε) (datum u v)) x⟫ = _
    unfold gradient
    rw [hh.fderiv_eq,(hd.hasFDerivAt.const_mul u).fderiv,map_smul,real_inner_smul_right,mul_comm]
  simp [grad_off hx]

end RitzPk.CornerV5.Placing
