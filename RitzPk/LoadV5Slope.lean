import RitzPk.LoadV5Bump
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

def slope (j : D) := (InnerProductSpace.toDual ℝ V).symm (level j)

theorem slope_eval (j : D) (x : V) : ⟪x,slope j⟫ = level j x := by
  rw [real_inner_comm]
  exact DFunLike.congr_fun ((InnerProductSpace.toDual ℝ V).apply_symm_apply (level j)) x

theorem hat_diff (m : ℕ) (he : 0 < ε) (hu : ε ≤ 11/32) :
    ∀ᵐ x ∂volume.restrict (zone m), DifferentiableAt ℝ (hat m ε) x := by
  apply on_cells (mesh m he hu)
  intro s
  let S := simplicialTopCellHull (mesh m he hu).complex s
  rw [convex_restrictVolume_eq_interior S (convex_convexHull ℝ _)]
  filter_upwards [ae_restrict_mem (μ:=volume) (isOpen_interior (s:=S)).measurableSet] with x hx
  have heq : hat m ε =ᶠ[𝓝 x] physicalCellNodalAffine (layer m ε) (datum 1 0) s :=
    Filter.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hx)
      (physicalNodalInterpolant_on_cell (layer m ε) (datum 1 0) s)
  exact (affine_hasFDerivAt _ x).differentiableAt.congr_of_eventuallyEq heq

theorem touch (hm : 0 < m) (he : 0 < ε) (hu : ε ≤ 11/32)
    {k j : D} (hl : Last k) {x : V} (hx : x ∈ room k j)
    (hd : DifferentiableAt ℝ (hat m ε) x) :
    ∃ i, i ≠ k ∧ hat m ε x = level i x ∧ gradient (hat m ε) x = slope i := by
  obtain ⟨i,hik,hi⟩ := (contact hm he hu hl hx).1
  have h : IsLocalMin (fun y => level i y - hat m ε y) x := by
    filter_upwards [(room_open _ _).mem_nhds hx] with y hy
    change level i x - hat m ε x ≤ level i y - hat m ε y
    rw [hi,sub_self]
    exact sub_nonneg.mpr ((contact hm he hu hl hy).2.1 i)
  have hh := h.fderiv_eq_zero
  rw [fderiv_fun_sub (level i).differentiableAt hd,(level i).fderiv,sub_eq_zero] at hh
  exact ⟨i,hik,hi,by rw [gradient,← hh]; rfl⟩

theorem gap (hm : 0 < m) (he : 0 < ε) (hu : ε ≤ 11/32)
    {k j : D} (hl : Last k) (hj : j ≠ k) {x : V} (hx : x ∈ room k j)
    (hd : DifferentiableAt ℝ (hat m ε) x) :
    ⟪ridge k - x,gradient (hat m ε) x - slope j⟫ = level j x - hat m ε x := by
  obtain ⟨i,hik,hi,hg⟩ := touch hm he hu hl hx hd
  rw [hg,inner_sub_right,slope_eval,slope_eval,map_sub,map_sub,ridge_eq hik,ridge_eq hj,hi]
  ring

theorem strict_gap {k j l : D} (hj : j ≠ k) (hl : l ≠ k) (hjl : j ≠ l)
    (hr : 0 < r) : 0 < volume (Metric.ball (ridge k) r ∩ {x | level l x < level j x}) := by
  have ho := Metric.isOpen_ball (x:=ridge k) (ε:=r) |>.inter
    (isOpen_lt (level l).continuous (level j).continuous)
  apply ho.measure_pos volume
  let f := fun t : ℝ => ridge k + t • axis 1 j
  have hc : Continuous f := by unfold f; fun_prop
  have ha : f 0 ∈ Metric.ball (ridge k) r := by simpa [f] using hr
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, f t ∈ Metric.ball (ridge k) r :=
    hc.continuousWithinAt.eventually (Metric.isOpen_ball.mem_nhds ha)
  obtain ⟨t,ht,hp⟩ := (hh.and self_mem_nhdsWithin).exists
  refine ⟨f t,ht,?_⟩
  change level l (f t) < level j (f t)
  simp [f,ridge_eq hj,ridge_eq hl,show level l (axis 1 j) = 0 by
    simp [level_eq,axis,Ne.symm hjl],show level j (axis 1 j) = (top m j)⁻¹ by simp [level_eq,axis]]
  exact mul_pos hp (inv_pos.mpr (top_positive _ _))

end RitzPk.CornerV5.Placing
