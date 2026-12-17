import RitzPk.FitV8Complex
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8.Step
open RitzMain.Geometry RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
open RitzMain.Analysis.ScaleSelection Completion.Geometry Completion.Geometry.Chamber
open Completion.Geometry.Transition (Mesh Cell)
open Set Metric
open scoped NNReal Classical
variable {d a b : ℕ} {K : Mesh d} {s t : Finset (Point d)}

open Transition (scale scale_pos scale_dyadic inv_scale box cell cell_subset basis)
open Filter
open scoped Topology

theorem center_bounds (h : 20*dyadic a ≤ 1/((d:ℝ)+1)) :
    (∀ i : Fin d, 20 ≤ scale a * p i ∧ scale a * p i + 20 ≤ scale a) ∧
    ∀ i j : Fin d, i < j → scale a * p j + 20 ≤ scale a * p i := by
  have h₁ := (scale_pos a).le
  have h₂ : (20 : ℝ) ≤ scale a * (1/((d:ℝ)+1)) := by
    linear_combination mul_le_mul_of_nonneg_left h h₁ - 20 * (scale_dyadic a)
  constructor
  · intro i
    exact ⟨h₂.trans (mul_le_mul_of_nonneg_left (p_bounds i).1 h₁),by
      linarith [mul_le_mul_of_nonneg_left (p_bounds i).2 h₁]⟩
  · intro i j hij
    linarith [mul_le_mul_of_nonneg_left (p_gap hij) h₁]

theorem center_inside (d : ℕ) : (p : Point d) ∈ interior (P d) := by
  obtain ⟨a,h⟩ := ((dyadic_tendsto_zero.const_mul 20).eventually (ge_mem_nhds
    (show (20:ℝ)*0 < 1/((d:ℝ)+1) by rw [mul_zero]; positivity))).exists
  obtain ⟨hu,hv⟩ := center_bounds h
  have hc : Clear a 4 (p : Point d) :=
    ⟨fun i => ⟨by linarith [(hu i).1],by linarith [(hu i).2]⟩,
      fun i j hij => by linarith [hv i j hij]⟩
  exact hc.inside

def shift (d a : ℕ) : Point d := fun i => o (2^a) i - p i

theorem shift_le (d a : ℕ) : ‖shift d a‖ ≤ dyadic a := by
  apply (pi_norm_le_iff_of_nonneg (dyadic_pos a).le).mpr
  intro i
  obtain ⟨h₁,h₂⟩ := offset (N := 2^a) (by positivity) i
  rw [shift,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h₁),← inv_scale,← one_div]
  unfold scale
  linarith

theorem deep (h : Large d (2^a)) (r : ℕ) (hr : r ≤ 2)
    (hz : 20*dyadic a ≤ 1/((d:ℝ)+1)) :
    Chamber.Deep (k := a) (address h r hr) 8 ∧
    ∀ x ∈ box (k := a) (address h r hr), dist x p ≤ 4*dyadic a := by
  have hcoord (x) (hx : x ∈ box (k := a) (address h r hr)) (i : Fin d) :
      |scale a * x i - scale a * p i| ≤ 4 := by
    obtain ⟨hl,hu⟩ := hx i
    have he : ((address h r hr i).val : ℝ) = (z (2^a) i : ℝ) + r := Nat.cast_add _ _
    rw [he] at hl hu
    obtain ⟨hz₁,hz₂⟩ := rounding h.pos i
    have hr' : (r:ℝ) ≤ 2 := by exact_mod_cast hr
    have hp : 0 < 1/((d:ℝ)+1) := by positivity
    unfold scale at *
    rw [abs_le]
    constructor <;> linarith [(p_bounds i).1,(p_bounds i).2,Nat.cast_nonneg (α := ℝ) r]
  obtain ⟨hu,hv⟩ := center_bounds hz
  constructor
  · intro x hx
    constructor
    · intro i
      constructor <;> linarith [hu i,abs_le.mp (hcoord x hx i)]
    · intro i j hij
      linarith [hv i j hij,abs_le.mp (hcoord x hx i),abs_le.mp (hcoord x hx j)]
  · intro x hx
    apply (dist_pi_le_iff (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (dyadic_pos a).le)).mpr
    intro i
    rw [Real.dist_eq]
    apply (mul_le_mul_iff_right₀ (scale_pos a)).mp
    rw [← abs_of_pos (scale_pos a),← abs_mul,abs_of_pos (scale_pos a),mul_sub,
      mul_left_comm,scale_dyadic,mul_one]
    exact hcoord x hx i

theorem translated (h : Large d (2^a)) (r : ℕ) (hr : r ≤ 2) :
    (fun x => x + shift d a) '' hull (basisCellVertices (gridCell h r hr)) =
      target d a r := by
  let D := fun x : Point d => (fun i => 2*x i - p i : Point d)
  have h₁ : (fun x => x + shift d a) = D ∘ half (2^a) := by
    funext x i
    simp only [D,Function.comp_apply,Pi.add_apply,shift,half]
    ring
  have h₂ : D ∘ site (d := d) (a+1) r = site a r := by
    funext x i
    simp only [Function.comp_apply,D,site,dyadic,pow_succ]
    ring
  rw [h₁,image_comp,hull,coe_basisCellVertices,exact_cell,target,← image_comp,h₂]
  rfl

end RitzPk.FitV8.Step
