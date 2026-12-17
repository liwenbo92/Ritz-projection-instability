import RitzPk.ObstacleLevel

/-! Nonvanishing on the whole zero set, including the transition region. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Obstacle
open Set Metric RitzMain.Analysis.Sobolev MeasureTheory RitzPk.Completion
open scoped Classical Topology RealInnerProductSpace

variable {d : ℕ} {i j : Fin d} {α : ℝ}

namespace Profile
variable (P : Profile) {x : E d}

theorem gradient_ne (hij : i ≠ j) (hx : P.level i j x = 0) :
    gradient (P.level i j) x ≠ 0 := by
  intro h
  let t := max (‖x‖^2-1) 0
  change x j - P.h (x i) + t^3 = 0 at hx
  have h1 : 1 + 6*t^2*x j = 0 := by
    have hh := P.differential i j x (EuclideanSpace.single j 1)
    rw [h,inner_zero_left,EuclideanSpace.inner_single_right] at hh
    simpa [t,hij] using hh.symm
  have ht : 0 ≤ t := le_max_right _ _
  by_cases hs : t ≤ 1/2
  · have hn : ‖x‖ ≤ 2 := by nlinarith [show ‖x‖^2-1 ≤ t from le_max_left _ _]
    have hl := P.small _ ((coordinate_le x i).trans hn)
    have h2 : t^2 ≤ 1/4 := by nlinarith
    have h3 : t^3 ≤ 1/8 := by
      nlinarith [mul_le_mul_of_nonneg_left h2 ht]
    have hj : -(3/8) ≤ x j := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hj (sq_nonneg t)]
  · have ht' : t = ‖x‖^2-1 := max_eq_left (by
      by_contra! hn; unfold t at hs; rw [max_eq_right hn.le] at hs;norm_num at hs)
    have hn : 1 ≤ ‖x‖ := by nlinarith [norm_nonneg x]
    have hh := P.differential i j x x
    rw [h,inner_zero_left,real_inner_self_eq_norm_sq] at hh
    change 0 = x j-P.s (x i)*x i + 6*t^2*‖x‖^2 at hh
    have hl := (P.growth _ _ hn (coordinate_le x i)).2
    have h2 : 1/4 ≤ t^2 := by nlinarith
    have h3 : 1/8 ≤ t^3 := by nlinarith [mul_le_mul_of_nonneg_left h2 ht]
    have h4 : t^2*‖x‖^2 = t^3+t^2 := by rw [ht'];ring
    nlinarith

theorem frontier_iff (hij : i ≠ j) :
    x ∈ frontier (P.domain i j : Set (E d)) ↔ P.level i j x = 0 := by
  constructor
  · exact fun hx => frontier_lt_subset_eq (P.level_smooth i j).continuous continuous_const hx
  intro hx
  rw [frontier, (P.domain i j).isOpen.interior_eq]
  refine ⟨?_,show ¬ P.level i j x < 0 by rw [hx]; exact lt_irrefl _⟩
  by_contra hn
  have hm : IsLocalMin (P.level i j) x := by
    have hh := isClosed_closure.isOpen_compl.mem_nhds (show x ∈ (closure
      (P.domain i j : Set (E d)))ᶜ from hn)
    filter_upwards [hh] with y hy
    rw [hx]
    exact le_of_not_gt fun h => hy (subset_closure h)
  exact P.gradient_ne hij hx (by rw [gradient,hm.fderiv_eq_zero,map_zero])

theorem local_eq (hij : i ≠ j) (hx : ‖x‖ ≤ 1) :
    x ∈ frontier (P.domain i j : Set (E d)) ↔ x j = P.h (x i) := by
  rw [P.frontier_iff hij,level,hinge,max_eq_right (by nlinarith [norm_nonneg x])]
  simp [sub_eq_zero]

theorem compact (i j : Fin d) : IsCompact (frontier (P.domain i j : Set (E d))) :=
  (P.bounded i j).isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure

def normal (i j : Fin d) (x : E d) :=
  ‖gradient (P.level i j) x‖⁻¹ • gradient (P.level i j) x

theorem normal_spec (hij : i ≠ j) :
    (∀ x ∈ frontier (P.domain i j : Set (E d)),
      IsOutwardNormal (P.domain i j) x (P.normal i j x)) ∧
    ContinuousOn (P.normal i j) (frontier (P.domain i j : Set (E d))) := by
  have hc := P.level_smooth i j
  have hg : Continuous (gradient (P.level i j)) :=
    (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp (hc.continuous_fderiv one_ne_zero)
  constructor
  · intro x hx
    have he := (P.frontier_iff hij).mp hx
    have hn := P.gradient_ne hij he
    refine ⟨by rw [normal,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hn)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)],univ,P.level i j,‖gradient (P.level i j) x‖,
      isOpen_univ,mem_univ _,hc.contDiffOn,he,norm_pos_iff.mpr hn,
      fun y _ => Iff.rfl,?_⟩
    rw [normal,smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)]
  · exact (hg.continuousOn.norm.inv₀
      (fun _ hx => norm_ne_zero_iff.mpr (P.gradient_ne hij
        ((P.frontier_iff hij).mp hx)))).smul hg.continuousOn

end Profile
end RitzPk.Obstacle
