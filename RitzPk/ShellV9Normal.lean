import RitzPk.ShellV9Sphere
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace RitzPk.FitV9.Shell
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion Completion.Geometry Completion.Public
open scoped Classical Topology RealInnerProductSpace
variable {d : ℕ}

def cube (d : ℕ) : Set (E d) := {x | ∀ i, |x i| ≤ 1}

theorem closed (d : ℕ) : IsClosed (cube d) := by
  simp only [cube,setOf_forall]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

def region (d : ℕ) : TopologicalSpace.Opens (E d) :=
  ⟨ball 0 (d + 3 : ℝ) \ cube d,isOpen_ball.sdiff (closed d)⟩

theorem inner (d : ℕ) : cube d ⊆ ball 0 (d + 3 : ℝ) := by
  intro x hx
  have h : ‖x‖ ^ 2 ≤ d := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _i : Fin d, (1:ℝ)^2 := Finset.sum_le_sum (fun i _ => sq_le_sq.mpr
          (by rw [abs_one]; exact hx i))
      _ = _ := by simp
  rw [mem_ball,dist_zero_right]
  nlinarith [show (0:ℝ) ≤ d by positivity]

def side (i : Fin d) := {x : E d | x i = 1 ∧ ∀ j, j ≠ i → |x j| < 1}
def e (i : Fin d) : E d := EuclideanSpace.single i 1

theorem normal (i : Fin d) {x} (hx : x ∈ side i) :
    IsOutwardNormal (region d) x (-e i) := by
  let S : Set (E d) := {y | 0 < y i} ∩ ⋂ j : Fin d, ⋂ (_ : j ≠ i), {y | |y j| < 1}
  have hs : IsOpen S := by
    exact (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) continuous_const)
  have hc : x ∈ cube d := by
    intro j
    by_cases h : j = i
    · rw [h,hx.1,abs_one]
    exact (hx.2 j h).le
  let L := InnerProductSpace.toDual ℝ (E d) (-e i)
  let f := fun y => L y + 1
  have hf (y) : f y = -y i + 1 := by
    simp [f,L,e,InnerProductSpace.toDual_apply_apply,EuclideanSpace.inner_single_left]
  refine ⟨by simp [e],S ∩ ball 0 (d + 3 : ℝ),f,1,hs.inter isOpen_ball,
    ⟨⟨by change 0 < x i; rw [hx.1]; exact zero_lt_one,
      mem_iInter₂.mpr hx.2⟩,inner d hc⟩,?_,by rw [hf,hx.1]; norm_num,one_pos,?_,?_⟩
  · exact (L.contDiff.add contDiff_const).contDiffOn
  · intro y hy
    rw [hf]
    have hy' : 0 < y i := hy.1.1
    change (y ∈ ball 0 (d + 3 : ℝ) ∧ y ∉ cube d) ↔ _
    constructor
    · intro h
      by_contra! h'
      apply h.2
      intro j
      by_cases he : j = i
      · rw [he,abs_of_pos hy']; linarith
      exact le_of_lt (mem_iInter₂.mp hy.1.2 j he)
    intro h
    refine ⟨hy.2,fun ha => ?_⟩
    linarith [le_abs_self (y i),ha i]
  rw [one_smul]
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  exact L.hasFDerivAt.add_const 1

end RitzPk.FitV9.Shell
end
