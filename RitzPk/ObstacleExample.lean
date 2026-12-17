import RitzPk.ObstacleModTransfer
import RitzPk.Completion.Geometry.HigherHolder
import Mathlib.Analysis.MeanInequalitiesPow

noncomputable section
set_option autoImplicit false
namespace RitzPk.Obstacle
open Set Metric RitzMain.Analysis.Sobolev MeasureTheory RitzPk.Completion
open scoped Classical Topology RealInnerProductSpace

variable {d : ℕ} {i j : Fin d} {α : ℝ}

open Completion.Geometry

theorem Profile.local_normal (P : Profile) (hij : i ≠ j) {x : E d} (hx : ‖x‖ ≤ 1) :
    P.normal i j x i = -P.s (x i)/Real.sqrt (1+(P.s (x i))^2) ∧
    P.normal i j x j = 1/Real.sqrt (1+(P.s (x i))^2) := by
  have hg : gradient (P.level i j) x =
      EuclideanSpace.single j 1 - EuclideanSpace.single i (P.s (x i)) := by
    rw [P.gradient_eq,max_eq_right (by nlinarith [norm_nonneg x])]
    simp
  have hn : ‖gradient (P.level i j) x‖ = Real.sqrt (1+(P.s (x i))^2) := by
    rw [←Real.sqrt_sq (norm_nonneg (gradient (P.level i j) x)),hg,norm_sub_sq_real]
    simp [EuclideanSpace.inner_single_left,hij.symm]
  rw [Profile.normal,hn,hg]
  simp [hij,hij.symm,div_eq_mul_inv,mul_comm]

theorem Profile.nonempty (P : Profile) (hij : i ≠ j) :
    (P.domain i j : Set (E d)).Nonempty := by
  have h : (0:E d) ∈ frontier (P.domain i j : Set (E d)) :=
    (P.local_eq hij (by simp)).mpr (by simp [P.zero])
  exact closure_nonempty_iff.mp ⟨_,frontier_subset_closure h⟩

end RitzPk.Obstacle
