import RitzPk.BraidV9Main
import Mathlib.Analysis.Polynomial.Basic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace RitzPk.FitV9.Shell
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion Completion.Geometry Completion.Public
open scoped Classical Topology RealInnerProductSpace
variable {d : ℕ}

open Polynomial

theorem bounded (p : Polynomial ℝ) (C : ℝ) (h : ∀ t, |p.eval t| ≤ C) :
    p = Polynomial.C (p.coeff 0) := by
  apply eq_C_of_degree_le_zero
  by_contra! hdeg
  obtain ⟨t,ht⟩ := ((p.abs_tendsto_atTop hdeg).eventually (eventually_gt_atTop C)).exists
  exact (h t).not_gt ht

theorem sphere_constant (v : ℝ → E d) (c : E d) (r : ℝ) {S : Set ℝ} (hs : S.Infinite)
    (hp : ∀ i, ∃ p : Polynomial ℝ, ∀ t ∈ S, v t i = p.eval t)
    (h : ∀ t ∈ S, v t ∈ sphere c r) :
    ∀ s ∈ S, ∀ t ∈ S, v s = v t := by
  choose p he using hp
  let P (i : Fin d) := p i - C (c i)
  have e : (∑ i, (P i)^2) = C (r^2) := by
    apply eq_of_infinite_eval_eq
    refine hs.mono ?_
    intro t ht
    have hh := congrArg (fun x : ℝ => x^2) (mem_sphere.mp (h t ht))
    rw [dist_eq_norm] at hh
    change (∑ i, (P i)^2).eval t = _
    simp only [eval_finsetSum,eval_pow,P,eval_sub,eval_C,← he _ t ht]
    simpa only [EuclideanSpace.real_norm_sq_eq,PiLp.sub_apply] using hh
  have hc (i) : P i = C ((P i).coeff 0) := by
    apply bounded _ |r|
    intro t
    have hh := congrArg (fun q : Polynomial ℝ => q.eval t) e
    simp only [eval_finsetSum,eval_pow,eval_C] at hh
    have hi : ((P i).eval t)^2 ≤ r^2 :=
      (Finset.single_le_sum (f := fun j => ((P j).eval t)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hh.le
    exact sq_le_sq.mp hi
  intro s hs t ht
  ext i
  rw [he _ s hs,he _ t ht]
  have h' : (P i).eval s = (P i).eval t := by rw [hc,eval_C,eval_C]
  simpa [P] using h'

theorem sphere_edge {v : ℝ → E d} {c : E d} {r : ℝ}
    (hv : v 0 ≠ v 1) (h : ∀ t ∈ Icc (0:ℝ) 1, v t ∈ sphere c r) :
    ¬ ∀ i, ∃ p : Polynomial ℝ, ∀ t ∈ Icc (0:ℝ) 1, v t i = p.eval t :=
  fun hp => hv (sphere_constant v c r (Icc_infinite zero_lt_one) hp h
    0 (left_mem_Icc.mpr zero_le_one) 1 (right_mem_Icc.mpr zero_le_one))
end RitzPk.FitV9.Shell
end
