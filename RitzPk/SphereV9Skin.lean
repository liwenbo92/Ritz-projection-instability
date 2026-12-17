import RitzPk.SphereV9Walls
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace RitzPk.FitV9.Shell.Radial
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion Completion.Geometry Completion.Public Presentation
open RitzMain.Geometry.AffineInterpolation RitzMain.Geometry.OrderedRefinement
open scoped Classical Topology RealInnerProductSpace NNReal ContDiff
variable {d : ℕ}
local notation "P" => Fin d → ℝ
local notation "Perm" => Equiv.Perm (Fin d)

def skin (d : ℕ) := {x : E d | x ∈ cube d ∧ ∃ i, |x i| = 1}

theorem skin_ne {x : E d} (hx : x ∈ skin d) : x ≠ 0 := by
  obtain ⟨i,hi⟩ := hx.2
  rintro rfl
  simp at hi

theorem strict {x : E d} : x ∈ interior (cube d) ↔ ∀ i, |x i| < 1 := by
  constructor
  · intro h i
    obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
    by_contra! hn
    have he := le_antisymm ((show x ∈ cube d from interior_subset h) i) hn
    let f : ℝ → E d := fun t => t • x
    have ht : Tendsto f (𝓝[>] 1) (𝓝 x) := by
      simpa [f] using (show Continuous f by unfold f; fun_prop).continuousWithinAt
        (x := 1) (s := Ioi 1) |>.tendsto
    obtain ⟨t,ha,hb⟩ := (eventually_mem_nhdsWithin.and
      (ht.eventually (ball_mem_nhds x hr))).exists
    have h' := hr' hb i
    change 1 < t at ha
    change |t*x i| ≤ 1 at h'
    rw [abs_mul,he,mul_one,abs_of_pos (by linarith : 0 < t)] at h'
    exact ha.not_ge h'
  intro h
  apply mem_interior_iff_mem_nhds.mpr
  have h' : ∀ᶠ y : E d in 𝓝 x, ∀ i, |y i| < 1 :=
    eventually_all.mpr fun i => (show Continuous (fun y : E d => |y i|) by fun_prop).continuousAt
      (x := x) |>.eventually (gt_mem_nhds (h i))
  exact h'.mono fun _ hy i => (hy i).le

theorem box : Convex ℝ (cube d) := by
  intro x hx y hy a b ha hb he i
  change |a*x i+b*y i| ≤ 1
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  nlinarith [hx i,hy i]

theorem box_cl : closure (interior (cube d)) = cube d := by
  rw [box.closure_interior_eq_closure_of_nonempty_interior
    ⟨0,strict.mpr (by simp)⟩,(closed d).closure_eq]

theorem boundary {x : E d} : x ∈ frontier (region d : Set (E d)) ↔
    x ∈ skin d ∨ x ∈ sphere (0 : E d) (d+3 : ℝ) := by
  constructor
  · intro h
    rcases dichotomy h with hc|hc
    · left
      refine ⟨hc,?_⟩
      by_contra! hh
      have hi := strict.mpr (fun i => lt_of_le_of_ne (hc i) (hh i))
      obtain ⟨y,hy,hy'⟩ := _root_.mem_closure_iff.mp h.1 _ isOpen_interior hi
      exact hy'.2 (interior_subset hy)
    exact Or.inr hc
  rintro (h|h)
  · refine ⟨?_,fun he => (interior_subset he).2 h.1⟩
    apply _root_.mem_closure_iff.mpr
    intro U hU hx
    have hn : ¬ U ∩ ball 0 (d+3 : ℝ) ⊆ cube d := by
      intro he
      obtain ⟨i,hi⟩ := h.2
      exact (strict.mp (interior_maximal he (hU.inter isOpen_ball) ⟨hx,inner d h.1⟩) i).ne hi
    obtain ⟨y,⟨hy,hy'⟩,he⟩ := not_subset.mp hn
    exact ⟨y,hy,hy',he⟩
  exact outer d h

end RitzPk.FitV9.Shell.Radial
end
