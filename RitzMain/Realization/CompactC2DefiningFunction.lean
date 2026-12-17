import RitzMain.Realization.LocalC2DefiningBump
import Mathlib.Topology.MetricSpace.Thickening

/-! A single globally C2 defining function, with the actual domain signs
and a uniform noncritical collar of the compact frontier. -/

set_option autoImplicit false
noncomputable section
open Set Metric
open scoped BigOperators

namespace RitzMain.Geometry
namespace HasOneSidedC2Boundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω : Set E}

/-- Finite supported chart functions give the three actual signs in one
common open neighborhood. A plateau equals one at every boundary point,
so the actual outward normal derivative is at least one. -/
theorem exists_compact_C2_definingFunction (hC2 : HasOneSidedC2Boundary Ω)
    (hΩ : IsOpen Ω) (hcompact : IsCompact (frontier Ω)) :
    ∃ (ρ : E → ℝ) (U : Set E), ContDiff ℝ 2 ρ ∧ HasCompactSupport ρ ∧ IsOpen U ∧
      frontier Ω ⊆ U ∧
      (∀ x ∈ U, (ρ x < 0 ↔ x ∈ Ω) ∧ (ρ x = 0 ↔ x ∈ frontier Ω) ∧
        (0 < ρ x ↔ x ∉ closure Ω)) ∧
      ∀ x ∈ frontier Ω, 1 ≤ fderiv ℝ ρ x (hC2.unitNormal x) := by
  classical
  let G (i : frontier Ω) := hC2.chartAt (i : E) i.property
  let B (i : frontier Ω) := ball (i : E) ((G i).radius / 4)
  have hCover : frontier Ω ⊆ ⋃ i, B i := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (by
      have hp := (G ⟨x, hx⟩).radius_pos
      change 0 < (G ⟨x, hx⟩).radius / 4
      linarith)⟩
  obtain ⟨s, hs⟩ := hcompact.elim_finite_subcover B (fun _ => isOpen_ball) hCover
  let U := ⋃ i ∈ s, B i
  let ρ (x : E) := ∑ i ∈ s, (G i).cutoffDefiningFunction x
  have hU : IsOpen U := isOpen_biUnion fun _ _ => isOpen_ball
  have hρ : ContDiff ℝ 2 ρ := ContDiff.sum fun i _ => (G i).cutoffDefiningFunction_contDiff
  have hSupp : HasCompactSupport ρ := by
    have hSum := HasCompactSupport.finset_sum (s := s)
      (f := fun i => (G i).cutoffDefiningFunction)
      (fun i _ => (G i).cutoffDefiningFunction_hasCompactSupport)
    have heq : (∑ i ∈ s, (G i).cutoffDefiningFunction) = ρ := by
      funext x
      simp only [ρ, Finset.sum_apply]
    exact heq ▸ hSum
  have hHit (x : E) (hx : x ∈ U) : ∃ i ∈ s, x ∈ B i := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨his, hB⟩ := mem_iUnion.mp hi
    exact ⟨i, his, hB⟩
  have hSmall (i : frontier Ω) : B i ⊆ ball (i : E) (G i).radius := by
    apply ball_subset_ball
    linarith [(G i).radius_pos]
  have hNeg (x : E) (hx : x ∈ U) (hmem : x ∈ Ω) : ρ x < 0 := by
    obtain ⟨i, his, hB⟩ := hHit x hx
    have hCut : (G i).cutoffDefiningFunction x < 0 := by
      rw [IntrinsicC2BoundaryGraph.cutoffDefiningFunction, (G i).definingPlateau_one hB, one_mul]
      exact ((G i).mem_iff_definingFunction_neg (hSmall i hB)).mp hmem
    simpa only [ρ, Finset.sum_const_zero] using
      (Finset.sum_lt_sum (s := s) (g := fun _ => (0 : ℝ))
        (fun j _ => ((G j).cutoffDefiningFunction_signs hΩ x).1 hmem) ⟨i, his, hCut⟩)
  have hZero (x : E) (hmem : x ∈ frontier Ω) : ρ x = 0 :=
    Finset.sum_eq_zero fun i _ => ((G i).cutoffDefiningFunction_signs hΩ x).2.1 hmem
  have hPos (x : E) (hx : x ∈ U) (hmem : x ∉ closure Ω) : 0 < ρ x := by
    obtain ⟨i, his, hB⟩ := hHit x hx
    have hCut : 0 < (G i).cutoffDefiningFunction x := by
      rw [IntrinsicC2BoundaryGraph.cutoffDefiningFunction, (G i).definingPlateau_one hB, one_mul]
      exact ((G i).definingFunction_pos_iff_not_mem_closure hΩ (hSmall i hB)).mpr hmem
    simpa only [ρ, Finset.sum_const_zero] using
      (Finset.sum_lt_sum (s := s) (f := fun _ => (0 : ℝ))
        (fun j _ => ((G j).cutoffDefiningFunction_signs hΩ x).2.2 hmem) ⟨i, his, hCut⟩)
  refine ⟨ρ, U, hρ, hSupp, hU, hs, ?_, ?_⟩
  · intro x hx
    by_cases hIn : x ∈ Ω
    · have hFront : x ∉ frontier Ω := by
        rw [hΩ.frontier_eq]
        exact fun h => h.2 hIn
      have hCl : x ∈ closure Ω := subset_closure hIn
      have hn := hNeg x hx hIn
      simp [hIn, hFront, hCl, hn, ne_of_lt hn, not_lt_of_ge hn.le]
    · by_cases hFront : x ∈ frontier Ω
      · simp [hIn, hFront, frontier_subset_closure hFront, hZero x hFront]
      · have hCl : x ∉ closure Ω := by
          rw [closure_eq_self_union_frontier, mem_union]
          exact fun h => h.elim hIn hFront
        have hp := hPos x hx hCl
        simp [hIn, hFront, hCl, hp, ne_of_gt hp, not_lt_of_ge hp.le]
  · intro x hx
    obtain ⟨i, his, hB⟩ := hHit x (hs hx)
    have hDiff (j : frontier Ω) (_hj : j ∈ s) :
        DifferentiableAt ℝ (G j).cutoffDefiningFunction x :=
      (G j).cutoffDefiningFunction_contDiff.differentiable (by norm_num) x
    rw [show fderiv ℝ ρ x = ∑ j ∈ s, fderiv ℝ (G j).cutoffDefiningFunction x from
      fderiv_fun_sum hDiff, sum_apply]
    calc
      1 = (G i).definingPlateau x := ((G i).definingPlateau_one hB).symm
      _ ≤ ∑ j ∈ s, (G j).definingPlateau x :=
        Finset.single_le_sum (fun j _ => (G j).definingPlateau.nonneg) his
      _ ≤ ∑ j ∈ s, fderiv ℝ (G j).cutoffDefiningFunction x (hC2.unitNormal x) :=
        Finset.sum_le_sum fun j _ =>
          (G j).cutoffDefiningFunction_fderiv_normal_ge_plateau hC2 hΩ hx

/-- On a single fixed closed metric collar the true signs hold and the
defining function has no critical points. -/
theorem exists_compact_C2_definingFunction_on_collar (hC2 : HasOneSidedC2Boundary Ω)
    (hΩ : IsOpen Ω) (hcompact : IsCompact (closure Ω)) :
    ∃ (ρ : E → ℝ) (δ : ℝ), ContDiff ℝ 2 ρ ∧ HasCompactSupport ρ ∧ 0 < δ ∧
      (∀ x ∈ cthickening δ (frontier Ω),
        (ρ x < 0 ↔ x ∈ Ω) ∧ (ρ x = 0 ↔ x ∈ frontier Ω) ∧
        (0 < ρ x ↔ x ∉ closure Ω) ∧ (1 / 2 : ℝ) < ‖fderiv ℝ ρ x‖) ∧
      ∀ x ∈ frontier Ω, 1 ≤ fderiv ℝ ρ x (hC2.unitNormal x) := by
  have hF : IsCompact (frontier Ω) :=
    hcompact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨ρ, U, hρ, hSupp, hU, hFU, hSign, hNormal⟩ :=
    hC2.exists_compact_C2_definingFunction hΩ hF
  let V := U ∩ {x : E | (1 / 2 : ℝ) < ‖fderiv ℝ ρ x‖}
  have hV : IsOpen V := hU.inter (isOpen_lt continuous_const
    (hρ.continuous_fderiv (by norm_num)).norm)
  have hFV : frontier Ω ⊆ V := by
    intro x hx
    refine ⟨hFU hx, (by norm_num : (1 / 2 : ℝ) < 1).trans_le ?_⟩
    calc
      1 ≤ fderiv ℝ ρ x (hC2.unitNormal x) := hNormal x hx
      _ ≤ ‖fderiv ℝ ρ x (hC2.unitNormal x)‖ := by
        rw [Real.norm_eq_abs]
        exact le_abs_self _
      _ ≤ ‖fderiv ℝ ρ x‖ * ‖hC2.unitNormal x‖ := (fderiv ℝ ρ x).le_opNorm _
      _ = ‖fderiv ℝ ρ x‖ := by rw [hC2.unitNormal_unit hx, mul_one]
  obtain ⟨δ, hδ, hCollar⟩ := hF.exists_cthickening_subset_open hV hFV
  refine ⟨ρ, δ, hρ, hSupp, hδ, ?_, hNormal⟩
  intro x hx
  obtain ⟨hxU, hxD⟩ := hCollar hx
  obtain ⟨hIn, hFr, hOut⟩ := hSign x hxU
  exact ⟨hIn, hFr, hOut, hxD⟩

end HasOneSidedC2Boundary
end RitzMain.Geometry
