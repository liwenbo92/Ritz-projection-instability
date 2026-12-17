import RitzMain.Geometry.BoundaryNormal
import RitzMain.Geometry.UniformDescent
import RitzMain.Geometry.CompactDirectionDescent

/-!
Uniform inward boundary motion constructed from the actual one-sided C2 charts.
The finite cover and all positive time thresholds are obtained here; they are
not part of the domain predicate. No affine mesh is asserted in this module.
-/

set_option autoImplicit false
open Set Metric Filter Topology InnerProductSpace
open scoped NNReal

namespace RitzMain.Geometry
noncomputable section

theorem finite_positive_lower_bound {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) : ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ s, δ ≤ r i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨δ, hδ, hs⟩ := ih
    refine ⟨min (r i) δ, lt_min (hr i) hδ, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with hji | hjs
    · subst j
      exact min_le_left _ _
    · exact (min_le_right _ _).trans (hs j hjs)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω : Set E}

theorem IntrinsicC2BoundaryGraph.fderiv_eq_norm_mul_inner_graphNormal {z : E}
    (G : IntrinsicC2BoundaryGraph Ω z) (x v : E) :
    (fderiv ℝ G.definingFunction x) v =
      ‖gradient G.definingFunction x‖ * inner ℝ (G.graphNormal x) v := by
  rw [← inner_gradient_left]
  calc
    inner ℝ (gradient G.definingFunction x) v =
        inner ℝ (‖gradient G.definingFunction x‖ • G.graphNormal x) v := by
      rw [IntrinsicC2BoundaryGraph.graphNormal, NormedSpace.norm_smul_normalize]
    _ = _ := by simp [inner_smul_left]

namespace HasOneSidedC2Boundary

/-- A bounded direction with a fixed inward normal margin enters the domain
on one common time interval. Directions need not form a continuous field. -/
theorem exists_uniform_inward_cone_time (h : HasOneSidedC2Boundary Ω)
    (hΩ : IsOpen Ω) (hc : IsCompact (frontier Ω)) {a B : ℝ} (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ frontier Ω, ∀ v : E, ‖v‖ ≤ B →
      inner ℝ (h.unitNormal x) v ≤ -a → ∀ t : ℝ, 0 < t → t ≤ δ →
        x + t • v ∈ Ω := by
  classical
  let G := fun z : frontier Ω => h.chartAt z z.property
  let S := fun z : frontier Ω => frontier Ω ∩ closedBall (z : E) ((G z).radius / 2)
  have hScompact (z : frontier Ω) : IsCompact (S z) := hc.inter_right isClosed_closedBall
  have hSball (z : frontier Ω) : S z ⊆ ball (z : E) (G z).radius := by
    intro x hx
    exact lt_of_le_of_lt hx.2 (half_lt_self (G z).radius_pos)
  have hstep (z : frontier Ω) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S z, ∀ v : E, ‖v‖ ≤ B →
        inner ℝ (h.unitNormal x) v ≤ -a → ∀ t : ℝ, 0 < t → t ≤ δ →
          x + t • v ∈ Ω := by
    obtain ⟨δ, hδ, hδstep⟩ := exists_uniform_bounded_direction_descent_time
      isOpen_ball (hScompact z) (hSball z)
      ((G z).definingFunction_contDiffOn.of_le (by norm_num))
      (fun x hx => (G z).definingFunction_zero_on_frontier hΩ hx.1 (hSball z hx)) ha
    refine ⟨δ, hδ, ?_⟩
    intro x hx v hv hn t ht htδ
    have hnormal : h.unitNormal x = (G z).graphNormal x :=
      h.unitNormal_eq_graphNormal hΩ (G z) hx.1 (hSball z hx)
    have hmargin : (fderiv ℝ (G z).definingFunction x) v ≤ -a := by
      rw [(G z).fderiv_eq_norm_mul_inner_graphNormal]
      rw [hnormal] at hn
      calc
        ‖gradient (G z).definingFunction x‖ * inner ℝ ((G z).graphNormal x) v ≤
            ‖gradient (G z).definingFunction x‖ * (-a) :=
          mul_le_mul_of_nonneg_left hn (norm_nonneg _)
        _ ≤ 1 * (-a) := mul_le_mul_of_nonpos_right
          ((G z).definingFunction_gradient_norm_ge_one (hSball z hx)) (neg_nonpos.mpr ha.le)
        _ = -a := one_mul _
    obtain ⟨hball, hF⟩ := hδstep x hx v hv hmargin t ht htδ
    exact ((G z).mem_iff_definingFunction_neg hball).mpr hF
  choose δ hδ hδstep using hstep
  have hcover : frontier Ω ⊆ ⋃ z : frontier Ω, ball (z : E) ((G z).radius / 2) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (G ⟨x, hx⟩).radius_pos)⟩
  obtain ⟨T, hT⟩ := hc.elim_finite_subcover
    (fun z : frontier Ω => ball (z : E) ((G z).radius / 2)) (fun _ => isOpen_ball) hcover
  obtain ⟨τ, hτ, hτδ⟩ := finite_positive_lower_bound T δ hδ
  refine ⟨τ, hτ, ?_⟩
  intro x hx v hv hn t ht htτ
  obtain ⟨z, hzT, hxball⟩ := mem_iUnion₂.mp (hT hx)
  exact hδstep z x ⟨hx, ball_subset_closedBall hxball⟩ v hv hn t ht (htτ.trans (hτδ z hzT))

/-- Compactness makes the actual normal rays uniformly inward. The displayed
field is checked against the already constructed geometric normal. -/
theorem exists_uniform_normal_inward_time (h : HasOneSidedC2Boundary Ω)
    (hΩ : IsOpen Ω) (hc : IsCompact (frontier Ω)) {W : E → E}
    (hW : EqOn W h.unitNormal (frontier Ω)) (hWcont : ContinuousOn W (frontier Ω)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ frontier Ω, ∀ t : ℝ, 0 < t → t ≤ δ →
      x - t • W x ∈ Ω := by
  classical
  let G := fun z : frontier Ω => h.chartAt z z.property
  let S := fun z : frontier Ω => frontier Ω ∩ closedBall (z : E) ((G z).radius / 2)
  have hScompact (z : frontier Ω) : IsCompact (S z) :=
    hc.inter_right isClosed_closedBall
  have hSball (z : frontier Ω) : S z ⊆ ball (z : E) (G z).radius := by
    intro x hx
    exact lt_of_le_of_lt hx.2 (half_lt_self (G z).radius_pos)
  have hstep (z : frontier Ω) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S z, ∀ t : ℝ, 0 < t → t ≤ δ →
        x - t • W x ∈ Ω := by
    have hzero : ∀ x ∈ S z, (G z).definingFunction x = 0 :=
      fun x hx => (G z).definingFunction_zero_on_frontier hΩ hx.1 (hSball z hx)
    have hneg : ∀ x ∈ S z,
        (fderiv ℝ (G z).definingFunction x) (-W x) < 0 := by
      intro x hx
      have hn : W x = (G z).graphNormal x :=
        (hW hx.1).trans (h.unitNormal_eq_graphNormal hΩ (G z) hx.1 (hSball z hx))
      rw [hn, map_neg, (G z).definingFunction_fderiv_graphNormal (hSball z hx)]
      exact neg_neg_of_pos (lt_of_lt_of_le zero_lt_one
        ((G z).definingFunction_gradient_norm_ge_one (hSball z hx)))
    obtain ⟨δ, hδ, hδstep⟩ := exists_uniform_descent_time isOpen_ball (hScompact z)
      (hSball z) ((G z).definingFunction_contDiffOn.of_le (by norm_num))
      (hWcont.neg.mono (inter_subset_left)) hzero hneg
    refine ⟨δ, hδ, ?_⟩
    intro x hx t ht htδ
    obtain ⟨hball, hF⟩ := hδstep x hx t ht htδ
    have hin := ((G z).mem_iff_definingFunction_neg hball).mpr hF
    simpa only [Pi.neg_apply, smul_neg, sub_eq_add_neg] using hin
  choose δ hδ hδstep using hstep
  have hcover : frontier Ω ⊆ ⋃ z : frontier Ω, ball (z : E) ((G z).radius / 2) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (G ⟨x, hx⟩).radius_pos)⟩
  obtain ⟨T, hT⟩ := hc.elim_finite_subcover
    (fun z : frontier Ω => ball (z : E) ((G z).radius / 2)) (fun _ => isOpen_ball) hcover
  obtain ⟨τ, hτ, hτδ⟩ := finite_positive_lower_bound T δ hδ
  refine ⟨τ, hτ, ?_⟩
  intro x hx t ht htτ
  obtain ⟨z, hzT, hxball⟩ := mem_iUnion₂.mp (hT hx)
  exact hδstep z x ⟨hx, ball_subset_closedBall hxball⟩
    t ht (htτ.trans (hτδ z hzT))

/-- A finite common time, bounded compactly supported ambient field, and unit
boundary values are all constructed from the one-sided C2 domain hypothesis. -/
theorem exists_ambient_normal_field_uniformly_inward (h : HasOneSidedC2Boundary Ω)
    (hΩ : IsOpen Ω) (hc : IsCompact (frontier Ω)) :
    ∃ (W : E → E) (K M : ℝ≥0) (δ : ℝ), 0 < δ ∧
      EqOn W h.unitNormal (frontier Ω) ∧ LipschitzWith K W ∧
      (∀ x, ‖W x‖ ≤ (M : ℝ)) ∧ HasCompactSupport W ∧
      (∀ x ∈ frontier Ω, ‖W x‖ = 1) ∧
      (∀ x ∈ frontier Ω, ∀ t : ℝ, 0 < t → t ≤ δ → x - t • W x ∈ Ω) := by
  obtain ⟨W, K, M, hW, hLip, hnorm, hsupp, hunit⟩ := h.exists_ambient_normal_field hΩ hc
  obtain ⟨δ, hδ, hin⟩ := h.exists_uniform_normal_inward_time hΩ hc hW hLip.continuous.continuousOn
  exact ⟨W, K, M, δ, hδ, hW, hLip, hnorm, hsupp, hunit, hin⟩

end HasOneSidedC2Boundary
end
end RitzMain.Geometry
