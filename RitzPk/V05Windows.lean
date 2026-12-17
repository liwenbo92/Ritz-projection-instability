import RitzPk.Completion.Public.SuppliedPowerWindows
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace RitzPk.Completion.Public
open Filter Set SuppliedNormalized AvailableScales SuppliedWindow
open RitzMain.Analysis.Sobolev
open scoped Topology Distributions ENNReal
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem window_indices (t : ℕ → ℝ) (good : ℕ → Prop)
    {K A T : ℝ} (hK : 1 ≤ K) (hA : 0 ≤ A)
    (hw : ∀ u : ℝ, T ≤ u → ∃ i, u ≤ t i ∧ t i ≤ K*u+A ∧ good i) :
    ∃ idx : ℕ → ℕ, Tendsto idx atTop atTop ∧
      boundedLogGaps (fun i => t (idx i)/Real.log 2) ∧ ∀ i, good (idx i) := by
  choose idx h using fun i : ℕ => hw (T+i) (by simp)
  have ht : Tendsto (fun i => t (idx i)) atTop atTop :=
    tendsto_atTop_mono (fun i => (h i).1)
      (tendsto_atTop_add_const_left _ T tendsto_natCast_atTop_atTop)
  refine ⟨idx,SuppliedScale.index_tendsto_of_time ht,?_,fun i => (h i).2.2⟩
  have hp := log_two_pos
  refine ⟨K,(K+A)/Real.log 2,hK,div_nonneg (by linarith) hp.le,Eventually.of_forall ?_⟩
  intro i
  have hu := (h (i+1)).2.1
  push_cast at hu
  rw [← mul_div_assoc,← add_div]
  have hmul := mul_le_mul_of_nonneg_left (h i).1 (zero_le_one.trans hK)
  exact div_le_div_of_nonneg_right (by linarith) hp.le

/-- One host at each selected level, with the very same grading request on the old mesh. -/
theorem power_host_window (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (B : SuppliedMappedFamily Ω) (N : NormalizedSupply B) :
    ∃ C : StructuralConstants d Ω, ∀ Λ ν r a K A T : ℝ,
      0 < Λ → 1 < ν → 1 ≤ r → r < ν → 0 < a → 1 ≤ K → 0 ≤ A →
      (∀ u : ℝ, T ≤ u → ∃ i, u ≤ Real.log (1/(B.mesh i).maxDiameter) ∧
        Real.log (1/(B.mesh i).maxDiameter) ≤ K*u+A ∧
        Λ*((B.mesh i).maxDiameter)^ν ≤ (B.mesh i).minDiameter ∧
        a*((B.mesh i).maxDiameter)^r ≤ Metric.diam ((B.mesh i).T (N.host i)).cell) →
      EndpointResult B N k hd C 1 Λ ν := by
  obtain ⟨C,hC⟩ := M07_power_selection hd k hk B N 1 one_pos
  refine ⟨C,?_⟩
  intro Λ ν r a K A T hΛ hν _ hr ha hK hA hw
  obtain ⟨idx,hi,hg,hp⟩ := window_indices (fun i => Real.log (1/(B.mesh i).maxDiameter))
    (fun i => Λ*((B.mesh i).maxDiameter)^ν ≤ (B.mesh i).minDiameter ∧
      a*((B.mesh i).maxDiameter)^r ≤ Metric.diam ((B.mesh i).T (N.host i)).cell)
      hK hA hw
  refine hC Λ ν r a idx hΛ hν hr ha hi hg (Eventually.of_forall ?_) (Eventually.of_forall ?_)
  · intro i
    have hH := (Geometry.FixedChart.diameters_pos (by omega : 0 < d) (B.mesh (idx i))).2
    rw [oldMargin,margin_exact hH one_pos]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hH ν)).mpr (hp i).1
  intro i
  simpa only [mul_one,div_one,hostSize] using (hp i).2

end RitzPk.Completion.Public
