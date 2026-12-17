import RitzPk.Completion.Core.IntrinsicStages
import RitzMain.Realization.CompactLipschitzH01
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Strong recovery of an ambient Sobolev graph from bounded gradients

Take the infimum of the squared gradient bounds achievable at arbitrarily
small value error. Midpoints and the parallelogram law turn asymptotically
minimizing gradients into a Cauchy sequence. The extra predicate need only
be preserved by midpoints, and is asserted on the approximants alone.
This distinction lets their open cutoff neighborhoods shrink.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Distributions Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

theorem cut_graph_recovery (P : H01 D → Prop)
    (hmid : ∀ u v, P u → P v → P ((1/2 : ℝ) • (u + v)))
    (f : FunctionL2 d) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ δ : ℝ, 0 < δ → ∃ u : H01 D, P u ∧
      ‖H01_value D u - f‖ ≤ δ ∧ ‖H01_gradient D u‖ ≤ B) :
    ∃ g : GradientL2 d, (f,g) ∈ H01 D ∧ ‖g‖ ≤ B ∧
      ∃ u : ℕ → H01 D, (∀ n, P (u n)) ∧
        Tendsto (fun n => (u n : GraphL2 d)) atTop (𝓝 (f,g)) := by
  classical
  let V := H01_value D
  let G := H01_gradient D
  let S : Set ℝ := {r | ∀ δ : ℝ, 0 < δ →
    ∃ u : H01 D, P u ∧ ‖V u - f‖ ≤ δ ∧ ‖G u‖^2 ≤ r}
  have hSB : B^2 ∈ S := by
    intro δ hδ
    obtain ⟨u,hp,hv,hg⟩ := h δ hδ
    exact ⟨u,hp,hv,pow_le_pow_left₀ (norm_nonneg _) hg 2⟩
  have hne : S.Nonempty := ⟨_,hSB⟩
  have hbd : BddBelow S := by
    refine ⟨0,?_⟩
    intro r hr
    obtain ⟨u,_,_,hg⟩ := hr 1 one_pos
    exact (sq_nonneg _).trans hg
  let a := sInf S
  have ha : a ≤ B^2 := csInf_le hbd hSB
  let e := fun n : ℕ => 1 / ((n : ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hchoose (n : ℕ) : ∃ u : H01 D, P u ∧ ‖V u - f‖ ≤ e n ∧
      ‖G u‖^2 ≤ a + e n := by
    have hp : 0 < e n := by unfold e; positivity
    have hex : ∃ r ∈ S, r < a + e n := by
      by_contra! hn
      exact (not_le_of_gt (lt_add_of_pos_right a hp)) (le_csInf hne hn)
    obtain ⟨r,hr,hr'⟩ := hex
    obtain ⟨u,hu,hv,hg⟩ := hr (e n) hp
    exact ⟨u,hu,hv,hg.trans hr'.le⟩
  choose u hp hv hg using hchoose
  have ht : Tendsto (fun n => V (u n)) atTop (𝓝 f) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [dist_eq_norm]
    exact squeeze_zero (fun _ => norm_nonneg _) hv he
  have hc : CauchySeq (fun n => G (u n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    let t := ε^2 / 16
    have htpos : 0 < t := by unfold t; positivity
    have hlow : a - t ∉ S := fun hm =>
      (not_le_of_gt (sub_lt_self a htpos)) (csInf_le hbd hm)
    change ¬ ∀ δ : ℝ, 0 < δ → ∃ w : H01 D, P w ∧
      ‖V w - f‖ ≤ δ ∧ ‖G w‖^2 ≤ a - t at hlow
    push_neg at hlow
    obtain ⟨δ,hδ,hδlow⟩ := hlow
    obtain ⟨N,hN⟩ := eventually_atTop.1
      (he.eventually (gt_mem_nhds (lt_min hδ htpos)))
    refine ⟨N,?_⟩
    intro m hm n hn
    have hm' := lt_min_iff.mp (hN m hm)
    have hn' := lt_min_iff.mp (hN n hn)
    let w : H01 D := (1/2 : ℝ) • (u m + u n)
    have hw : ‖V w - f‖ ≤ δ := by
      have eq : V w - f = (1/2 : ℝ) • ((V (u m)-f)+(V (u n)-f)) := by
        simp only [w,map_smul,map_add]
        module
      rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
      linarith [norm_add_le (V (u m)-f) (V (u n)-f), hv m, hv n, hm'.1, hn'.1]
    have hww : a - t < ‖G w‖^2 := hδlow w (hmid _ _ (hp m) (hp n)) hw
    rw [show G w = (1/2 : ℝ) • (G (u m)+G (u n)) by simp [w],
        norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at hww
    rw [dist_eq_norm]
    apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
    have hpar := parallelogram_law_with_norm ℝ (G (u m)) (G (u n))
    have hεeq : ε^2 = 16*t := by unfold t; ring
    nlinarith [hg m,hg n,hm'.2,hn'.2]
  obtain ⟨g,hgLim⟩ := cauchySeq_tendsto_of_complete hc
  have hpair : Tendsto (fun n => (u n : GraphL2 d)) atTop (𝓝 (f,g)) :=
    ht.prodMk_nhds hgLim
  have hl : ‖g‖^2 ≤ a + 0 := le_of_tendsto_of_tendsto (hgLim.norm.pow 2)
    (tendsto_const_nhds.add he) (Eventually.of_forall hg)
  exact ⟨g,(H01_isClosed D).mem_of_tendsto hpair (Eventually.of_forall
    (fun n => (u n).property)), (sq_le_sq₀ (norm_nonneg _) hB).mp
      (hl.trans (by simpa using ha)),u,hp,hpair⟩

/-- Bounded energy and vanishing L² mass suffice for polar sets.
The midpoint retains a neighborhood by intersecting the two open sets. -/
theorem cut_capacity_of_bounded_tents (S : Set (E d)) (B : ℝ)
    (h : ∀ δ : ℝ, 0 < δ → ∃ u : H01 (⊤ : TopologicalSpace.Opens (E d)),
      ‖H01_value ⊤ u‖ ≤ δ ∧ ‖H01_gradient ⊤ u‖ ≤ B ∧
      ∃ U : Set (E d), IsOpen U ∧ S ⊆ U ∧
        ∀ᵐ x ∂volume.restrict U, 1 ≤ H01_value ⊤ u x) :
    H1CapacityNull S := by
  let W : TopologicalSpace.Opens (E d) := ⊤
  let P : H01 W → Prop := fun u => ∃ U : Set (E d), IsOpen U ∧ S ⊆ U ∧
    ∀ᵐ x ∂volume.restrict U, 1 ≤ H01_value W u x
  have hmid : ∀ u v, P u → P v → P ((1/2 : ℝ) • (u+v)) := by
    rintro u v ⟨U,hU,hSU,hu⟩ ⟨V,hV,hSV,hv⟩
    refine ⟨U ∩ V,hU.inter hV,subset_inter hSU hSV,?_⟩
    rw [map_smul,map_add]
    rw [ae_restrict_iff' (hU.inter hV).measurableSet]
    rw [ae_restrict_iff' hU.measurableSet] at hu
    rw [ae_restrict_iff' hV.measurableSet] at hv
    filter_upwards [hu,hv,Lp.coeFn_smul (1/2 : ℝ)
      (H01_value W u + H01_value W v),Lp.coeFn_add (H01_value W u) (H01_value W v)]
      with x hux hvx hs ha hx
    rw [hs,Pi.smul_apply,smul_eq_mul,ha,Pi.add_apply]
    linarith [hux hx.1,hvx hx.2]
  obtain ⟨w,_,hw,_⟩ := h 1 one_pos
  have hB := (norm_nonneg _).trans hw
  obtain ⟨g,hg,_,u,hp,ht⟩ := cut_graph_recovery (D := W) P hmid 0 hB (by
    intro δ hδ
    obtain ⟨v,hv,hg,hp⟩ := h δ hδ
    exact ⟨v,hp,by simpa using hv,hg⟩)
  have hzero : ((0 : FunctionL2 d),g) = (0 : GraphL2 d) :=
    weakGradientPair_eq_of_value_eq (H01_hasWeakGradientL2 W hg)
      (H01_hasWeakGradientL2 W (H01 W).zero_mem) rfl
  rw [hzero] at ht
  intro ε hε
  obtain ⟨n,hn⟩ := (ht.eventually (ball_mem_nhds _ hε)).exists
  exact ⟨u n, by simpa only [mem_ball,dist_zero_right] using! hn,hp n⟩

end RitzPk.Completion.Geometry
