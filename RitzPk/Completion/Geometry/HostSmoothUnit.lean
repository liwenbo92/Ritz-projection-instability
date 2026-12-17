import RitzPk.Completion.Geometry.HostUnitSource

noncomputable section
set_option autoImplicit false
open scoped NNReal

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev MeasureTheory Set Metric Filter
open scoped ENNReal Distributions Topology

variable {d : ℕ} {D Ω : TopologicalSpace.Opens (E d)}

/-- Smoothing support is chosen before considering the actual dual.
The smoothing radius itself may depend on that dual and the desired loss. -/
theorem exists_bounded_testFunction_signal_loss_in_subdomain
    {f : E d → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f)
    (hs : HasCompactSupport f) (hDΩ : D≤Ω)
    (hin : tsupport f⊆(D : Set (E d))) {B ε : ℝ}
    (hB : ∀ x, |f x|≤B) (hε : 0<ε) (z : H01 Ω) :
    ∃ ψ : TestFunction Ω ℝ ⊤,
      tsupport (ψ : E d → ℝ)⊆(D : Set (E d)) ∧
      (∀ x, |ψ x|≤B) ∧
      ‖H01_gradient Ω (H01_test Ω ψ)‖≤
        ‖H01_gradient Ω (compactSourceH01 hf hs Ω (hin.trans hDΩ))‖+1 ∧
      |H01_dirichlet Ω (H01_test Ω ψ) z-
        H01_dirichlet Ω (compactSourceH01 hf hs Ω (hin.trans hDΩ)) z|<ε := by
  let δ := min 1 (ε/(‖H01_gradient Ω z‖+1))
  have hz : 0<‖H01_gradient Ω z‖+1 := by positivity
  have hδ : 0<δ := lt_min zero_lt_one (div_pos hε hz)
  obtain ⟨ψD,hψB,hψ⟩ := exists_bounded_testFunction_global_H1_error_lt
    hf hs D hin hB (sq_pos_of_pos hδ)
  let ψ : TestFunction Ω ℝ ⊤ :=
    ⟨ψD,ψD.contDiff,ψD.hasCompactSupport,ψD.tsupport_subset.trans hDΩ⟩
  have hg := norm_toLp_two_sq_eq_integral ((test_memLp_gradient Ω ψ).sub
    (RitzMain.Analysis.WeakGradient.compact_lipschitz_memLp_gradient hf hs 2))
  rw [MemLp.toLp_sub (test_memLp_gradient Ω ψ)
    (RitzMain.Analysis.WeakGradient.compact_lipschitz_memLp_gradient hf hs 2)] at hg
  have hg' : ‖H01_gradient Ω (H01_test Ω ψ)-
      H01_gradient Ω (compactSourceH01 hf hs Ω (hin.trans hDΩ))‖^2=
      ∫ x : E d, ‖gradient ψ x-gradient f x‖^2 := hg
  have hv0 : 0≤∫ x : E d, ‖ψ x-f x‖^2 := integral_nonneg (fun _ => sq_nonneg _)
  have hnorm : ‖H01_gradient Ω (H01_test Ω ψ)-
      H01_gradient Ω (compactSourceH01 hf hs Ω (hin.trans hDΩ))‖<δ := by
    apply (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp
    rw [hg']
    change (∫ x : E d, ‖ψ x-f x‖^2)+
      (∫ x : E d, ‖gradient ψ x-gradient f x‖^2)<δ^2 at hψ
    linarith
  have hpair : |H01_dirichlet Ω (H01_test Ω ψ) z-
      H01_dirichlet Ω (compactSourceH01 hf hs Ω (hin.trans hDΩ)) z|≤
      δ*‖H01_gradient Ω z‖ := by
    change |inner ℝ (H01_gradient Ω (H01_test Ω ψ)) (H01_gradient Ω z)-
      inner ℝ (H01_gradient Ω (compactSourceH01 hf hs Ω (hin.trans hDΩ)))
        (H01_gradient Ω z)|≤_
    rw [← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hnorm.le (norm_nonneg _))
  have hδbound : δ*(‖H01_gradient Ω z‖+1)≤ε :=
    (le_div_iff₀ hz).mp (min_le_right _ _)
  refine ⟨ψ,ψD.tsupport_subset,hψB,?_,hpair.trans_lt (by nlinarith)⟩
  have hn := norm_add_le
    (H01_gradient Ω (H01_test Ω ψ)-
      H01_gradient Ω (compactSourceH01 hf hs Ω (hin.trans hDΩ)))
    (H01_gradient Ω (compactSourceH01 hf hs Ω (hin.trans hDΩ)))
  rw [sub_add_cancel] at hn
  have hδ1 : δ≤1 := min_le_left _ _
  linarith

/-- Actual supported signed-unit source for the same outer dual.
The reserved bump is primitive smooth data; its actual nonzero pairing
is accommodated by the chosen favorable sign. -/
theorem exists_supported_signed_unit_source
    {f : E d → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f)
    (hs : HasCompactSupport f) (hDΩ : D≤Ω)
    (hin : tsupport f⊆(D : Set (E d))) (hfunit : ∀ x, |f x|≤1)
    (b : TestFunction Ω ℝ ⊤) (hb : ∀ x, |b x|≤1) (hpeak : ∃ x, b x=1)
    (hdisj : Disjoint (D : Set (E d)) (tsupport (b : E d → ℝ)))
    (z : H01 Ω) {ε : ℝ} (hε : 0<ε) :
    ∃ W : TestFunction Ω ℝ ⊤,
      tsupport (W : E d → ℝ)⊆(D : Set (E d))∪tsupport (b : E d → ℝ) ∧
      (∀ x, |W x|≤1) ∧
      eLpNorm (W : E d → ℝ) ∞ (volume.restrict (Ω : Set (E d)))=1 ∧
      H01_dirichlet Ω (compactSourceH01 hf hs Ω (hin.trans hDΩ)) z-ε≤
        H01_dirichlet Ω (H01_test Ω W) z ∧
      ‖H01_gradient Ω (H01_test Ω W)‖≤
        ‖H01_gradient Ω (compactSourceH01 hf hs Ω (hin.trans hDΩ))‖+1+
          ‖H01_gradient Ω (H01_test Ω b)‖ := by
  obtain ⟨ψ,hψD,hψcap,hψenergy,hψpair⟩ :=
    exists_bounded_testFunction_signal_loss_in_subdomain hf hs hDΩ hin hfunit hε z
  have hsep : Disjoint (tsupport (ψ : E d → ℝ)) (tsupport (b : E d → ℝ)) :=
    hdisj.mono_left hψD
  refine ⟨appendReservedUnit Ω ψ b z,?_,
    appendReservedUnit_bound Ω ψ b z hψcap hb hsep,
    appendReservedUnit_essential_unit Ω ψ b z hψcap hb hsep hpeak,?_,?_⟩
  · apply (appendReservedUnit_support Ω ψ b z).trans
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl (hψD hx)
    · exact Or.inr hx
  · have hsignal := appendReservedUnit_signal Ω ψ b z
    have hloss := (abs_lt.mp hψpair).1
    linarith
  · exact (appendReservedUnit_gradient_norm Ω ψ b z).trans
      (add_le_add hψenergy le_rfl)

end RitzPk.Completion.Geometry.Host
