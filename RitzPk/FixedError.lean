import RitzPk.LocalEmbedding

/-!
# Error of the actual mapped projection

All bounds are first obtained with finite physical essential suprema.
The same test and the given mesh enter every occurrence of the Ritz map.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.LocalEnergy
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric InnerProductSpace
open scoped ENNReal Distributions Topology
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

open RitzPk.Completion RitzPk.Completion.Geometry.FixedChart
variable {k : ℕ} {M : MappedMesh Ω} {c : ℝ}

theorem test_finite (u : TestFunction Ω ℝ ⊤) :
    physicalEssentialSup Ω (H01_test Ω u) ≠ ⊤ := by
  obtain ⟨B,hB⟩ := u.hasCompactSupport.exists_bound_of_continuousOn u.continuous.continuousOn
  have h : (H01_value Ω (H01_test Ω u) : E d → ℝ) =ᵐ[volume] u :=
    testPairLinear_value_ae Ω u
  rw [physicalEssentialSup,eLpNorm_congr_ae (h.filter_mono (ae_mono Measure.restrict_le_self)),
    eLpNorm_exponent_top]
  apply ne_of_lt
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := max B 0))
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards with x
  by_cases hx : x ∈ tsupport (u : E d → ℝ)
  · exact (hB x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
    exact le_max_right _ _

theorem sub_sup (u v : H01 Ω) :
    physicalEssentialSup Ω (u-v) ≤ physicalEssentialSup Ω u + physicalEssentialSup Ω v := by
  unfold physicalEssentialSup
  rw [map_sub]
  refine le_trans (le_of_eq (eLpNorm_congr_ae
    ((Lp.coeFn_sub (H01_value Ω u) (H01_value Ω v)).filter_mono
      (ae_mono Measure.restrict_le_self)))) ?_
  exact eLpNorm_sub_le (Lp.aestronglyMeasurable _).restrict
    (Lp.aestronglyMeasurable _).restrict le_top

theorem sub_sup_real {u v : H01 Ω}
    (hu : physicalEssentialSup Ω u ≠ ⊤) (hv : physicalEssentialSup Ω v ≠ ⊤) :
    physicalEssentialSup Ω (u-v) ≠ ⊤ ∧
    (physicalEssentialSup Ω (u-v)).toReal ≤
      (physicalEssentialSup Ω u).toReal + (physicalEssentialSup Ω v).toReal := by
  have hf := ENNReal.add_ne_top.mpr ⟨hu,hv⟩
  exact ⟨ne_of_lt ((sub_sup u v).trans_lt (lt_top_iff_ne_top.mpr hf)),
    (ENNReal.toReal_mono hf (sub_sup u v)).trans (ENNReal.toReal_add hu hv).le⟩

theorem finite_solve (hd : 2 ≤ d) (k : ℕ) (M : MappedMesh Ω) (u : TestFunction Ω ℝ ⊤) :
    physicalEssentialSup Ω (mappedRitz hd k M (H01_test Ω u)) ≠ ⊤ ∧
    physicalEssentialSup Ω (mappedRitz hd k M (H01_test Ω u) - H01_test Ω u) ≠ ⊤ := by
  have h : physicalEssentialSup Ω (mappedRitz hd k M (H01_test Ω u)) ≠ ⊤ :=
    (M.pkStage k).supFinite ⟨_,(mappedRitz_variational hd k M (H01_test Ω u)).1⟩
  exact ⟨h,(sub_sup_real h (test_finite u)).1⟩

theorem LocalBound.estimate (hd : 3 ≤ d) (h : LocalBound M k c) (hc : 0 < c)
    (u v : H01 Ω) (hv : v ∈ (M.pkStage k).V)
    (hfinite : physicalEssentialSup Ω (u-v) ≠ ⊤) :
    (physicalEssentialSup Ω (mappedRitz (by omega) k M u - u)).toReal ≤
      (physicalEssentialSup Ω (u-v)).toReal +
      Real.sqrt (32*c) * M.minDiameter ^ (-exponent d) * ‖H01_gradient Ω (u-v)‖ := by
  have hm : 0 < M.minDiameter := (diameters_pos (by omega) M).1
  have hr : mappedRitz (by omega) k M u ∈ (M.pkStage k).V :=
    (mappedRitz_variational (by omega) k M u).1
  obtain ⟨hf,hb⟩ := h.high_dim hd hc _ ((M.pkStage k).V.sub_mem hr hv)
  have ht := (sub_sup_real hf hfinite).2
  erw [sub_sub_sub_cancel_right,add_comm] at ht
  exact ht.trans (add_le_add le_rfl (hb.trans
    (mul_le_mul_of_nonneg_left (contraction_sub (by omega) M u v hv) (by positivity))))

end RitzPk.LocalEnergy
