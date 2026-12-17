import RitzPk.LocalInverseReference
import RitzMain.Geometry.PhysicalInradius

/-! Variable reference cells. Translation to the origin preserves the degree,
and integration on a fixed inner ball controls evaluation on a fixed outer ball. -/

noncomputable section
set_option autoImplicit false

namespace RitzPk.LocalInverse

open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric

variable {d k : ℕ}

theorem translated_integral (u : E d) (r : ℝ) (g : E d → ℝ) :
    (∫ x in closedBall (0 : E d) r, g (u + x)) = ∫ y in closedBall u r, g y := by
  have hpre : (fun x => u + x) ⁻¹' closedBall u r = closedBall (0 : E d) r := by
    ext x
    have he : dist (u + x) u = dist x 0 := by simp
    change dist (u + x) u ≤ r ↔ dist x 0 ≤ r
    rw [he]
  rw [← hpre]
  exact (measurePreserving_add_left volume u).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft u).measurableEmbedding g (closedBall u r)

theorem translated_coefficients (u : E d) (c : Coefficients d k) :
    ∃ b : Coefficients d k, evalPolynomial b = fun x => evalPolynomial c (u + x) :=
  (mem_totalDegreeSpace_iff _).mp (totalDegree_comp_affine
    (show evalPolynomial c ∈ totalDegreeSpace d k from ⟨c, rfl⟩)
    (AffineEquiv.constVAdd ℝ (E d) u).toAffineMap)

/-- The constant is independent of the position and shape of the compact set
within the given inradius and diameter bounds. No extremal ball is assumed. -/
theorem uniform_estimate (hd : 0 < d) (k : ℕ) (r R : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Set (E d), IsCompact S → S.Nonempty →
      r ≤ physicalInradius S → diam S ≤ R →
      ∀ (c : Coefficients d k) (y : E d), y ∈ S →
        (evalPolynomial c y) ^ 2 ≤ C * ∫ z in S, (evalPolynomial c z) ^ 2 := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  letI : Nontrivial (E d) := inferInstance
  have hhalf := half_pos hr
  obtain ⟨C, hC, hcomp⟩ := compact_estimate k (closedBall (0 : E d) R)
    (closedBall (0 : E d) (r/2)) (isCompact_closedBall _ _) (isCompact_closedBall _ _)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self hhalf)⟩
  refine ⟨C, hC, ?_⟩
  intro S hS hne hin hout c y hy
  obtain ⟨ρ, ⟨_, u, hball⟩, hρ⟩ :=
    (lt_csSup_iff (inscribedRadii_bddAbove hS.isBounded)
      (inscribedRadii_nonempty hne)).mp ((half_lt_self hr).trans_le hin)
  have hu : closedBall u (r/2) ⊆ S := (closedBall_subset_closedBall hρ.le).trans hball
  have hcenter := hu (mem_closedBall_self hhalf.le)
  have hy' : y - u ∈ closedBall (0 : E d) R := by
    rw [mem_closedBall_zero_iff, ← dist_eq_norm]
    exact (dist_le_diam_of_mem hS.isBounded hy hcenter).trans hout
  obtain ⟨b, hb⟩ := translated_coefficients u c
  have h := hcomp b (y - u) hy'
  simp only [hb, add_sub_cancel] at h
  have hshift := translated_integral u (r/2) (fun z => (evalPolynomial c z) ^ 2)
  rw [hshift] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set
      (cellPolynomial_memLp k S hS.measurableSet hS.isBounded c).integrable_sq
      (Eventually.of_forall (fun z => sq_nonneg _)) (Eventually.of_forall hu)) hC.le)

end RitzPk.LocalInverse
