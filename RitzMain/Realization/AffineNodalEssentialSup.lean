import RitzMain.Analysis.BarycentricStiffness
import RitzMain.Analysis.H01DomainNorms

/-!
From the actual affine representative on a physical full simplex to the
essential supremum of the actual Sobolev class. This evaluates only the
affine representative at a node.
-/

set_option autoImplicit false
noncomputable section

namespace RitzMain.Analysis.Sobolev
open MeasureTheory Set Filter
open scoped ENNReal

variable {d : ℕ}

theorem continuous_norm_le_on_closure_of_ae_le_on_open
    (f : E d → ℝ) (hf : Continuous f) {U : Set (E d)} (hU : IsOpen U) (M : ℝ)
    (h : ∀ᵐ x ∂(volume : Measure (E d)), x ∈ U → ‖f x‖ ≤ M)
    {x : E d} (hx : x ∈ closure U) : ‖f x‖ ≤ M := by
  have hclosed : IsClosed {y : E d | ‖f y‖ ≤ M} := isClosed_le hf.norm continuous_const
  have hsub : U ⊆ {y : E d | ‖f y‖ ≤ M} := by
    intro y hy
    change ‖f y‖ ≤ M
    by_contra! hbad
    let V := U ∩ {y : E d | M < ‖f y‖}
    have hV : IsOpen V := hU.inter (isOpen_lt continuous_const hf.norm)
    have hpos : 0 < volume V := hV.measure_pos volume ⟨y, hy, hbad⟩
    have hzero : ∀ᵐ y ∂(volume : Measure (E d)), y ∉ V := by
      filter_upwards [h] with z hz hzV
      exact (not_lt_of_ge (hz hzV.1)) hzV.2
    have hnull : volume V = 0 := by simpa only [not_not, setOf_mem_eq] using (ae_iff.mp hzero)
    exact (ne_of_gt hpos) hnull
  exact closure_minimal hsub hclosed hx

theorem H01_affine_nodal_abs_le_essentialSup
    (Ω : TopologicalSpace.Opens (E d)) (u : H01 Ω)
    (b : AffineBasis (Fin (d + 1)) ℝ (E d)) (a : E d →ᵃ[ℝ] ℝ)
    (hfit : interior (affineBasisHull b) ⊆ (Ω : Set (E d)))
    (ha : H01_value Ω u =ᵐ[volume.restrict (affineBasisHull b)] a)
    (hfinite : eLpNorm (H01_value Ω u) ∞ (volume.restrict (Ω : Set (E d))) ≠ ⊤)
    (i : Fin (d + 1)) :
    |a (b i)| ≤ (eLpNorm (H01_value Ω u) ∞ (volume.restrict (Ω : Set (E d)))).toReal := by
  let μ := (volume : Measure (E d)).restrict (Ω : Set (E d))
  let M := (eLpNorm (H01_value Ω u) ∞ μ).toReal
  have hbound : ∀ᵐ x ∂μ, ‖H01_value Ω u x‖ ≤ M := by
    have h := enorm_ae_le_eLpNormEssSup (H01_value Ω u) μ
    rw [← eLpNorm_exponent_top] at h
    filter_upwards [h] with x hx
    simpa only [M, toReal_enorm] using (ENNReal.toReal_le_toReal enorm_ne_top hfinite).mpr hx
  have hh : ∀ᵐ x ∂(volume : Measure (E d)), x ∈ interior (affineBasisHull b) → ‖a x‖ ≤ M := by
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp hbound,
      (ae_restrict_iff' (affineBasisHull_isCompact b).measurableSet).mp ha] with x hx hy hz
    rw [← hy (interior_subset hz)]
    exact hx (hfit hz)
  have hx : b i ∈ closure (interior (affineBasisHull b)) :=
    affineBasisHull_subset_closure_interior b (subset_convexHull ℝ _ (mem_range_self i))
  simpa only [Real.norm_eq_abs] using
    continuous_norm_le_on_closure_of_ae_le_on_open a
      (a.continuous_of_finiteDimensional) isOpen_interior M hh hx

theorem H01_essentialSup_ne_top_of_finite_affine_cover {J : Type*} [Fintype J]
    (Ω : TopologicalSpace.Opens (E d)) (u : H01 Ω)
    (b : J → AffineBasis (Fin (d + 1)) ℝ (E d)) (a : J → E d →ᵃ[ℝ] ℝ)
    (hcover : ∀ x ∈ (Ω : Set (E d)), ∃ j, x ∈ affineBasisHull (b j))
    (ha : ∀ j, H01_value Ω u =ᵐ[volume.restrict (affineBasisHull (b j))] a j) :
    eLpNorm (H01_value Ω u) ∞ (volume.restrict (Ω : Set (E d))) ≠ ⊤ := by
  have hb (j : J) : ∃ C : ℝ, ∀ x ∈ affineBasisHull (b j), ‖a j x‖ ≤ C :=
    (affineBasisHull_isCompact (b j)).exists_bound_of_continuousOn
      (a j).continuous_of_finiteDimensional.continuousOn
  choose C hC using hb
  let M := ∑ j, max 0 (C j)
  have hle (j : J) : C j ≤ M :=
    (le_max_right 0 (C j)).trans (Finset.single_le_sum (fun k _ => le_max_left 0 (C k)) (Finset.mem_univ j))
  have hh : ∀ᵐ x ∂(volume : Measure (E d)), ∀ j, x ∈ affineBasisHull (b j) →
      H01_value Ω u x = a j x :=
    ae_all_iff.mpr fun j => (ae_restrict_iff' (affineBasisHull_isCompact (b j)).measurableSet).mp (ha j)
  have h : ∀ᵐ x ∂volume.restrict (Ω : Set (E d)), ‖H01_value Ω u x‖ ≤ M := by
    apply (ae_restrict_iff' Ω.isOpen.measurableSet).mpr
    filter_upwards [hh] with x hx hxΩ
    obtain ⟨j, hj⟩ := hcover x hxΩ
    rw [hx j hj]
    exact (hC j x hj).trans (hle j)
  rw [eLpNorm_exponent_top]
  exact ((eLpNormEssSup_le_of_ae_bound h).trans_lt ENNReal.ofReal_lt_top).ne

end RitzMain.Analysis.Sobolev
