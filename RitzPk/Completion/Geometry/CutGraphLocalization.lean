import RitzPk.Completion.Geometry.CutPositivePart
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Recovering H01 on an actual open set from compact essential support

Clip ambient tests between zero and a fixed compactly supported envelope.
The envelope may depend on the compact set. It is used only to prove
membership. Once the same ambient graph is recovered its norm is unchanged.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.Cut
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Distributions Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

theorem sub_rep (u v : H01 D) {f g : E d → ℝ}
    (hu : H01_value D u =ᵐ[volume] f) (hv : H01_value D v =ᵐ[volume] g) :
    H01_value D (u-v) =ᵐ[volume] (f-g) := by
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (H01_value D u) (H01_value D v),hu,hv] with x hx hy hz
  simpa only [Pi.sub_apply,hy,hz] using hx

theorem compact_envelope (D : TopologicalSpace.Opens (E d))
    {K : Set (E d)} (hc : IsCompact K) (hin : K ⊆ (D : Set (E d)))
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ b : TestFunction D ℝ ⊤, (∀ x, 0 ≤ b x) ∧ ∀ x ∈ K, b x = M := by
  obtain ⟨a,ha,haD⟩ := hc.exists_cthickening_subset_open D.isOpen hin
  obtain ⟨r,hr,hrc⟩ := hc.exists_isCompact_cthickening
  let t := min a r
  have ht : 0 < t := lt_min ha hr
  let V := thickening t K
  have hKV : K ⊆ V := self_subset_thickening ht _
  obtain ⟨χ,hχ,hb,hsp,h1⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (modelWithCornersSelf ℝ (E d)) (n := (⊤ : ℕ∞)) (isOpen_thickening : IsOpen V)
      hc.isClosed hKV
  have hsup : tsupport χ ⊆ cthickening t K := by
    change closure (Function.support χ) ⊆ _
    rw [hsp]
    exact closure_minimal (thickening_subset_cthickening t K) isClosed_cthickening
  have hcχ : HasCompactSupport χ :=
    hrc.of_isClosed_subset (isClosed_tsupport χ) (hsup.trans (cthickening_mono (min_le_right _ _) K))
  have hinχ := hsup.trans ((cthickening_mono (min_le_left a r) K).trans haD)
  let b : TestFunction D ℝ ⊤ := ⟨χ,contMDiff_iff_contDiff.mp hχ,hcχ,hinχ⟩
  refine ⟨M • b,?_,?_⟩
  · intro x
    change 0 ≤ M * χ x
    exact mul_nonneg hM (hb (mem_range_self x)).1
  · intro x hx
    change M * χ x = M
    rw [(h1 x).mp hx,mul_one]

def clamp (b t : ℝ) := rise 0 (b - rise 0 (b-t))

theorem clamp_eq {b t : ℝ} (ht : 0 ≤ t) (hb : t ≤ b) : clamp b t = t := by
  simp only [clamp,rise,sub_zero,max_eq_left (sub_nonneg.mpr hb),sub_sub_cancel,
    max_eq_left ht]

theorem clamp_lip (b x y : ℝ) : ‖clamp b x - clamp b y‖ ≤ ‖x-y‖ := by
  have step (p q : ℝ) : ‖b-p-(b-q)‖ = ‖p-q‖ := by
    rw [show b-p-(b-q) = q-p by ring, norm_sub_rev]
  apply (rise_sub 0 _ _).trans
  rw [step]
  exact (rise_sub 0 _ _).trans (step x y).le

theorem clamp_test (D : TopologicalSpace.Opens (E d)) (b : TestFunction D ℝ ⊤)
    (φ : TestFunction (⊤ : TopologicalSpace.Opens (E d)) ℝ ⊤) :
    ∃ v : H01 D, H01_value D v =ᵐ[volume] (fun x => clamp (b x) (φ x)) ∧
      ‖H01_gradient D v‖ ≤ 2 * ‖H01_test D b‖ + ‖H01_test ⊤ φ‖ := by
  let W : TopologicalSpace.Opens (E d) := ⊤
  let B : H01 W := H01_inclusion (show D ≤ W from le_top) (H01_test D b)
  let F := H01_test W φ
  let g : E d → ℝ := (b : E d → ℝ) - (φ : E d → ℝ)
  let k : E d → ℝ := (b : E d → ℝ) - (rise 0 ∘ g)
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    b.hasCompactSupport b.contDiff (by simp)
  obtain ⟨J,hJ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    φ.hasCompactSupport φ.contDiff (by simp)
  have hB : H01_value W B =ᵐ[volume] (b : E d → ℝ) := testPairLinear_value_ae D b
  have hF : H01_value W F =ᵐ[volume] (φ : E d → ℝ) := testPairLinear_value_ae W φ
  have hcg : HasCompactSupport g := b.hasCompactSupport.sub φ.hasCompactSupport
  have hlg : LipschitzWith (L+J) g := hL.sub hJ
  obtain ⟨w,hw,hgw⟩ := compact_rise (B-F) hlg hcg (subset_univ _) (sub_rep B F hB hF)
    (le_refl (0:ℝ))
  have hck : HasCompactSupport k := b.hasCompactSupport.sub
    (hcg.comp_left (rise_zero (le_refl (0:ℝ))))
  have hlk := hL.sub ((rise_lip 0).comp hlg)
  obtain ⟨q,hq,hgq⟩ := compact_rise (B-w) hlk hck (subset_univ _)
    (sub_rep B w hB hw) (le_refl (0:ℝ))
  have hin : tsupport (rise 0 ∘ k) ⊆ (D : Set (E d)) := by
    apply Subset.trans _ b.tsupport_subset
    apply closure_mono
    intro x hx
    change b x ≠ 0
    intro hzero
    apply hx
    change clamp (b x) (φ x) = 0
    rw [hzero]
    unfold clamp rise
    simp only [sub_zero]
    exact max_eq_right (sub_nonpos.mpr (le_max_right _ _))
  obtain ⟨v,hv,_⟩ := exists_H01_of_compactLipschitz ((rise_lip 0).comp hlk)
    (hck.comp_left (rise_zero (le_refl (0:ℝ)))) D hin
  have hvq : H01_inclusion (show D ≤ W from le_top) v = q :=
    H01_value_injective W (Lp.ext (hv.trans hq.symm))
  refine ⟨v,hv,?_⟩
  rw [← H01_inclusion_gradient (show D ≤ W from le_top) v,hvq]
  rw [map_sub] at hgw hgq
  have hw' := hgw.trans (norm_sub_le _ _)
  have hq' := hgq.trans (norm_sub_le _ _)
  change ‖H01_gradient W q‖ ≤ 2 * ‖B‖ + ‖F‖
  linarith [grad_le B,grad_le F]

/-- Membership on the smaller domain is a conclusion, using the actual
essential support of a bounded nonnegative ambient representative. -/
theorem localize (D : TopologicalSpace.Opens (E d))
    (u : H01 (⊤ : TopologicalSpace.Opens (E d))) {M : ℝ} (hM : 0 ≤ M)
    {K : Set (E d)} (hc : IsCompact K) (hin : K ⊆ (D : Set (E d)))
    (h : ∀ᵐ x ∂volume, 0 ≤ H01_value ⊤ u x ∧ H01_value ⊤ u x ≤ M ∧
       (x ∉ K → H01_value ⊤ u x = 0)) :
    ∃ v : H01 D, (v : GraphL2 d) = (u : GraphL2 d) := by
  obtain ⟨b,hb,hbK⟩ := compact_envelope D hc hin hM
  let B := 2 * ‖H01_test D b‖ + (‖u‖ + 1)
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨v,hv,_⟩ := recover D (H01_value ⊤ u) hB (by
    intro δ hδ
    obtain ⟨φ,hφ⟩ := test_close u (lt_min hδ one_pos)
    obtain ⟨w,hw,hg⟩ := clamp_test D b φ
    refine ⟨w,?_,hg.trans ?_⟩
    · have hdiff := (value_le (H01_test ⊤ φ - u)).trans (lt_min_iff.mp hφ).1.le
      rw [map_sub] at hdiff
      apply le_trans _ hdiff
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [Lp.coeFn_sub (H01_value D w) (H01_value ⊤ u),
        Lp.coeFn_sub (H01_value ⊤ (H01_test ⊤ φ)) (H01_value ⊤ u),
        hw,h,testPairLinear_value_ae ⊤ φ] with x h1 h2 h3 h4 h5
      have hle : H01_value ⊤ u x ≤ b x := by
        by_cases hx : x ∈ K
        · rw [hbK x hx]; exact h4.2.1
        · rw [h4.2.2 hx]; exact hb x
      change H01_value ⊤ (H01_test ⊤ φ) x = φ x at h5
      rw [h1,h2,Pi.sub_apply,Pi.sub_apply,h3,h5]
      have hcl := clamp_lip (b x) (φ x) (H01_value ⊤ u x)
      rw [clamp_eq h4.1 hle] at hcl
      exact hcl
    · unfold B
      have hn := norm_sub_norm_le (H01_test ⊤ φ) u
      exact add_le_add le_rfl (by linarith [(lt_min_iff.mp hφ).2, hn]))
  exact ⟨v,weakGradientPair_eq_of_value_eq (H01_hasWeakGradientL2 D v.property)
    (H01_hasWeakGradientL2 ⊤ u.property) hv⟩

end RitzPk.Completion.Geometry.Cut
