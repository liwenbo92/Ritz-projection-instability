import RitzPk.CopiesV9Hessian
import RitzPk.ObstacleValue
import V09Audit.Best

noncomputable section
set_option autoImplicit false
namespace RitzPk.V09Audit
open RitzMain.Analysis.Sobolev PlanarV5 Set MeasureTheory Metric Filter
open scoped Classical ENNReal Topology Distributions
local notation "V" => E 2
variable {Ω : TopologicalSpace.Opens V}

/-- The maximum of the uniform derivative norms through order two.
For compactly supported smooth functions these are also essential suprema. -/
def smoothW2 (w : TestFunction Ω ℝ ⊤) : ℝ :=
  sSup {t : ℝ | ∃ (n : ℕ) (y : V), n ≤ 2 ∧ t = ‖iteratedFDeriv ℝ n w y‖}

/-- The narrow bump in the introduction. Its profile and constants are independent
of the mesh, and the same test works for all approximation degrees. -/
theorem narrow_bump :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : TopologicalSpace.Opens V) (x : V) (s : ℝ),
      0 < s → s ≤ 1 → closedBall x s ⊆ (D : Set V) →
      ∃ w : TestFunction D ℝ ⊤, Function.support (w : V → ℝ) = ball x s ∧
        (∀ y, 0 ≤ w y) ∧ w x = 1 ∧ physicalEssentialSup D (H01_test D w) = 1 ∧
        ∀ (k : ℕ) (M : BoundaryFittedMesh D), bestError k M (H01_test D w) ≤ 1 ∧
          (M.maxDiameter/s)^2 ≤ M.maxDiameter^2 * smoothW2 w ∧
          M.maxDiameter^2 * smoothW2 w ≤ C * (M.maxDiameter/s)^2 := by
  let f : ContDiffBump (0 : V) := ⟨1/2,1,by norm_num,by norm_num⟩
  have hf : ContDiff ℝ (↑(⊤ : ℕ∞)) (f : V → ℝ) := f.contDiff
  have hn (n : ℕ) : ContDiff ℝ n (f : V → ℝ) :=
    hf.of_le (WithTop.coe_le_coe.mpr (show (n : ℕ∞) ≤ ⊤ from le_top))
  have hb (n : ℕ) : ∃ c : ℝ, ∀ y, ‖iteratedFDeriv ℝ n f y‖ ≤ c :=
    (f.hasCompactSupport.iteratedFDeriv n).exists_bound_of_continuous
      ((hn n).continuous_iteratedFDeriv le_rfl)
  choose b h using hb
  let C := 1 + |b 0| + |b 1| + |b 2|
  refine ⟨C,by unfold C; positivity,?_⟩
  intro D x s hs hs1 hD
  let g := fun y : V => f (s⁻¹ • (y-x))
  have hg : Function.support g = ball x s := by
    ext y
    change s⁻¹ • (y-x) ∈ Function.support (f : V → ℝ) ↔ _
    rw [f.support_eq,mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs),inv_mul_eq_div,div_lt_iff₀ hs,mem_ball,dist_eq_norm]
    simp [f]
  have ht : tsupport g ⊆ closedBall x s := closure_minimal
    (hg.subset.trans ball_subset_closedBall) isClosed_closedBall
  let w : TestFunction D ℝ ⊤ := ⟨g,hf.comp (show ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y : V => s⁻¹ • (y-x)) by fun_prop),
    (isCompact_closedBall x s).of_isClosed_subset (isClosed_tsupport _) ht,ht.trans hD⟩
  have h0 (y : V) : 0 ≤ w y := f.nonneg
  have hx : w x = 1 := by
    apply f.one_of_mem_closedBall
    simp [f]
  have hu : physicalEssentialSup D (H01_test D w) ≤ 1 := by
    have he : (H01_value D (H01_test D w) : V → ℝ) =ᵐ[volume] w := testPairLinear_value_ae D w
    unfold physicalEssentialSup
    rw [eLpNorm_congr_ae (he.filter_mono (ae_mono Measure.restrict_le_self)),eLpNorm_exponent_top]
    simpa using eLpNormEssSup_le_of_ae_bound (f := (w : V → ℝ))
      (μ := volume.restrict (D : Set V)) (C := (1 : ℝ)) (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs,abs_of_nonneg (h0 y)]
        exact f.le_one)
  have heq : physicalEssentialSup D (H01_test D w) = 1 := by
    have h1 := Obstacle.Inverse.source_bound D w (ne_of_lt (hu.trans_lt ENNReal.one_lt_top)) x
    rw [hx,abs_one] at h1
    exact le_antisymm hu (by simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_le_ofReal h1).trans ENNReal.ofReal_toReal_le)
  let B := {t : ℝ | ∃ (n : ℕ) (y : V), n ≤ 2 ∧ t = ‖iteratedFDeriv ℝ n w y‖}
  have hub : C/s^2 ∈ upperBounds B := by
    rintro _ ⟨n,y,h2,rfl⟩
    change ‖iteratedFDeriv ℝ n (fun z => (fun a : V => f (s⁻¹ • a)) (z-x)) y‖ ≤ _
    rw [iteratedFDeriv_comp_sub n x y (f := fun a : V => f (s⁻¹ • a)),
      iteratedFDeriv_comp_const_smul _ (hn n),norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      div_eq_mul_inv,mul_comm C,← inv_pow]
    apply mul_le_mul (pow_le_pow_right₀ (one_le_inv₀ hs |>.mpr hs1) h2) _
      (norm_nonneg _) (by positivity)
    apply (h n _).trans
    unfold C
    interval_cases n <;> linarith [le_abs_self (b 0),le_abs_self (b 1),le_abs_self (b 2),
      abs_nonneg (b 0),abs_nonneg (b 1),abs_nonneg (b 2)]
  have hup : smoothW2 w ≤ C/s^2 :=
    csSup_le ⟨_,0,x,by decide,rfl⟩ hub
  have hm : maxHessian w ≤ smoothW2 w :=
    ciSup_le fun y => le_csSup (show BddAbove B from ⟨_,hub⟩) ⟨2,y,le_rfl,rfl⟩
  let y := x + EuclideanSpace.single (0 : Fin 2) s
  have hy : dist x y = s := by simp [y,dist_eq_norm,Real.norm_eq_abs,abs_of_pos hs]
  have hz : w y = 0 := by
    by_contra hnz
    have : y ∈ Function.support g := hnz
    rw [hg,mem_ball,dist_comm,hy] at this
    exact lt_irrefl s this
  have hl := Copies.lower w h0 hx hz
  rw [hy] at hl
  refine ⟨w,hg,h0,hx,heq,fun k M => ⟨(best_zero k M _).trans_eq heq,?_,?_⟩⟩
  · rw [div_pow,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (((div_le_iff₀ (by positivity : 0 < s^2)).mpr hl).trans hm)
      (sq_nonneg _)
  · rw [div_pow,← mul_div_assoc,mul_comm C,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hup (sq_nonneg _)

end RitzPk.V09Audit
end
