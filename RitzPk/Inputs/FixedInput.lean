import RitzPk.Certificates.StageFinish

noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev MeasureTheory Set Filter
open scoped Topology ENNReal
variable {d : ℕ}

def dirichletFunctional (Ω : TopologicalSpace.Opens (E d)) (z : H01 Ω) : H01 Ω →L[ℝ] ℝ :=
  (innerSL ℝ (H01_gradient Ω z)).comp (H01_gradient Ω)

theorem dirichletFunctional_apply (Ω : TopologicalSpace.Opens (E d)) (z u : H01 Ω) :
    dirichletFunctional Ω z u = H01_dirichlet Ω u z := by
  exact real_inner_comm (H01_gradient Ω u) (H01_gradient Ω z)

/-- The actual H01 sum is obtained from the trusted Poincaré norm
comparison. Index n represents source generation J=n+1; no sparse
subsequence is introduced. -/
theorem fixedSeries_summable (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (W : ℕ → H01 Ω)
    (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1) (C : ℝ) (hC : 0 ≤ C)
    (hE : ∀ n, ‖H01_gradient Ω (W n)‖ ≤ C*(1/2 : ℝ)^(n+1)) :
    Summable (fun n => a n • W n) := by
  obtain ⟨K,hK,hbound⟩ := exists_H01_gradient_norm_equivalence hd Ω hΩ
  apply Summable.of_norm_bounded (g := fun n : ℕ => K*C*(1/2:ℝ)^(n+1))
  · have h := summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖ < 1)
    simpa [pow_succ,mul_assoc] using (h.mul_left (K*C)).mul_right (1/2:ℝ)
  · intro n
    rw [norm_smul,Real.norm_eq_abs]
    have hn := (hbound (W n)).2.trans (mul_le_mul_of_nonneg_left (hE n) hK.le)
    calc
      _ ≤ 1*‖W n‖ := mul_le_mul_of_nonneg_right (ha n) (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; simpa [mul_assoc] using hn

def fixedSeries (Ω : TopologicalSpace.Opens (E d)) (W : ℕ → H01 Ω) (a : ℕ → ℝ) : H01 Ω :=
  ∑' n, a n • W n

/-- The exact disjoint pairing is proved by continuity, with no limiting
error. The physical disjoint-support argument supplies `horth`. -/
theorem fixedSeries_pairing (Ω : TopologicalSpace.Opens (E d)) (W z : ℕ → H01 Ω) (a : ℕ → ℝ)
    (hs : Summable (fun n => a n • W n)) (horth : ∀ i j, i ≠ j → H01_dirichlet Ω (W i) (z j) = 0)
    (j : ℕ) : H01_dirichlet Ω (fixedSeries Ω W a) (z j) = a j*H01_dirichlet Ω (W j) (z j) := by
  rw [← dirichletFunctional_apply]
  unfold fixedSeries
  rw [ContinuousLinearMap.map_tsum _ hs]
  simp only [map_smul,smul_eq_mul,dirichletFunctional_apply]
  exact tsum_eq_single j (by intro i hi; rw [horth i j hi,mul_zero])

/-- Distinct physical supports with vanishing gradients off each host
force exact zero cross pairings, even at the accumulation point. -/
theorem dirichlet_cross_zero (Ω : TopologicalSpace.Opens (E d)) (u z : H01 Ω) (K L : Set (E d))
    (hdisj : Disjoint K L)
    (hu : ∀ᵐ x ∂volume, x ∉ K → H01_gradient Ω u x = 0)
    (hz : ∀ᵐ x ∂volume, x ∉ L → H01_gradient Ω z x = 0) : H01_dirichlet Ω u z = 0 := by
  rw [H01_dirichlet_eq_integral]
  have hzero : (fun x : E d => inner ℝ (H01_gradient Ω u x) (H01_gradient Ω z x)) =ᵐ[volume] (fun _ => 0) := by
    filter_upwards [hu,hz] with x hux hzx
    by_cases hx : x ∈ K
    · rw [hzx (fun hy => Set.disjoint_left.mp hdisj hx hy),inner_zero_right]
    · rw [hux hx,inner_zero_left]
  rw [integral_congr_ae hzero,integral_zero]

/-- Same current-stage reaction on one fixed physical input. No
conjugacy of transported Ritz operators and no uniform physical dual
energy bound is used. -/
theorem fixedSeries_reaction_growth (Ω : TopologicalSpace.Opens (E d))
    (W z : ℕ → H01 Ω) (a : ℕ → ℝ) (hs : Summable (fun n => a n • W n))
    (horth : ∀ i j, i ≠ j → H01_dirichlet Ω (W i) (z j) = 0)
    (ha : ∀ n, 0 ≤ a n) (c γ C : ℝ) (hC : 0 < C)
    (V : ℕ → Submodule ℝ (H01 Ω)) (R : ℕ → H01 Ω →L[ℝ] H01 Ω)
    (hmem : ∀ j w, R j w ∈ V j)
    (hvar : ∀ j (w : H01 Ω) (v : V j), H01_dirichlet Ω (R j w) v = H01_dirichlet Ω w v)
    (hfinite : ∀ j (v : V j), physicalEssentialSup Ω v ≠ ⊤)
    (hz : ∀ j, z j ∈ V j)
    (hreact : ∀ j (v : V j), |H01_dirichlet Ω v (z j)| ≤ C*(physicalEssentialSup Ω v).toReal)
    (hsignal : ∀ j, c*γ^(j+1) ≤ |H01_dirichlet Ω (W j) (z j)|) (j : ℕ) :
    physicalEssentialSup Ω (R j (fixedSeries Ω W a)) ≠ ⊤ ∧
    (a j*(c*γ^(j+1)))/C ≤ (physicalEssentialSup Ω (R j (fixedSeries Ω W a))).toReal := by
  apply reaction_lower_bound Ω (V j) (R j) (hmem j) (hvar j) (hfinite j) ⟨z j,hz j⟩ hC (hreact j)
  change _ ≤ |H01_dirichlet Ω (fixedSeries Ω W a) (z j)|
  rw [fixedSeries_pairing Ω W z a hs horth j,abs_mul,abs_of_nonneg (ha j)]
  exact mul_le_mul_of_nonneg_left (hsignal j) (ha j)
end RitzPk
