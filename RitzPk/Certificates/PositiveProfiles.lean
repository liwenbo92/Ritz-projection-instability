import RitzPk.Certificates.ReactionBound
import RitzPk.Polynomial.DerivativeDegree
import RitzMain.Realization.CompactLipschitzH01

/-! P35's two nonnegative candidates for already-normalized real
coefficients. Actual smooth profiles, support and the pointwise gradient
budget are proved here. The response is a linear map on the complete
coefficient space; its identification with the actual physical pairing
is a separate certificate interface. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped BigOperators ContDiff
variable {d : ℕ} {ι : Type*} [Fintype ι]

def profileSum (ψ : ι → E d → ℝ) (c : ι → ℝ) (x : E d) : ℝ := ∑ i, c i * ψ i x

def absProfileCoeff (c : ι → ℝ) (i : ι) : ℝ := |c i|

def selectedProfileCoeff (η : ℝ) (c : ι → ℝ) (i : ι) : ℝ :=
  if 0 < η*c i then |c i| else 0

theorem absProfileCoeff_nonneg (c : ι → ℝ) (i : ι) : 0 ≤ absProfileCoeff c i := abs_nonneg _

theorem selectedProfileCoeff_bounds (η : ℝ) (c : ι → ℝ) (i : ι) :
    0 ≤ selectedProfileCoeff η c i ∧ selectedProfileCoeff η c i ≤ |c i| := by
  unfold selectedProfileCoeff
  split_ifs <;> simp [abs_nonneg]

theorem profileCoeff_split (c : ι → ℝ) (η : ℝ) (hη : η = 1 ∨ η = -1) :
    c = η • ((2 : ℝ) • selectedProfileCoeff η c - absProfileCoeff c) := by
  funext i
  change c i = η * (2 * selectedProfileCoeff η c i - absProfileCoeff c i)
  rcases hη with rfl | rfl <;> simp only [selectedProfileCoeff,absProfileCoeff,one_mul,neg_one_mul]
  · split_ifs with h
    · rw [abs_of_pos h]; ring
    · rw [abs_of_nonpos (le_of_not_gt h)]; ring
  · split_ifs with h
    · rw [abs_of_neg (neg_pos.mp h)]; ring
    · rw [abs_of_nonneg (by linarith [le_of_not_gt h])]; ring

theorem profileSum_contDiff (ψ : ι → E d → ℝ) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (c : ι → ℝ) : ContDiff ℝ ∞ (profileSum ψ c) := by
  unfold profileSum
  exact ContDiff.sum fun i _ => contDiff_const.mul (hψ i)

private theorem profileSum_finset_hasFDerivAt (ψ : ι → E d → ℝ)
    (hψ : ∀ i, Differentiable ℝ (ψ i)) (c : ι → ℝ) (s : Finset ι) (x : E d) :
    HasFDerivAt (fun y => ∑ i ∈ s, c i * ψ i y)
      (∑ i ∈ s, c i • fderiv ℝ (ψ i) x) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x)
  | @insert i s hi ih =>
    have h := ((hψ i x).hasFDerivAt.const_mul (c i)).add ih
    simpa only [Finset.sum_insert hi] using! h

theorem profileSum_fderiv (ψ : ι → E d → ℝ) (hψ : ∀ i, Differentiable ℝ (ψ i))
    (c : ι → ℝ) (x : E d) :
    fderiv ℝ (profileSum ψ c) x = ∑ i, c i • fderiv ℝ (ψ i) x :=
  (profileSum_finset_hasFDerivAt ψ hψ c Finset.univ x).fderiv

theorem profileSum_gradient (ψ : ι → E d → ℝ) (hψ : ∀ i, Differentiable ℝ (ψ i))
    (c : ι → ℝ) (x : E d) : gradient (profileSum ψ c) x = ∑ i, c i • gradient (ψ i) x := by
  unfold gradient
  rw [profileSum_fderiv ψ hψ]
  simp only [map_sum,map_smul]

theorem profileSum_tsupport_subset (ψ : ι → E d → ℝ) (c : ι → ℝ) {K : Set (E d)}
    (hK : IsClosed K) (hs : ∀ i, tsupport (ψ i) ⊆ K) : tsupport (profileSum ψ c) ⊆ K := by
  apply closure_minimal _ hK
  intro x hx
  by_contra h
  apply hx
  unfold profileSum
  apply Finset.sum_eq_zero
  intro i hi
  rw [image_eq_zero_of_notMem_tsupport (fun hmem => h (hs i hmem)),mul_zero]

theorem profileSum_on_active (ψ : ι → E d → ℝ) (c : ι → ℝ)
    (hdisj : Pairwise (fun i j => Disjoint (tsupport (ψ i)) (tsupport (ψ j))))
    {i : ι} {x : E d} (hi : x ∈ tsupport (ψ i)) : profileSum ψ c x = c i * ψ i x := by
  classical
  unfold profileSum
  rw [Finset.sum_eq_single i]
  · intro j hj hji
    have hnot : x ∉ tsupport (ψ j) := fun h => (Set.disjoint_left.mp (hdisj hji)) h hi
    rw [image_eq_zero_of_notMem_tsupport hnot,mul_zero]
  · simp

theorem profileSum_eq_zero_of_inactive (ψ : ι → E d → ℝ) (c : ι → ℝ)
    {x : E d} (h : ∀ i, x ∉ tsupport (ψ i)) : profileSum ψ c x = 0 := by
  unfold profileSum
  apply Finset.sum_eq_zero
  intro i hi
  rw [image_eq_zero_of_notMem_tsupport (h i),mul_zero]

theorem profileSum_gradient_on_active (ψ : ι → E d → ℝ) (hψ : ∀ i, Differentiable ℝ (ψ i))
    (c : ι → ℝ) (hdisj : Pairwise (fun i j => Disjoint (tsupport (ψ i)) (tsupport (ψ j))))
    {i : ι} {x : E d} (hi : x ∈ tsupport (ψ i)) :
    gradient (profileSum ψ c) x = c i • gradient (ψ i) x := by
  classical
  rw [profileSum_gradient ψ hψ,Finset.sum_eq_single i]
  · intro j hj hji
    have hnot : x ∉ tsupport (ψ j) := fun h => (Set.disjoint_left.mp (hdisj hji)) h hi
    simp [gradient,fderiv_of_notMem_tsupport ℝ hnot]
  · simp

theorem profileSum_gradient_zero_of_inactive (ψ : ι → E d → ℝ)
    (hψ : ∀ i, Differentiable ℝ (ψ i)) (c : ι → ℝ) {x : E d}
    (h : ∀ i, x ∉ tsupport (ψ i)) : gradient (profileSum ψ c) x = 0 := by
  rw [profileSum_gradient ψ hψ]
  apply Finset.sum_eq_zero
  intro i hi
  simp [gradient,fderiv_of_notMem_tsupport ℝ (h i)]

theorem profileSum_unit_bounds (ψ : ι → E d → ℝ) (c : ι → ℝ)
    (hdisj : Pairwise (fun i j => Disjoint (tsupport (ψ i)) (tsupport (ψ j))))
    (hψ : ∀ i x, 0 ≤ ψ i x ∧ ψ i x ≤ 1) (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) :
    ∀ x, 0 ≤ profileSum ψ c x ∧ profileSum ψ c x ≤ 1 := by
  classical
  intro x
  by_cases ha : ∃ i, x ∈ tsupport (ψ i)
  · obtain ⟨i,hi⟩ := ha
    rw [profileSum_on_active ψ c hdisj hi]
    exact ⟨mul_nonneg (hc i).1 (hψ i x).1,
      (mul_le_mul_of_nonneg_right (hc i).2 (hψ i x).1).trans (by simpa using (hψ i x).2)⟩
  · push_neg at ha
    rw [profileSum_eq_zero_of_inactive ψ c ha]
    norm_num

theorem profileSum_attains_one (ψ : ι → E d → ℝ) (c : ι → ℝ)
    (hdisj : Pairwise (fun i j => Disjoint (tsupport (ψ i)) (tsupport (ψ j))))
    (i : ι) (hc : c i = 1) (hψ : ∃ x, ψ i x = 1) : ∃ x, profileSum ψ c x = 1 := by
  obtain ⟨x,hx⟩ := hψ
  have hi : x ∈ tsupport (ψ i) := subset_closure (by simp [Function.mem_support,hx])
  exact ⟨x,by rw [profileSum_on_active ψ c hdisj hi,hc,hx,mul_one]⟩

/-- Pointwise derivative budget, valid even at the boundary of a profile:
all other derivatives vanish off their disjoint topological supports. -/
theorem profileSum_gradient_norm_le (ψ : ι → E d → ℝ) (hψ : ∀ i, Differentiable ℝ (ψ i))
    (a c : ι → ℝ) (hdisj : Pairwise (fun i j => Disjoint (tsupport (ψ i)) (tsupport (ψ j))))
    (hcoeff : ∀ i, |a i| ≤ |c i|) (x : E d) :
    ‖gradient (profileSum ψ a) x‖ ≤ ‖gradient (profileSum ψ c) x‖ := by
  classical
  by_cases ha : ∃ i, x ∈ tsupport (ψ i)
  · obtain ⟨i,hi⟩ := ha
    rw [profileSum_gradient_on_active ψ hψ a hdisj hi,profileSum_gradient_on_active ψ hψ c hdisj hi,
      norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hcoeff i) (norm_nonneg _)
  · push_neg at ha
    rw [profileSum_gradient_zero_of_inactive ψ hψ a ha,profileSum_gradient_zero_of_inactive ψ hψ c ha]

theorem profileSum_gradient_energy_le (ψ : ι → E d → ℝ) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (a c : ι → ℝ) (hdisj : Pairwise (fun i j => Disjoint (tsupport (ψ i)) (tsupport (ψ j))))
    (hcoeff : ∀ i, |a i| ≤ |c i|) {K : Set (E d)} (hK : IsCompact K)
    (hs : ∀ i, tsupport (ψ i) ⊆ K) :
    (∫ x : E d, ‖gradient (profileSum ψ a) x‖^2) ≤ ∫ x : E d, ‖gradient (profileSum ψ c) x‖^2 := by
  have hint (b : ι → ℝ) : Integrable (fun x : E d => ‖gradient (profileSum ψ b) x‖^2) volume := by
    have hdiff : ContDiff ℝ 1 (profileSum ψ b) := (profileSum_contDiff ψ hψ b).of_le (by simp)
    have hcont : Continuous (gradient (profileSum ψ b)) :=
      (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp (hdiff.continuous_fderiv (by norm_num))
    have hcs : HasCompactSupport (profileSum ψ b) :=
      hK.of_isClosed_subset isClosed_closure (profileSum_tsupport_subset ψ b hK.isClosed hs)
    have hg := RitzMain.Analysis.WeakGradient.hasCompactSupport_gradient hcs
    have hsupp : HasCompactSupport (fun x : E d => ‖gradient (profileSum ψ b) x‖ ^ 2) := by
      exact HasCompactSupport.comp_left (g := fun z : E d => ‖z‖ ^ 2) hg (by simp)
    exact (hcont.norm.pow 2).integrable_of_hasCompactSupport hsupp
  apply integral_mono (hint a) (hint c)
  intro x
  have hh := profileSum_gradient_norm_le ψ (fun i => (hψ i).differentiable (by simp)) a c hdisj hcoeff x
  exact pow_le_pow_left₀ (norm_nonneg _) hh 2

/-- Actual H01 realization of the smooth copied-profile sum, not a
coefficient-only vector. -/
theorem exists_H01_of_profileSum (ψ : ι → E d → ℝ) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (c : ι → ℝ) {K : Set (E d)} (hK : IsCompact K) (hs : ∀ i, tsupport (ψ i) ⊆ K)
    (Q : TopologicalSpace.Opens (E d)) (hKQ : K ⊆ (Q : Set (E d))) :
    ∃ u : H01 Q, (H01_value Q u : E d → ℝ) =ᵐ[volume] profileSum ψ c ∧
      (H01_gradient Q u : E d → E d) =ᵐ[volume] gradient (profileSum ψ c) := by
  have hsup := profileSum_tsupport_subset ψ c hK.isClosed hs
  have hcs : HasCompactSupport (profileSum ψ c) := hK.of_isClosed_subset isClosed_closure hsup
  have hC1 : ContDiff ℝ 1 (profileSum ψ c) := (profileSum_contDiff ψ hψ c).of_le (by simp)
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcs
    hC1 (by simp)
  exact exists_H01_of_compactLipschitz hL hcs Q (hsup.trans hKQ)

/-- P35, coefficient and physical-profile form. The normalization is
an explicit premise; rescaling a nonnormalized seed is not justified. -/
theorem positiveProfile_two_candidates {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : (ι → ℝ) →ₗ[ℝ] Y) (ψ : ι → E d → ℝ) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hunit : ∀ i, ∃ x, ψ i x = 1) (hb : ∀ i x, 0 ≤ ψ i x ∧ ψ i x ≤ 1)
    (hdisj : Pairwise (fun i j => Disjoint (tsupport (ψ i)) (tsupport (ψ j))))
    (c : ι → ℝ) (hc : ∀ i, |c i| ≤ 1) (i₀ : ι) (hc₀ : |c i₀| = 1) :
    ∃ a b : ι → ℝ,
      (∀ x, 0 ≤ profileSum ψ a x ∧ profileSum ψ a x ≤ 1) ∧
      (∀ x, 0 ≤ profileSum ψ b x ∧ profileSum ψ b x ≤ 1) ∧
      (∃ x, profileSum ψ a x = 1) ∧ (∃ x, profileSum ψ b x = 1) ∧
      (∀ i, |a i| ≤ |c i| ∧ |b i| ≤ |c i|) ∧
      (∀ x, ‖gradient (profileSum ψ a) x‖ ≤ ‖gradient (profileSum ψ c) x‖ ∧
        ‖gradient (profileSum ψ b) x‖ ≤ ‖gradient (profileSum ψ c) x‖) ∧
      ‖A c‖/3 ≤ max ‖A a‖ ‖A b‖ := by
  classical
  let η : ℝ := if 0 ≤ c i₀ then 1 else -1
  have hη : η = 1 ∨ η = -1 := by unfold η; split_ifs <;> simp
  have hηc : η*c i₀ = 1 := by
    unfold η
    split_ifs with h
    · simpa [abs_of_nonneg h] using hc₀
    · simpa [abs_of_neg (lt_of_not_ge h)] using hc₀
  let a := selectedProfileCoeff η c
  let b := absProfileCoeff c
  have ha (i : ι) : 0 ≤ a i ∧ a i ≤ |c i| := selectedProfileCoeff_bounds η c i
  have hbb (i : ι) : 0 ≤ b i := abs_nonneg _
  have ha₀ : a i₀ = 1 := by simp [a,selectedProfileCoeff,hηc,hc₀]
  have hb₀ : b i₀ = 1 := hc₀
  have habs (i : ι) : |a i| ≤ |c i| ∧ |b i| ≤ |c i| := by
    rw [abs_of_nonneg (ha i).1,abs_of_nonneg (hbb i)]
    exact ⟨(ha i).2,le_rfl⟩
  have hd : ∀ i, Differentiable ℝ (ψ i) := fun i => (hψ i).differentiable (by simp)
  refine ⟨a,b,profileSum_unit_bounds ψ a hdisj hb (fun i => ⟨(ha i).1,(ha i).2.trans (hc i)⟩),
    profileSum_unit_bounds ψ b hdisj hb (fun i => ⟨hbb i,hc i⟩),
    profileSum_attains_one ψ a hdisj i₀ ha₀ (hunit i₀),profileSum_attains_one ψ b hdisj i₀ hb₀ (hunit i₀),
    habs,fun x => ⟨profileSum_gradient_norm_le ψ hd a c hdisj (fun i => (habs i).1) x,
      profileSum_gradient_norm_le ψ hd b c hdisj (fun i => (habs i).2) x⟩,?_⟩
  have hsplit : c = η • ((2 : ℝ) • a - b) := profileCoeff_split c η hη
  have hnorm : ‖η‖ = 1 := by rcases hη with h | h <;> rw [h] <;> norm_num
  have he : A c = η • ((2 : ℝ) • A a - A b) := by
    calc
      A c = A (η • ((2 : ℝ) • a-b)) := congrArg A hsplit
      _ = _ := by simp only [map_smul,map_sub]
  rw [he,norm_smul,hnorm,one_mul]
  exact two_candidate_norm_bound (A a) (A b)

end RitzPk
