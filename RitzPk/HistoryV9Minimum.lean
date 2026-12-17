import RitzPk.Completion.Public.PersistentHistoryData
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Real

/-- The support born at i must be charged the full exterior refinement
factor. Rounding at J loses at most one binary digit. -/
private theorem log_budget (δ h : ℕ → ℝ) {a ρ s : ℝ} (ha : 0 < a)
    (hρ : 0 < ρ) (hs : 1 ≤ s) (N M : ℕ) (m r : ℕ → ℕ)
    (hm : ∀ i, m i = N+M*(i+1)) (hr : ∀ i, r i = ⌈s*(m i:ℝ)⌉₊)
    (hδ : ∀ i, δ i = a * (2:ℝ)^(-(r i:ℝ))) (hh : ∀ i, h i = a * (2:ℝ)^(-(m i:ℝ))) :
    ∀ i, let A := (s-1)*N*log 2
         let B := (s-1)*M*log 2 + log ρ
         let z := log (h i*ρ^(i+1)) - log (δ i)
         A+B*(i+1:ℝ) ≤ z ∧ z ≤ A+B*(i+1:ℝ)+log 2 := by
  have dp (i : ℕ) : 0 < δ i := by rw [hδ]; positivity
  have hp (i : ℕ) : 0 < h i := by rw [hh]; positivity
  have htwo : 0 < log 2 := log_pos one_lt_two
  let A := (s-1)*N*log 2
  let B := (s-1)*M*log 2 + log ρ
  let z (i : ℕ) := log (h i*ρ^(i+1)) - log (δ i)
  have hb (i : ℕ) : A + B*(i+1:ℝ) ≤ z i ∧ z i ≤ A + B*(i+1:ℝ) + log 2 := by
    have hlo : s*(m i:ℝ) ≤ (r i:ℝ) := by rw [hr]; exact Nat.le_ceil _
    have hup : (r i:ℝ) < s*(m i:ℝ)+1 := by
      rw [hr]; exact Nat.ceil_lt_add_one (by have := zero_le_one.trans hs; positivity)
    have hl := mul_le_mul_of_nonneg_right hlo htwo.le
    have hu := mul_le_mul_of_nonneg_right hup.le htwo.le
    unfold z A B
    rw [log_mul (hp i).ne' (pow_pos hρ _).ne',log_pow,hh,hδ,
      log_mul ha.ne' (by positivity),log_mul ha.ne' (by positivity),
      log_rpow (by norm_num : (0:ℝ) < 2),log_rpow (by norm_num : (0:ℝ) < 2)]
    rw [hm] at hl hu ⊢
    push_cast at hl hu ⊢
    constructor <;> linarith only [hl,hu]
  exact hb

theorem affine_history_minimum (δ h : ℕ → ℝ) {a ρ s : ℝ} (ha : 0 < a)
    (hρ : 0 < ρ) (hs : 1 ≤ s) (N M : ℕ) (m r : ℕ → ℕ)
    (hm : ∀ i, m i = N+M*(i+1)) (hr : ∀ i, r i = ⌈s*(m i:ℝ)⌉₊)
    (hδ : ∀ i, δ i = a * (2:ℝ)^(-(r i:ℝ))) (hh : ∀ i, h i = a * (2:ℝ)^(-(m i:ℝ))) (J : ℕ) :
    min (δ J) (h J*ρ^(J+1)) / 2 ≤ retainedHistoryFloor δ h ρ J := by
  have dp (i : ℕ) : 0 < δ i := by rw [hδ]; positivity
  have hp (i : ℕ) : 0 < h i := by rw [hh]; positivity
  have htwo : 0 < log 2 := log_pos one_lt_two
  let A := (s-1)*N*log 2
  let B := (s-1)*M*log 2 + log ρ
  have ha' : 0 ≤ A := mul_nonneg (mul_nonneg (sub_nonneg.mpr hs) (Nat.cast_nonneg _)) htwo.le
  let z (i : ℕ) := log (h i*ρ^(i+1)) - log (δ i)
  have hb := log_budget δ h ha hρ hs N M m r hm hr hδ hh
  apply le_min
  · exact (div_le_self (le_min (dp _).le (mul_pos (hp _) (pow_pos hρ _)).le)
      one_le_two).trans (min_le_left _ _)
  apply le_csInf
  · exact ⟨_,0,Nat.zero_le J,rfl⟩
  rintro _ ⟨i,hi,rfl⟩
  have hj : (i:ℝ) ≤ J := by exact_mod_cast (show i ≤ J from hi)
  have he : log (δ J/δ i*(h i*ρ^(i+1))) = log (δ J) + z i := by
    rw [log_mul (div_pos (dp _) (dp _)).ne' (mul_pos (hp _) (pow_pos hρ _)).ne',
      log_div (dp _).ne' (dp _).ne']
    unfold z
    ring
  rcases le_total 0 B with h | h
  · refine (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    apply (log_le_log_iff (half_pos (dp J)) (mul_pos (div_pos (dp _) (dp _))
      (mul_pos (hp _) (pow_pos hρ _)))).mp
    rw [he,log_div (dp J).ne' (by norm_num)]
    have hy : A+B*(i+1:ℝ) ≤ z i := (hb i).1
    linarith [hy,mul_nonneg h (by positivity : (0:ℝ) ≤ (i:ℝ)+1)]
  · refine (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    have ht := mul_le_mul_of_nonpos_left (add_le_add_left hj 1) h
    apply (log_le_log_iff (half_pos (mul_pos (hp _) (pow_pos hρ _))) (mul_pos
      (div_pos (dp _) (dp _)) (mul_pos (hp _) (pow_pos hρ _)))).mp
    rw [he,log_div (mul_pos (hp _) (pow_pos hρ _)).ne' (by norm_num)]
    have hx : z J ≤ A+B*(J+1:ℝ)+log 2 := (hb J).2
    have hy : A+B*(i+1:ℝ) ≤ z i := (hb i).1
    unfold z at hx
    linarith only [hx,ht,hy]

theorem large_step_floor (δ h : ℕ → ℝ) {a ρ s : ℝ} (ha : 0 < a)
    (hρ : 0 < ρ) (hs : 1 ≤ s) (N M : ℕ) (m r : ℕ → ℕ)
    (hm : ∀ i, m i = N+M*(i+1)) (hr : ∀ i, r i = ⌈s*(m i:ℝ)⌉₊)
    (hδ : ∀ i, δ i = a * (2:ℝ)^(-(r i:ℝ))) (hh : ∀ i, h i = a * (2:ℝ)^(-(m i:ℝ))) (hstep : 0 ≤ (s-1)*M*log 2 + log ρ) (J : ℕ) :
    retainedHistoryFloor δ h ρ J = δ J := by
  have dp (i : ℕ) : 0 < δ i := by rw [hδ]; positivity
  have hp (i : ℕ) : 0 < h i := by rw [hh]; positivity
  have htwo : 0 < log 2 := log_pos one_lt_two
  let A := (s-1)*N*log 2
  let B := (s-1)*M*log 2 + log ρ
  have ha' : 0 ≤ A := mul_nonneg (mul_nonneg (sub_nonneg.mpr hs) (Nat.cast_nonneg _)) htwo.le
  have hb := log_budget δ h ha hρ hs N M m r hm hr hδ hh
  apply retainedHistoryFloor_eq_boundary _ _ _ dp
  intro i
  apply (log_le_log_iff (dp _) (mul_pos (hp _) (pow_pos hρ _))).mp
  have hB : 0 ≤ B := hstep
  exact sub_nonneg.mp ((add_nonneg ha' (mul_nonneg hB (by positivity))).trans (hb i).1)

variable {d q k : ℕ} {Ω B : TopologicalSpace.Opens (E d)} {hd : 2 ≤ d}
    {C : StructuralConstants d B} {ell Λ ν : ℝ}
    {F : StrongFamily B k hd .nonnegative C ell Λ ν}
    {X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F}
    {G : PersistentHistoryConstants d k}

theorem PersistentPolynomialExtras.affine_minimum (Y : PersistentPolynomialExtras X G)
    {s : ℝ} (hs : 1 ≤ s) (N M : ℕ) (hm : ∀ i, Y.coarseLevel i = N+M*(i+1))
    (hr : ∀ i, Y.boundaryLevel i = ⌈s*(Y.coarseLevel i:ℝ)⌉₊) (J : ℕ) :
    G.minimumPrefactor / 2 * min (Y.boundaryScale J) (Y.coarseScale J * G.rho^(J+1)) ≤
      (F.stage J).minimum := by
  have h := affine_history_minimum _ _ Y.scaleUnit_pos G.rho_pos hs N M _ _ hm hr
    Y.boundary_eq Y.coarse_eq J
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left h G.minimumPrefactor_pos.le).trans (Y.fullHistoryMinimum J)

theorem PersistentPolynomialExtras.large_step_minimum (Y : PersistentPolynomialExtras X G)
    {s : ℝ} (hs : 1 ≤ s) (N M : ℕ) (hm : ∀ i, Y.coarseLevel i = N+M*(i+1))
    (hr : ∀ i, Y.boundaryLevel i = ⌈s*(Y.coarseLevel i:ℝ)⌉₊)
    (hstep : 0 ≤ (s-1)*M*log 2 + log G.rho) (J : ℕ) :
    G.minimumPrefactor * Y.boundaryScale J ≤ (F.stage J).minimum := by
  have h := Y.fullHistoryMinimum J
  rw [large_step_floor _ _ Y.scaleUnit_pos G.rho_pos hs N M _ _ hm hr
    Y.boundary_eq Y.coarse_eq hstep J] at h
  exact h
end RitzPk.Completion.Public
