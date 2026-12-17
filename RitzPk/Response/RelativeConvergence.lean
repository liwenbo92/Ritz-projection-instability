import RitzPk.Response.ResponseLimit

/-! Finite-dimensional relative convergence without invoking continuity
of matrix inversion. Use a positive lower form, its finite dual inverse,
and finitely many matrix coefficients. H §3.2. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open Filter
open scoped BigOperators Topology
variable {X : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]

theorem action_cauchy_sq (L : RealAction X) (hs : actionSymmetric L) (hp : actionPSD L) (x y : X) :
    (L x y)^2 ≤ L x x * L y y := by
  by_cases hz : L y y = 0
  · have hzero : L y x = 0 := by
      apply variation_linear_zero (hp x)
      intro t
      have h := hp (y+t•x)
      rw [action_expand L hs,hz,zero_add] at h
      exact h
    rw [hs x y,hzero,hz]; simp
  · have hy : 0 < L y y := lt_of_le_of_ne (hp y) (Ne.symm hz)
    have h := hp (x+(-(L x y)/(L y y))•y)
    rw [action_expand L hs] at h
    have he : L x x + 2*(-(L x y)/L y y)*L x y + (-(L x y)/L y y)^2*L y y =
        (L x x*L y y-(L x y)^2)/L y y := by field_simp [hz] <;> ring
    rw [he] at h
    linarith [(le_div_iff₀ hy).mp h]

section Basis
variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ X) (L : RealAction X) (hL : actionPositive L)

def coordinateRiesz (i : ι) : X := (positiveActionEquiv L hL).symm (b.coord i)

def coordinateBudget (i : ι) : ℝ := L (coordinateRiesz b L hL i) (coordinateRiesz b L hL i)

theorem coordinateRiesz_pairing (i : ι) (x : X) : L (coordinateRiesz b L hL i) x = b.repr x i := by
  have h := (positiveActionEquiv L hL).apply_symm_apply (b.coord i)
  exact congrArg (fun f : Module.Dual ℝ X => f x) h

theorem coordinateBudget_nonneg (i : ι) : 0 ≤ coordinateBudget b L hL i := actionPositive_psd L hL _

theorem coordinate_sq_bound (hs : actionSymmetric L) (i : ι) (x : X) :
    (b.repr x i)^2 ≤ coordinateBudget b L hL i * L x x := by
  simpa only [coordinateRiesz_pairing b L hL,coordinateBudget] using
    action_cauchy_sq L hs (actionPositive_psd L hL) (coordinateRiesz b L hL i) x

def coordinateTotal : ℝ := 1 + ∑ i, ∑ j, (coordinateBudget b L hL i+coordinateBudget b L hL j)/2

theorem coordinateTotal_pos : 0 < coordinateTotal b L hL := by
  unfold coordinateTotal
  have h := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => div_nonneg (add_nonneg (coordinateBudget_nonneg b L hL i)
      (coordinateBudget_nonneg b L hL j)) (by norm_num : (0:ℝ) ≤ 2)))
  linarith

theorem action_basis_expand (D : RealAction X) (x : X) :
    D x x = ∑ i, ∑ j, (b.repr x i)*(b.repr x j)*D (b i) (b j) := by
  classical
  conv_lhs => rw [← b.sum_repr x]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Every matrix coefficient is bounded by δ in absolute value. The
resulting whole-form error is relative to the positive form L. -/
theorem action_basis_bound (hs : actionSymmetric L) (D : RealAction X) (δ : ℝ) (hδ : 0 ≤ δ)
    (hD : ∀ i j, |D (b i) (b j)| ≤ δ) (x : X) :
    D x x ≤ δ*coordinateTotal b L hL * L x x := by
  classical
  have hx := actionPositive_psd L hL x
  have hterm (i j : ι) : (b.repr x i)*(b.repr x j)*D (b i) (b j) ≤
      δ*((coordinateBudget b L hL i+coordinateBudget b L hL j)/2)*L x x := by
    have hi := coordinate_sq_bound b L hL hs i x
    have hj := coordinate_sq_bound b L hL hs j x
    have hprod : |b.repr x i| * |b.repr x j| ≤
        ((coordinateBudget b L hL i+coordinateBudget b L hL j)/2)*L x x := by
      have hsq := sq_nonneg (|b.repr x i| - |b.repr x j|)
      rw [sub_sq,sq_abs,sq_abs] at hsq
      nlinarith
    calc
      _ ≤ |(b.repr x i)*(b.repr x j)*D (b i) (b j)| := le_abs_self _
      _ = |b.repr x i| * |b.repr x j| * |D (b i) (b j)| := by rw [abs_mul,abs_mul]
      _ ≤ |b.repr x i| * |b.repr x j| * δ := mul_le_mul_of_nonneg_left (hD i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hprod hδ
        linarith only [h, show (δ*((coordinateBudget b L hL i+coordinateBudget b L hL j)/2)*L x x) =
          (((coordinateBudget b L hL i+coordinateBudget b L hL j)/2)*L x x)*δ by ring]
  rw [action_basis_expand b D]
  calc
    _ ≤ ∑ i, ∑ j, δ*((coordinateBudget b L hL i+coordinateBudget b L hL j)/2)*L x x :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm i j))
    _ = δ*(coordinateTotal b L hL-1)*L x x := by
      simp only [coordinateTotal,add_sub_cancel_left,Finset.sum_mul,Finset.mul_sum]
    _ ≤ _ := by nlinarith [mul_nonneg hδ hx]
end Basis

namespace ResponseFrame
variable {H I : Type*} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [Fintype I]
variable (F : ResponseFrame H X I)

theorem relativeLimitGate : F.RelativeLimitGate := by
  classical
  let b := Module.finBasis ℝ X
  let L := F.lower
  have hL : actionPositive L := F.response_positive 0 zeroPSD
  have hLs : actionSymmetric L := F.response_symm 0 zeroSymm zeroPSD
  let K := coordinateTotal b L hL
  have hK : 0 < K := coordinateTotal_pos b L hL
  intro ε hε
  let δ := ε/K
  have hδ : 0 < δ := div_pos hε hK
  have hnear (i j : Fin (Module.finrank ℝ X)) : ∀ᶠ n : ℕ in atTop,
      |F.limitForm (b i) (b j)-F.iterateForms n (b i) (b j)| < δ := by
    have ht := actionLimitPair_tendsto F.iterateForms F.iterate_symm F.iterateForms_tendsto (b i) (b j)
    have hc : Tendsto (fun _ : ℕ => F.limitForm (b i) (b j)) atTop
        (𝓝 (F.limitForm (b i) (b j))) := tendsto_const_nhds
    have hz := (hc.sub ht).abs
    change Tendsto (fun n => |F.limitForm (b i) (b j)-F.iterateForms n (b i) (b j)|) atTop
      (𝓝 |F.limitForm (b i) (b j)-F.limitForm (b i) (b j)|) at hz
    rw [sub_self, abs_zero] at hz
    exact hz.eventually (gt_mem_nhds hδ)
  have hall : ∀ᶠ n : ℕ in atTop, ∀ i j : Fin (Module.finrank ℝ X),
      |F.limitForm (b i) (b j)-F.iterateForms n (b i) (b j)| < δ :=
    eventually_all.mpr (fun i => eventually_all.mpr (hnear i))
  obtain ⟨n,hn,hclose⟩ := ((eventually_ge_atTop (1:ℕ)).and hall).exists
  refine ⟨n,?_⟩
  intro x
  have hbound := action_basis_bound b L hL hLs (F.limitForm-F.iterateForms n) δ hδ.le
    (fun i j => (hclose i j).le) x
  have hδK : δ*K = ε := div_mul_cancel₀ ε hK.ne'
  change F.limitForm x x-F.iterateForms n x x ≤ δ*K*L x x at hbound
  rw [hδK] at hbound
  have hLAn : L x x ≤ F.iterateForms n x x := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact (F.iterate_bounds m).1 x
  change F.limitForm x x ≤ (1+ε)*F.iterateForms n x x
  nlinarith [mul_le_mul_of_nonneg_left hLAn hε.le]

/-- Actual finite-dimensional stationary response candidate. No supplied
relative-limit hypothesis remains. The physical frame producer is still
an explicit premise, as required by H §3. -/
def stationaryResponse : F.FixedResponse := F.fixedOfRelativeLimit F.relativeLimitGate

/-- Positive lower form dominates the stationary one by a strict positive
fraction: use finitely many coefficients and the same coordinate budget. -/
theorem stationaryFloor_exists : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
    ∀ x, (1-θ)*F.stationaryResponse.S x x ≤ F.lower x x := by
  classical
  let b := Module.finBasis ℝ X
  let S := F.stationaryResponse.S
  let L := F.lower
  have hL : actionPositive L := F.response_positive 0 zeroPSD
  have hLs : actionSymmetric L := F.response_symm 0 zeroSymm zeroPSD
  let δ : ℝ := 1+∑ i, ∑ j, |S (b i) (b j)|
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hentry (i j : Fin (Module.finrank ℝ X)) : |S (b i) (b j)| ≤ δ := by
    have h₁ := Finset.single_le_sum (fun l (_ : l ∈ Finset.univ) => abs_nonneg (S (b i) (b l))) (Finset.mem_univ j)
    have h₂ := Finset.single_le_sum (fun l (_ : l ∈ Finset.univ) => Finset.sum_nonneg (fun a (_ : a ∈ Finset.univ) => abs_nonneg (S (b l) (b a)))) (Finset.mem_univ i)
    dsimp [δ]; linarith
  let K := δ*coordinateTotal b L hL+1
  have hK : 1 < K := by dsimp [K]; linarith [mul_pos hδ (coordinateTotal_pos b L hL)]
  let θ := 1-1/K
  refine ⟨θ,?_,?_,?_⟩
  · have hh : 1 / K < 1 := (div_lt_iff₀ (by linarith : 0 < K)).mpr
      (by simpa only [one_mul] using hK)
    dsimp [θ]
    linarith
  · dsimp [θ]; linarith [one_div_pos.mpr (by linarith : 0 < K)]
  · intro x
    have h := action_basis_bound b L hL hLs S δ hδ.le hentry x
    have h' : S x x ≤ K*L x x := by dsimp [K]; nlinarith [actionPositive_psd L hL x]
    change (1-θ)*S x x ≤ L x x
    have ht : 1-θ = 1/K := by dsimp [θ]; ring
    rw [ht,one_div,mul_comm,← div_eq_mul_inv]
    exact (div_le_iff₀ (by linarith : 0 < K)).mpr (by linarith)
end ResponseFrame
end RitzPk
