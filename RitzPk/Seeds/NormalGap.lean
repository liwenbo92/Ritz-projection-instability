import RitzPk.Seeds.PhysicalFrame
import RitzPk.Response.RelativeConvergence

noncomputable section
set_option autoImplicit false
namespace RitzPk
open scoped BigOperators
variable {H X ι : Type*} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
  [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] [Fintype ι]
namespace ResponseFrame
variable (F : ResponseFrame H X ι) (S : F.FixedResponse)

theorem cheapRoot_of_trial (e : X) (v : H) (C₀ : ℝ)
    (hr : F.root v = e) (htrial : F.bare v v ≤ C₀)
    (hchild : ∀ i, F.child i v = (1/2:ℝ) • e)
    (hweights : ∑ i, F.weight i = 3) : S.S e e ≤ 4*C₀ := by
  have h := (F.lift_minimizes S.S S.symm S.psd e).2 v hr
  change F.response S.S S.psd e e ≤ F.loaded S.S v v at h
  rw [S.fixed,F.loaded_apply] at h
  simp_rw [hchild,map_smul,LinearMap.smul_apply,smul_eq_mul] at h
  have he : (∑ i, F.weight i*((1/2:ℝ)*((1/2:ℝ)*S.S e e))) = 3/4*S.S e e := by
    rw [← Finset.sum_mul,hweights]; ring
  linarith

/-- Exact Cauchy bound on a finite weighted sum in the varying S norm,
proved by expanding the weighted variance. -/
theorem weighted_action_sum_le (A : RealAction X) (hA : actionSymmetric A) (hp : actionPSD A)
    (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (v : ι → X) :
    A (∑ i, r i • v i) (∑ i, r i • v i) ≤ (∑ i, r i)*(∑ i, r i*A (v i) (v i)) := by
  classical
  have hterm (i j : ι) : 2*A (v i) (v j) ≤ A (v i) (v i)+A (v j) (v j) := by
    have h := hp (v i-v j)
    simp only [map_sub,LinearMap.sub_apply,hA (v j) (v i)] at h
    linarith
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum
    (fun j (_ : j ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hterm i j) (mul_nonneg (hr i) (hr j))))
  have hleft : 2*A (∑ i, r i • v i) (∑ i, r i • v i) = ∑ i, ∑ j, r i*r j*(2*A (v i) (v j)) := by
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i hi; apply Finset.sum_congr rfl; intro j hj
    rw [hA (v j) (v i)]
    ring
  have hright : (∑ i, ∑ j, r i*r j*(A (v i) (v i)+A (v j) (v j))) =
      2*((∑ i, r i)*(∑ i, r i*A (v i) (v i))) := by
    simp only [mul_add,Finset.sum_add_distrib]
    -- Exchange the two finite sums for the first diagonal term.
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j => r i*r j*A (v i) (v i))]
    rw [Finset.sum_mul,two_mul]
    simp only [Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;>
      apply Finset.sum_congr rfl <;> intro j hj <;> ring
  rw [← hleft,hright] at hsum
  linarith

theorem aggregate_energy_bound (hweights : ∑ i, F.weight i = 3) (x : X) :
    S.S (childSum (F.transfer S) F.weight x) (childSum (F.transfer S) F.weight x) ≤ 3*S.S x x := by
  have h := weighted_action_sum_le S.S S.symm S.psd F.weight F.weightNonneg (fun i => F.transfer S i x)
  rw [hweights] at h
  have he := F.fixed_energy S x
  have hn := actionPositive_psd _ F.barePos (F.lift S.S S.psd x)
  have hle : (∑ i, F.weight i*S.S (F.transfer S i x) (F.transfer S i x)) ≤ S.S x x := by linarith
  have h' := h.trans (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 3))
  simpa [childSum,LinearMap.sum_apply,LinearMap.smul_apply] using h'
end ResponseFrame

/-- From the fixed material separator and the exact stationary identity,
obtain the small row in the varying energy norm. No spectral conclusion
from this alone: a uniform operator norm and determinant/root argument
are required. -/
theorem normalResidual_row (N : RealAction H) (A : H →ₗ[ℝ] X) (U : X →ₗ[ℝ] H)
    (M : Module.End ℝ X) (S : RealAction X) (f : X →ₗ[ℝ] ℝ) (W h Cf : ℝ) (hCf : 0 ≤ Cf)
    (hsep : ∀ v, (f (A v))^2 ≤ Cf*N v v)
    (hidentity : ∀ x, A (U x) = M x-W • x)
    (hnormal : ∀ x, N (U x) (U x) ≤ h*S x x) (x : X) :
    (f (M x-W • x))^2 ≤ Cf*h*S x x := by
  rw [← hidentity]
  exact (hsep (U x)).trans (by nlinarith [mul_le_mul_of_nonneg_left (hnormal x) hCf])

theorem positivePullback_not_constant_one {Y : Type*} (f : Y → ℝ) (K : Set Y)
    (T : ι → Y → Y) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hmap : ∀ i x, x ∈ K → T i x ∈ K) (x : Y) (hx : x ∈ K) (hmax : ∀ y ∈ K, f y ≤ f x) :
    ¬ (∀ y ∈ K, (∑ i, r i*f (T i y))-(∑ i, r i)*f y = 1) := by
  intro he
  have hsum : (∑ i, r i*f (T i x)) ≤ ∑ i, r i*f x :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hmax _ (hmap i x hx)) (hr i)
  rw [← Finset.sum_mul] at hsum
  linarith [he x hx]
end RitzPk
