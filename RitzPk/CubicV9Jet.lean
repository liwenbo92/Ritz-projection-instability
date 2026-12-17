import RitzPk.SuppliedRegular
noncomputable section
set_option autoImplicit false
namespace RitzPk.CubicV09
open RitzMain.Analysis.Sobolev Set Metric
open scoped Topology
variable {d : ℕ} (i : Fin d)

def axis : ℝ →ₗᵢ[ℝ] E d where
  toFun := EuclideanSpace.single i
  map_add' := by intro a b; ext j; by_cases h : j = i <;> simp [h]
  map_smul' := by intro a b; ext j; simp
  norm_map' := fun a => by simp

def pr : E d →L[ℝ] ℝ := EuclideanSpace.proj i

def cube (t : ℝ) := t^3

def X (s : ℝ) : E d → E d :=
  (s • ContinuousLinearMap.id ℝ (E d) : E d →L[ℝ] E d) +
    (fun x => s^2 • (axis i ∘ cube ∘ pr i) x)

theorem jet (s : ℝ) (x : E d) (j : ℕ) :
    ‖iteratedFDeriv ℝ (j+2) (X i s) x‖ =
    s^2 * ‖(↑(Nat.descFactorial 3 (j+2)) : ℝ) * (x i)^(3-(j+2))‖ := by
  let n := j+2
  let L := s • ContinuousLinearMap.id ℝ (E d)
  have hf : ContDiff ℝ n cube := contDiff_id.pow 3
  have hg := hf.comp (pr i).contDiff
  have hh := (axis i).contDiff.comp hg
  have hz : iteratedFDeriv ℝ (j+2) L x = 0 := by
    rw [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply]
    simp only [L.fderiv,
      iteratedFDeriv_succ_const]
    simp
  unfold X
  rw [iteratedFDeriv_add_apply L.contDiff.contDiffAt (hh.const_smul (s^2)).contDiffAt,
    hz,zero_add,iteratedFDeriv_const_smul_apply' hh.contDiffAt,norm_smul,
    Real.norm_of_nonneg (sq_nonneg s),
    (axis i).norm_iteratedFDeriv_comp_left hg.contDiffAt le_rfl,
    (pr i).iteratedFDeriv_comp_right hf x le_rfl]
  let A := iteratedFDeriv ℝ n cube (pr i x)
  have he : ‖A.compContinuousLinearMap (fun _ => pr i)‖ = ‖A‖ := by
    have hp : ‖pr i‖ ≤ 1 := (pr i).opNorm_le_bound zero_le_one fun y => by
      rw [one_mul]; exact PiLp.norm_apply_le y i
    apply le_antisymm
    · refine (A.norm_compContinuousLinearMap_le _).trans ?_
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hp)
    · have ht := (A.compContinuousLinearMap (fun _ => pr i)).le_opNorm (fun _ => axis i 1)
      have hi : pr i (axis i 1) = 1 := by
        change (EuclideanSpace.single i (1:ℝ)) i = 1
        simp
      simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,hi,
        LinearIsometry.norm_map,norm_one,Finset.prod_const_one,mul_one] at ht
      unfold A at *
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_eq_iteratedFDeriv]
      exact ht
  rw [he]
  unfold A cube
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_pow]
  rfl
end RitzPk.CubicV09
