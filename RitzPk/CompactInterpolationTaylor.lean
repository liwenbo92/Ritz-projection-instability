import RitzPk.Completion.Public.PolynomialTaylorExistence
import RitzPk.CompactInterpolationGeometry

/-!
# Simultaneous scalar Taylor estimates on an arbitrary convex cell

The highest derivative has a single ambient Lipschitz constant for the
fixed test function. A Taylor polynomial at any one point of a cell then
controls the function and its first derivative on the entire cell.
-/

noncomputable section
set_option autoImplicit false

namespace RitzPk.CompactInterpolation
open RitzMain.Analysis.Sobolev Set Metric Completion
open Completion.Public.PolynomialHistory.NodalImage
open TaylorConstruction JetEstimate
open scoped Classical Distributions NNReal

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {f : E d → ℝ}

theorem highest_lipschitz (u : TestFunction Ω ℝ ⊤) (k : ℕ) :
    ∃ L : ℝ≥0, LipschitzWith L (iteratedFDeriv ℝ k (u : E d → ℝ)) := by
  have hc : ContDiff ℝ 1 (iteratedFDeriv ℝ k (u : E d → ℝ)) :=
    u.contDiff.iteratedFDeriv_right
      (WithTop.coe_le_coe.mpr (show (1 : ℕ∞) + k ≤ ⊤ from le_top))
  exact ContDiff.lipschitzWith_of_hasCompactSupport
    (u.hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) k) hc one_ne_zero

theorem scalarTaylor (hk : 1 ≤ k) (hf : ContDiff ℝ k f)
    {L : ℝ≥0} (hL : LipschitzWith L (iteratedFDeriv ℝ k f))
    {S : Set (E d)} (hs : Convex ℝ S) (hb : Bornology.IsBounded S) (hne : S.Nonempty) :
    ∃ P : totalDegreeSpace d k, ∀ x ∈ S,
      ‖f x - P.val x‖ ≤ (L : ℝ) * diam S ^ (k+1) ∧
      ‖fderiv ℝ f x - fderiv ℝ P.val x‖ ≤ (L : ℝ) * diam S ^ k := by
  obtain ⟨z,hz⟩ := hne
  have hfm : model f z k ∈ totalDegreeSpace d k :=
    model_mem k f z (ContinuousLinearMap.id ℝ ℝ)
  have hp : ContDiff ℝ k (model f z k) := (PolynomialNodal.top_polynomial hfm).of_le le_top
  have hfc : ContDiffAt ℝ k f z := hf.contDiffAt
  have hm (j : ℕ) (hj : j ≤ k) : gap j (model f z k) f z = 0 := by
    rw [gap,model_jet hfc j hj,sub_self,norm_zero]
  have ht (x : E d) (hx : x ∈ S) : gap k (model f z k) f x ≤ (L : ℝ) * diam S := by
    rw [gap,model_constant hfc x,model_jet hfc k le_rfl,← dist_eq_norm]
    exact (hL.dist_le_mul z x).trans
      (mul_le_mul_of_nonneg_left (dist_le_diam_of_mem hb hz hx) L.coe_nonneg)
  have he := descend (q := k) hs hb hz L.coe_nonneg (model f z k) f
    (fun _ _ => hp.contDiffAt) (fun _ _ => hf.contDiffAt) hm ht
  refine ⟨⟨_,hfm⟩,?_⟩
  intro x hx
  constructor
  · have h := he 0 (Nat.zero_le k) x hx
    rw [gap_zero,Nat.sub_zero,norm_sub_rev] at h
    exact h
  · have h := he 1 hk x hx
    rw [gap_one,Nat.add_sub_cancel,norm_sub_rev] at h
    exact h

end RitzPk.CompactInterpolation
