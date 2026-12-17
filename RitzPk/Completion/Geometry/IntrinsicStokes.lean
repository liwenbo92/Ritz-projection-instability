import RitzPk.Completion.Geometry.IntrinsicStokesCancellation
import Mathlib.MeasureTheory.Group.Integral

/-!
# Exact integral cancellation on the path grid

Translate only the positive term in the first-coordinate difference.
Both translated and untranslated products are integrable because they
retain a compactly supported first-coordinate factor. The remaining
identity is the finite alternating cancellation proved separately.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Intrinsic
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators
variable {d : ℕ}

namespace Stokes

def unshifted (o : Fin d) (G : Fin d → E d → ℝ) (h : ℝ)
    (σ : Equiv.Perm (Fin d)) (x : E d) : ℝ :=
  weight o G h x σ * ∏ j ∈ tail o, base o G h x σ j

def shifted (o : Fin d) (G : Fin d → E d → ℝ) (h : ℝ)
    (σ : Equiv.Perm (Fin d)) (x : E d) : ℝ :=
  weight o G h x σ * ∏ j ∈ tail o, stokesStep G h x σ j

theorem weighted_integrable (o : Fin d) (G : Fin d → E d → ℝ) (h : ℝ)
    (σ : Equiv.Perm (Fin d)) (hc : Continuous (G o)) (hk : HasCompactSupport (G o))
    (F : Fin d → E d → ℝ) (hF : ∀ j, Continuous (F j)) :
    Integrable (fun x => weight o G h x σ * ∏ j ∈ tail o, F j x) := by
  have hw : Continuous (fun x => weight o G h x σ) := by
    unfold weight
    exact hc.mul continuous_const
  have hs : HasCompactSupport (fun x => weight o G h x σ) :=
    hk.mul_right (f' := fun _ => ((Equiv.Perm.sign σ : ℤ) : ℝ) / h)
  have hp : Continuous (fun x => ∏ j ∈ tail o, F j x) :=
    continuous_finsetProd (tail o) (fun j _ => hF j)
  exact (hw.mul hp).integrable_of_hasCompactSupport
    (hs.mul_right (f' := fun x => ∏ j ∈ tail o, F j x))

theorem unshifted_integrable (o : Fin d) (G : Fin d → E d → ℝ) (h : ℝ)
    (hc : ∀ j, Continuous (G j)) (hk : HasCompactSupport (G o))
    (σ : Equiv.Perm (Fin d)) : Integrable (unshifted o G h σ) := by
  unfold unshifted
  apply weighted_integrable o G h σ (hc o) hk (fun j x => base o G h x σ j)
  intro j
  unfold base diff
  exact (((hc j).comp ((continuous_id.add continuous_const).add continuous_const)).sub
    ((hc j).comp (continuous_id.add continuous_const))).div_const _

theorem shifted_integrable (o : Fin d) (G : Fin d → E d → ℝ) (h : ℝ)
    (hc : ∀ j, Continuous (G j)) (hk : HasCompactSupport (G o))
    (σ : Equiv.Perm (Fin d)) : Integrable (shifted o G h σ) := by
  unfold shifted
  apply weighted_integrable o G h σ (hc o) hk (fun j x => stokesStep G h x σ j)
  intro j
  unfold stokesStep
  exact (((hc j).comp (continuous_id.add continuous_const)).sub
    ((hc j).comp (continuous_id.add continuous_const))).div_const _

/-- The positive endpoint includes the first shift in every later factor.
Its elimination by translation is done only after proving integrability. -/
theorem first_difference {o : Fin d} (ho : ∀ j, o ≤ j)
    (G : Fin d → E d → ℝ) (h : ℝ) (σ : Equiv.Perm (Fin d)) (x : E d) :
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ j, stokesStep G h x σ j) =
      unshifted o G h σ (x+h • edge σ o) - shifted o G h σ x := by
  have htail : (∏ j ∈ tail o, base o G h (x+h • edge σ o) σ j) =
      ∏ j ∈ tail o, stokesStep G h x σ j := by
    apply Finset.prod_congr rfl
    intro j hj
    exact base_shift G h x σ (lt_of_le_of_ne (ho j) (Finset.mem_erase.mp hj).1.symm)
  have hfirst : stokesStep G h x σ o = (G o (x+h • edge σ o) - G o x) / h := by
    simp only [stokesStep,prefix_first σ ho,zero_add,smul_zero,add_zero,edge]
  unfold unshifted shifted
  rw [htail,← Finset.mul_prod_erase Finset.univ (stokesStep G h x σ) (Finset.mem_univ o),
    hfirst]
  unfold weight tail
  ring

theorem integral_cancel {o : Fin d} (ho : ∀ j, o ≤ j) (G : Fin d → E d → ℝ)
    (hc : ∀ i, Continuous (G i)) (hk : HasCompactSupport (G o)) (h : ℝ) :
    (∫ x : E d, ∑ σ : Equiv.Perm (Fin d),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j, stokesStep G h x σ j) = 0 := by
  let U := unshifted o G h
  let V := shifted o G h
  let W := fun (σ : Equiv.Perm (Fin d)) (x : E d) => U σ (x+h • edge σ o)
  have hu (σ) : Integrable (U σ) := unshifted_integrable o G h hc hk σ
  have hv (σ) : Integrable (V σ) := shifted_integrable o G h hc hk σ
  have hw (σ) : Integrable (W σ) :=
    (measurePreserving_add_right (volume : Measure (E d)) (h • edge σ o)).integrable_comp_of_integrable (hu σ)
  have he (x : E d) : (∑ σ : Equiv.Perm (Fin d),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j, stokesStep G h x σ j) =
      ∑ σ, (W σ x - V σ x) :=
    Finset.sum_congr rfl (fun σ _ => first_difference ho G h σ x)
  have hz (x : E d) : (∑ σ, (U σ x - V σ x)) = 0 := by
    simpa only [U,V,unshifted,shifted,mul_sub] using cancel ho G h x
  simp_rw [he]
  calc
    _ = ∑ σ, ∫ x, W σ x - V σ x :=
      integral_finsetSum Finset.univ (fun σ _ => (hw σ).sub (hv σ))
    _ = ∑ σ, ∫ x, U σ x - V σ x := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [integral_sub (hw σ) (hv σ),integral_sub (hu σ) (hv σ)]
      exact congrArg (fun t => t - ∫ x, V σ x)
        (integral_add_right_eq_self (μ := volume) (U σ) (h • edge σ o))
    _ = ∫ x, ∑ σ, (U σ x - V σ x) :=
      (integral_finsetSum Finset.univ (fun σ _ => (hu σ).sub (hv σ))).symm
    _ = 0 := by simp only [hz,integral_zero]

end Stokes

/-- The integrated discrete determinant vanishes at every step size.
Only the first component actually needs compact support. -/
theorem integral_stokes_zero (hd : 0 < d) (G : Fin d → E d → ℝ)
    (hc : ∀ i, Continuous (G i)) (hk : ∀ i, HasCompactSupport (G i)) (h : ℝ) :
    (∫ x : E d, ∑ σ : Equiv.Perm (Fin d),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j, stokesStep G h x σ j) = 0 := by
  let o : Fin d := ⟨0,hd⟩
  have ho : ∀ j, o ≤ j := fun j => Nat.zero_le j.val
  exact Stokes.integral_cancel ho G hc (hk o) h

end RitzPk.Completion.Geometry.Intrinsic
