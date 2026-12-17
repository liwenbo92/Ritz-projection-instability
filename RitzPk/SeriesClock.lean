import RitzPk.LocalizedCertificate
import RitzPk.Completion.Public.RegularPhysicalGrid
import RitzPk.CanonicalRate

/-!
# Physical estimates for a fixed slope

The outside dyadic similarity uses the slope M. The inner generation
number J starts at one and the chosen contraction is that of the source,
independent of the auxiliary depth used for the dual.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzMain.Geometry.Collar
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open RitzPk.Completion.Geometry.PersistentReference
open Set Metric MeasureTheory
open scoped Classical

variable {n k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {S : EnclosedSeed (n+1) k} {hk : 0 < k} {K : S.CanonicalInputs hk}
  {H : PersistentHistoryConstants (n+1) k}

open PersistentFrozen GridLedger
open scoped Distributions

variable {s g : ℕ} {W : Levels 1 (fun t => t^1) s g} {A : Calibration H Ω}

theorem Ready.physical_norm (S : Ready H (Calibration.base H) s g)
    (hd : 3 ≤ n+1) (j : ℕ) {e : ℝ} (he : 0 ≤ e)
    (hs : e^2 ≤ A.structural.sourceEnergy^2 * dyadic (W.m j)^((n+1)-2) *
      Calibration.base H^j) :
    e ≤ 2*A.structural.sourceEnergy * (1/2:ℝ)^(j+1) := by
  rw [pow_succ,show 2*A.structural.sourceEnergy*((1/2:ℝ)^j*(1/2)) =
    A.structural.sourceEnergy*(1/2:ℝ)^j by ring]
  apply energy_norm_finish _ _ he A.structural.sourceEnergy_nonneg j
  have hu : dyadic (W.m j) ≤ 1 := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hpow : dyadic (W.m j)^((n+1)-2) ≤ dyadic (g*j) := by
    have h : dyadic (W.m j)^((n+1)-2) ≤ dyadic (W.m j) := by
      simpa only [pow_one] using pow_le_pow_of_le_one (dyadic_pos _).le hu (by omega : 1 ≤ (n+1)-2)
    exact h.trans (dyadic_le_of_le ((Nat.le_add_left _ _).trans (W.lower j)))
  calc
    _ ≤ _ := hs
    _ ≤ A.structural.sourceEnergy^2 * dyadic (g*j)*Calibration.base H^j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (sq_nonneg _))
        (pow_nonneg S.beta_nonneg _)
    _ = A.structural.sourceEnergy^2 * (dyadic g*Calibration.base H)^j := by
      simp only [mul_pow,dyadic,pow_mul,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg (dyadic_pos _).le S.beta_nonneg) S.decay j) (sq_nonneg _)

def outerRate (H : PersistentHistoryConstants (n+1) k) (M : ℕ) : ℝ :=
  (2:ℝ)^M / H.catalogue.ratio

theorem outer_gate (h : H.seed.SourceRate H.degreePositive H.catalogue) (M : ℕ) :
    H.catalogue.growth^2 < outerRate H M := by
  apply h.gate.trans_le
  rw [outerRate,div_eq_mul_inv]
  exact le_mul_of_one_le_left (inv_pos.mpr H.catalogue.ratio_pos).le
    (one_le_pow₀ (by norm_num))

theorem outer_gt_one (h : H.seed.SourceRate H.degreePositive H.catalogue) (M : ℕ) :
    1 < outerRate H M :=
  (one_lt_pow₀ H.catalogue.growth_gt_one (by decide : 2 ≠ 0)).trans (outer_gate h M)

theorem scale_difference {r : ℝ} (hr : 0 < r) (c x y : E (n+1)) :
    dist (r⁻¹ • (x-c)) (r⁻¹ • (y-c)) = r⁻¹ * dist x y := by
  rw [dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),dist_eq_norm]

theorem dilation_cost (N M j : ℕ) (η L t : ℝ) :
    L * (t⁻¹)^(j+1) * (dyadic (coarse N M j) * η)⁻¹ =
      L * (2:ℝ)^N * η⁻¹ * ((2:ℝ)^M / t)^(j+1) := by
  rw [coarse,dyadic,one_div,inv_pow (2:ℝ),mul_inv,inv_inv,pow_add (2:ℝ) N,pow_mul,
    div_eq_mul_inv,mul_pow]
  ring

theorem physical_lipschitz {N M : ℕ} (h : H.seed.SourceRate H.degreePositive H.catalogue)
    (clock : W.m = coarse N M) (C : ℕ → E (n+1))
    (w : ℕ → E (n+1) → ℝ)
    (hw : ∀ j x, w j x = (H.catalogue.input (j+1)).w
      ((dyadic (W.m j) * A.η)⁻¹ • (x - C j))) :
    ∃ L : ℝ, 0 < L ∧ ∀ j x y,
      |w j x - w j y| ≤ L * (outerRate H M)^(j+1) * dist x y := by
  obtain ⟨L,hL,hLip⟩ := h.lip
  refine ⟨L * (2:ℝ)^N * A.η⁻¹, mul_pos (mul_pos hL (by positivity)) (inv_pos.mpr A.η_pos),?_⟩
  intro j x y
  rw [hw,hw]
  refine (hLip (j+1) _ _).trans ?_
  rw [scale_difference (A.scale_pos (W.m j)),← mul_assoc,clock,dilation_cost]
  exact le_rfl

end RitzPk.Completion.Public.PolynomialHistory
