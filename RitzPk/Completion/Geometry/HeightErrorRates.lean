import RitzPk.Completion.Geometry.HeightErrorBounds
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev Set Filter Metric
open scoped Topology BigOperators

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

namespace SurfaceP1Hierarchy
variable (Q : SurfaceP1Hierarchy D)

/-- Finite telescoping of the actual uniform errors. Keeping the final
error term makes the later use of uniform convergence explicit. -/
theorem interpolationError_finite_tail
    (hD : Bornology.IsBounded (D : Set (E d)))
    (b : E d → ℝ) (hb : ContinuousOn b (frontier (D : Set (E d)))) (m N : ℕ) :
    Q.interpolationError b m ≤ Q.interpolationError b (m+N)+
      ∑ r ∈ Finset.range N, Q.surplus b (m+r) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hstep := Q.interpolationError_step hD b hb (m+N)
    rw [Finset.sum_range_succ]
    have hindex : m+(N+1) = (m+N)+1 := by omega
    rw [hindex]
    linarith

/-- A geometric bound for the actual surpluses bounds the actual error.
The standard geometric series is reused from Mathlib. No irregular
best-error sequence is substituted for a summable surplus bound. -/
theorem interpolationError_le_geometric_surplus
    (hD : Bornology.IsBounded (D : Set (E d)))
    (b : E d → ℝ) (hb : ContinuousOn b (frontier (D : Set (E d))))
    (C theta : ℝ) (hC : 0 ≤ C) (htheta : 0 ≤ theta) (htheta1 : theta < 1)
    (hbound : ∀ j, Q.surplus b j ≤ C*theta^j) (m : ℕ) :
    Q.interpolationError b m ≤ C*theta^m/(1-theta) := by
  have hsum (N : ℕ) :
      (∑ r ∈ Finset.range N, Q.surplus b (m+r)) ≤ C*theta^m/(1-theta) := by
    calc
      (∑ r ∈ Finset.range N, Q.surplus b (m+r)) ≤
          ∑ r ∈ Finset.range N, C*theta^(m+r) :=
        Finset.sum_le_sum (fun r _ => hbound (m+r))
      _ = (C*theta^m)*(∑ r ∈ Finset.range N, theta^r) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r hr
        rw [pow_add]
        ring
      _ ≤ (C*theta^m)*(1-theta)⁻¹ :=
        mul_le_mul_of_nonneg_left
          (sum_le_hasSum (Finset.range N) (fun r _ => pow_nonneg htheta r)
            (hasSum_geometric_of_lt_one htheta htheta1))
          (mul_nonneg hC (pow_nonneg htheta m))
      _ = C*theta^m/(1-theta) := by rw [div_eq_mul_inv]
  have hshift : Tendsto (fun N : ℕ => m+N) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_add_left N m) tendsto_id
  have hlimit : Tendsto
      (fun N => Q.interpolationError b (m+N)+C*theta^m/(1-theta)) atTop
      (𝓝 (C*theta^m/(1-theta))) := by
    simpa only [zero_add] using!
      ((Q.interpolationError_tendsto_zero b hb).comp hshift).add_const
        (C*theta^m/(1-theta))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlimit
    (Eventually.of_forall (fun N =>
      (Q.interpolationError_finite_tail hD b hb m N).trans
        (add_le_add le_rfl (hsum N))))

/-- Exact conversion of the original real-power rate into one geometric
sequence. The rate is valid for every positive real exponent. -/
theorem heightScale_power_geometric (s : ℝ) (m : ℕ) :
    (heightScale m)^s = ((1/2 : ℝ)^s)^m := by
  exact (Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 1/2) s m).symm

/-- The three literal quantities have equivalent positive-power rates.
This supplies the original D-HEIGHT-SURPLUS-RATES body without adding
a Lipschitz endpoint claim or an irregular-tail comparison. -/
theorem power_rate_equivalence (hD : Bornology.IsBounded (D : Set (E d)))
    (hne : (D : Set (E d)).Nonempty) (hd : 0 < d)
    (b : E d → ℝ) (hb : ContinuousOn b (frontier (D : Set (E d))))
    (s : ℝ) (hs : 0 < s) :
    (Q.PowerRate (Q.bestError b) s ↔ Q.PowerRate (Q.interpolationError b) s) ∧
    (Q.PowerRate (Q.interpolationError b) s ↔ Q.PowerRate (Q.surplus b) s) := by
  have comparison := Q.best_error_comparison hD hne hd b hb
  have htheta : 0 < (1/2 : ℝ)^s := Real.rpow_pos_of_pos (by norm_num) s
  have htheta1 : (1/2 : ℝ)^s < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hs
  constructor
  · constructor
    · rintro ⟨C, hC, hbound⟩
      refine ⟨2*C, by positivity, ?_⟩
      intro m
      calc
        Q.interpolationError b m ≤ 2*Q.bestError b m := (comparison m).2.2
        _ ≤ 2*(C*(heightScale m)^s) := mul_le_mul_of_nonneg_left (hbound m) (by norm_num)
        _ = (2*C)*(heightScale m)^s := by ring
    · rintro ⟨C, hC, hbound⟩
      exact ⟨C, hC, fun m => (comparison m).2.1.trans (hbound m)⟩
  · constructor
    · rintro ⟨C, hC, hbound⟩
      refine ⟨2*C, by positivity, ?_⟩
      intro m
      have hnext : (heightScale (m+1))^s ≤ (heightScale m)^s := by
        rw [heightScale_power_geometric, heightScale_power_geometric, pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg htheta.le m) htheta1.le
      calc
        Q.surplus b m ≤ Q.interpolationError b m+Q.interpolationError b (m+1) :=
          Q.surplus_le_errors hD b hb m
        _ ≤ C*(heightScale m)^s+C*(heightScale (m+1))^s :=
          add_le_add (hbound m) (hbound (m+1))
        _ ≤ C*(heightScale m)^s+C*(heightScale m)^s :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hnext hC.le)
        _ = (2*C)*(heightScale m)^s := by ring
    · rintro ⟨C, hC, hbound⟩
      refine ⟨C/(1-(1/2 : ℝ)^s), div_pos hC (sub_pos.mpr htheta1), ?_⟩
      intro m
      have hgeom : ∀ j, Q.surplus b j ≤ C*((1/2 : ℝ)^s)^j := by
        intro j
        simpa only [heightScale_power_geometric] using hbound j
      calc
        Q.interpolationError b m ≤ C*((1/2 : ℝ)^s)^m/(1-(1/2 : ℝ)^s) :=
          Q.interpolationError_le_geometric_surplus hD b hb C _ hC.le htheta.le htheta1 hgeom m
        _ = (C/(1-(1/2 : ℝ)^s))*(heightScale m)^s := by
          rw [heightScale_power_geometric]
          ring

end SurfaceP1Hierarchy

/-- The original- and shifted-height gap, pointwise. -/
theorem contracting_shift_gap (b q e A C : ℝ) (he : 0 ≤ e)
    (herror : |b-q| ≤ C*e) :
    (A-C)*e ≤ b-(q-A*e) ∧ b-(q-A*e) ≤ (A+C)*e := by
  have h := abs_le.mp herror
  constructor <;> nlinarith

/-- Both consecutive interpolation errors enter the height increment. -/
theorem contracting_shift_increment (b q q' e e' A C θ : ℝ)
    (he : 0 ≤ e) (he' : 0 ≤ e') (hC : 0 ≤ C) (hAC : 0 ≤ A+C)
    (hcontract : e' ≤ θ*e)
    (herror : |b-q| ≤ C*e) (herror' : |b-q'| ≤ C*e') :
    (A*(1-θ)-C*(1+θ))*e ≤ (q'-A*e')-(q-A*e) := by
  have h := abs_le.mp herror
  have h' := abs_le.mp herror'
  have hmul := mul_le_mul_of_nonneg_left hcontract hAC
  nlinarith

theorem surplus_shift_gap (b q S H A : ℝ) (herror : |b-q| ≤ S) :
    S+A*H^2 ≤ b-(q-2*S-A*H^2) ∧
    b-(q-2*S-A*H^2) ≤ 3*S+A*H^2 := by
  have h := abs_le.mp herror
  constructor <;> nlinarith

/-- S_m=d_m+S_(m+1) and H_(m+1)=H_m/2 give the exact 3/4 safety term. -/
theorem surplus_shift_increment (q q' S S' δ H A : ℝ)
    (htail : S = δ+S') (hstep : |q'-q| ≤ δ) :
    δ+(3/4 : ℝ)*A*H^2 ≤
      (q'-2*S'-A*(H/2)^2)-(q-2*S-A*H^2) := by
  have h := (abs_le.mp hstep).1
  nlinarith

/-- A>2 C_ext/c_clr+1 safely dominates the sum of BOTH secant errors. -/
theorem two_secant_safety (A Cext cclr H : ℝ)
    (hC : 0 ≤ Cext) (hc : 0 < cclr) (hH : 0 < H)
    (hA : 2*Cext/cclr+1 < A) :
    Cext*(H^2+(H/2)^2) < cclr*((3/4 : ℝ)*A*H^2) := by
  have hAc : 2*Cext+cclr < A*cclr := by
    have h := (div_lt_iff₀ hc).mp (show 2*Cext/cclr < A-1 by linarith)
    nlinarith
  have hs : (5/4 : ℝ)*Cext < (3/4 : ℝ)*A*cclr := by nlinarith
  have hprod := mul_lt_mul_of_pos_right hs (sq_pos_of_pos hH)
  nlinarith

/-- A quantitative separating-height margin for selected best errors;
the geometry uses c_clr*margin, while the two secant errors cost
C_ext*(1+theta)*e. -/
theorem selected_shift_safety (A Cext cclr θ e : ℝ)
    (hc : 0 < cclr) (hθ : θ < 1) (he : 0 < e)
    (hA : (1+θ)/(1-θ)*(2+Cext/cclr) < A) :
    Cext*(1+θ)*e < cclr*(A*(1-θ)-2*(1+θ))*e := by
  have hden : 0 < 1-θ := by linarith
  have hmul := mul_lt_mul_of_pos_right hA (mul_pos hc hden)
  have hid : ((1+θ)/(1-θ)*(2+Cext/cclr))*(cclr*(1-θ)) =
      (1+θ)*(2*cclr+Cext) := by
    field_simp [ne_of_gt hc, ne_of_gt hden]
    <;> ring
  rw [hid] at hmul
  have hcoef : Cext*(1+θ) < cclr*(A*(1-θ)-2*(1+θ)) := by nlinarith
  exact mul_lt_mul_of_pos_right hcoef he

/-- A selected background can repeat when amplifier thresholds repeat.
Strict closure inclusion is only transferred when the selected index
increases.  No mesh or full-space refinement occurs in this lemma. -/
theorem repeated_background_domains
    (D : ℕ → TopologicalSpace.Opens (E d))
    (hD : Monotone D)
    (hstrict : ∀ i j, i < j → closure (D i : Set (E d)) ⊆ (D j : Set (E d)))
    (index : ℕ → ℕ) (hindex : Monotone index) :
    Monotone (fun J => D (index J)) ∧
      ∀ i j, index i < index j →
        closure (D (index i) : Set (E d)) ⊆ (D (index j) : Set (E d)) := by
  exact ⟨hD.comp hindex, fun i j h => hstrict (index i) (index j) h⟩

end RitzPk.Completion.Geometry
