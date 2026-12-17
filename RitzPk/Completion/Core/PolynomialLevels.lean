import RitzPk.Completion.Core.PolynomialCriticalClock
import RitzPk.Completion.Core.FavorableHistory
import RitzPk.Geometry.LinearClocks

/-!
# One scalar interface for matched volume refinements

The functions m and r label actual coarse and boundary refinements. The
interface carries no Ritz projection and asks for no grading on meshes.
The unit of length is absorbed into the fixed chart and diameter constants.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open AvailableScales RitzMain.Analysis.ScaleSelection Filter
open scoped Topology

structure Levels (q : ℕ) (err : ℝ → ℝ) (start gap : ℕ) where
  m : ℕ → ℕ
  r : ℕ → ℕ
  ready : start ≤ m 0
  before : ∀ i, m i ≤ r i
  step : ∀ i, m i + gap ≤ m (i+1)
  dominates : ∀ i, m (i+1) + r i ≤ m i + r (i+1)
  linear : ∃ L : ℝ, 0 ≤ L ∧ ∀ i, (r i : ℝ) ≤ L*(1+(i : ℝ))
  interpolation : ∀ i, err (dyadic (r i)) ≤ dyadic (m i)^q

variable {q start gap : ℕ} {err : ℝ → ℝ}

namespace Levels
variable (W : Levels q err start gap)

theorem lower (i : ℕ) : start + gap*i ≤ W.m i := by
  induction i with
  | zero => simpa using W.ready
  | succ i h =>
    rw [Nat.mul_succ]
    have := W.step i
    omega

theorem m_mono : Monotone W.m :=
  monotone_nat_of_le_succ fun i => (Nat.le_add_right _ gap).trans (W.step i)

theorem r_mono : Monotone W.r := by
  apply monotone_nat_of_le_succ
  intro i
  have hm := W.step i
  have hr := W.dominates i
  omega

theorem excess_mono : Monotone (fun i => W.r i - W.m i) := by
  apply monotone_nat_of_le_succ
  intro i
  have := W.dominates i
  omega

theorem cofinal (hg : 1 ≤ gap) : Tendsto W.m atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro N
  filter_upwards [eventually_ge_atTop N] with i hi
  have hu := Nat.mul_le_mul_right i hg
  rw [one_mul] at hu
  exact hi.trans (hu.trans ((Nat.le_add_left _ _).trans (W.lower i)))

def floor (ρ : ℝ) (j : ℕ) :=
  retainedHistoryFloor (dyadic ∘ W.r) (dyadic ∘ W.m) ρ j

def Paid (A ν ρ : ℝ) : Prop := ∀ j, A*dyadic (W.m j)^ν ≤ W.floor ρ j

theorem weak {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ ≤ 1) (j : ℕ) :
    dyadic (W.r j)*ρ^(j+1) ≤ W.floor ρ j :=
  retainedHistoryFloor_ge_weak (dyadic ∘ W.r) (dyadic ∘ W.m) ρ (fun i => dyadic_pos (W.r i))
    (fun i => dyadic_le_of_le (W.before i)) hr.le hr' j

def interface : ℕ → ℝ
  | 0 => dyadic (W.r 0)
  | i+1 => dyadic (W.m i)*(2:ℝ)^(-((W.r (i+1)-W.r i : ℕ) : ℝ))

theorem interface_bounds (j : ℕ) :
    dyadic (W.r j) ≤ W.interface j ∧ W.interface j ≤ dyadic (W.m j) := by
  cases j with
  | zero => exact ⟨le_rfl,dyadic_le_of_le (W.before 0)⟩
  | succ i =>
    rw [interface,← dyadic_eq_rpow_neg]
    have hm : ∀ u v, dyadic u * dyadic v = dyadic (u+v) := fun u v => (pow_add _ u v).symm
    rw [hm]
    have h := W.dominates i
    have h' := W.before i
    have hr : W.r i ≤ W.r (i+1) := W.r_mono (Nat.le_succ i)
    exact ⟨dyadic_le_of_le (by omega),dyadic_le_of_le (by omega)⟩

end Levels

@[simp] theorem unit_scale (m : ℕ) : polynomialDyadicScale 1 m = dyadic m := by
  simp only [polynomialDyadicScale_eq_pow,one_mul,dyadic]

theorem unit_scale_comp (f : ℕ → ℕ) : scale 1 f = dyadic ∘ f := by
  funext i
  exact unit_scale (f i)

theorem affine_bound {f : ℕ → ℕ} {N M : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, (f i : ℝ) ≤ c*(coarse N M i : ℝ)+1) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ i, (f i : ℝ) ≤ L*(1+(i : ℝ)) := by
  refine ⟨c*((N:ℝ)+M)+1,by positivity,?_⟩
  intro i
  have hi := h i
  rw [coarse_cast,Nat.cast_add,Nat.cast_one] at hi
  have hslack : 0 ≤ c*(N : ℝ)*i + i :=
    add_nonneg (mul_nonneg (mul_nonneg hc (Nat.cast_nonneg N)) (Nat.cast_nonneg i))
      (Nat.cast_nonneg i)
  calc
    _ ≤ c*((N : ℝ)+M*((i : ℝ)+1))+1 := hi
    _ ≤ c*((N : ℝ)+M*((i : ℝ)+1))+1 + (c*(N : ℝ)*i + i) := le_add_of_nonneg_right hslack
    _ = _ := by ring

/-- A strict power margin gives one *linear* coarse enumeration. The
fine enumeration can additionally dominate a preassigned geometry clock.
Both conditions are enforced before the first retained birth. -/
theorem strict_levels {s ν A ρ : ℝ} (hs : 1 < s) (hν : s < ν)
    (hA : 0 < A) (hρ : 0 < ρ)
    (ht : ∀ᶠ n in atTop, err (dyadic (shifted s 0 n)) ≤ dyadic n ^ q)
    (start gap : ℕ) :
    ∃ W : Levels q err start gap, W.Paid A ν ρ ∧
      ∃ N M, gap ≤ M ∧ W.m = coarse N M ∧ W.r = shifted s 0 ∘ W.m ∧
        ∀ i, dyadic (W.r i) ≤ dyadic (W.m i)*ρ^(i+1) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp ht
  obtain ⟨M,hM,_,hstep⟩ := choose_step (sub_pos.mpr hs) (-log₂ ρ) gap
  obtain ⟨N,hN,_,hoff⟩ := choose_step (sub_pos.mpr hν) (log₂ (A*1^ν/1)+1) (start+T)
  let m := coarse N M
  let r := shifted s 0 ∘ m
  have hm (i) : N ≤ m i := Nat.le_add_right _ _
  have hp (i) : 0 ≤ (s-1)*(m i : ℝ) :=
    mul_nonneg (sub_nonneg.mpr hs.le) (Nat.cast_nonneg _)
  have hi (i) : m (i+1) = m i + M := coarse_gap N M i
  let W : Levels q err start gap := {
    m := m
    r := r
    ready := (show start ≤ N by omega).trans (hm 0)
    before := fun i => shifted_finer (hp i)
    step := fun i => (Nat.add_le_add (le_refl (m i)) hM).trans (hi i).symm.le
    dominates := by
      intro i
      have h := hi i
      have hle : m i ≤ m (i+1) := by omega
      have h' : r i + (m (i+1)-m i) ≤ r (i+1) := shifted_gap hs.le (hp i) hle
      omega
    linear := affine_bound (f := r) (N := N) (M := M) (zero_lt_one.trans hs).le
      (fun i => by simpa only [sub_zero] using! (shifted_upper (m := m i) (hp i)).le)
    interpolation := fun i => hT _ ((show T ≤ N by omega).trans (hm i)) }
  have hb (i : ℕ) : dyadic (r i) ≤ dyadic (m i)*ρ^(i+1) := by
    have h : -log₂ ρ*((i+1 : ℕ) : ℝ) ≤ (r i : ℝ)-(m i : ℝ) :=
      shifted_birth (p := s) (t := 0) (N := N) (M := M)
        (mul_nonneg (sub_nonneg.mpr hs.le) (Nat.cast_nonneg N)) hstep.le i
    simpa only [unit_scale] using creation_of_excess (a := 1) zero_lt_one hρ h
  refine ⟨W,?_,N,M,hM,rfl,rfl,hb⟩
  intro j
  change A*dyadic (m j)^ν ≤ retainedHistoryFloor (dyadic ∘ r) (dyadic ∘ m) ρ j
  rw [retainedHistoryFloor_eq_boundary (dyadic ∘ r) (dyadic ∘ m) ρ
    (fun i => dyadic_pos (r i)) hb j]
  have hpay : log₂ (A*1^ν/1)+(r j : ℝ) ≤ ν*(m j : ℝ) := by
    have hu : (r j : ℝ) < s*(m j : ℝ)-0+1 := shifted_upper (m := m j) (hp j)
    linarith [mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (hm j) : (N:ℝ) ≤ m j) (sub_nonneg.mpr hν.le)]
  simpa only [unit_scale,Function.comp_apply] using
    grading_of_bare_exponents (a := 1) zero_lt_one hA hpay

end RitzPk.Completion.Public.PolynomialHistory
