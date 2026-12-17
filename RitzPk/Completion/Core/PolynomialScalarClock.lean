import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open Set Filter Metric
open scoped Topology

def polynomialDyadicScale (a : ℝ) (m : ℕ) : ℝ := a*(2 : ℝ)^(-(m : ℝ))

theorem polynomialDyadicScale_pos {a : ℝ} (ha : 0 < a) (m : ℕ) :
    0 < polynomialDyadicScale a m :=
  mul_pos ha (Real.rpow_pos_of_pos (by norm_num) _)

theorem polynomialDyadicScale_antitone {a : ℝ} (ha : 0 ≤ a) :
    Antitone (polynomialDyadicScale a) := by
  intro i j hij
  apply mul_le_mul_of_nonneg_left _ ha
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hc : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
  linarith

theorem polynomialDyadicScale_eq_pow (a : ℝ) (m : ℕ) :
    polynomialDyadicScale a m = a*(1/2 : ℝ)^m := by
  rw [polynomialDyadicScale,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
    one_div_pow, one_div]

theorem polynomialDyadicScale_tendsto_zero (a : ℝ) :
    Tendsto (polynomialDyadicScale a) atTop (𝓝 0) := by
  have h : Tendsto (fun m : ℕ => a*(1/2 : ℝ)^m) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)).const_mul a
  exact (tendsto_congr (fun m => polynomialDyadicScale_eq_pow a m)).2 h

theorem polynomialDyadicScale_rpow {a : ℝ} (ha : 0 < a) (m : ℕ) (β : ℝ) :
    (polynomialDyadicScale a m)^β = a^β*(2 : ℝ)^(-β*(m : ℝ)) := by
  have he : (-(m : ℝ))*β = -β*(m : ℝ) := by ring
  rw [polynomialDyadicScale,
    Real.mul_rpow ha.le (Real.rpow_nonneg (by norm_num) _),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), he]

/-- The scalar modulus premise concerns actual interpolation error.  It
is not an assumption of the final mesh, source, or instability output. -/
structure SubpowerModulus (ω : ℝ → ℝ) : Prop where
  nonnegative : ∀ t, 0 ≤ t → 0 ≤ ω t
  monotone : MonotoneOn ω (Set.Ici 0)
  belowOne : ∀ α : ℝ, 0 < α → α < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ω t ≤ C*t^α

def polynomialInterpolationError (q : ℕ) (ω : ℝ → ℝ) (δ : ℝ) : ℝ :=
  δ^(q-1)*ω δ

/-- One geometry clock is fixed before grading.  Its excess is monotone
and sublinear; it need not dominate a linear amplifier-depth budget. -/
structure UniversalPolynomialClock (q : ℕ) (ω : ℝ → ℝ) (a : ℝ) where
  level : ℕ → ℕ
  finer : ∀ m, m ≤ level m
  excessMonotone : Monotone (fun m => level m-m)
  sublinear : Tendsto (fun m => ((level m-m : ℕ) : ℝ)/((m : ℝ)+1)) atTop (𝓝 0)
  errorBudget : ∀ m, polynomialInterpolationError q ω (polynomialDyadicScale a (level m)) ≤
    (polynomialDyadicScale a m)^q

namespace UniversalPolynomialClock
variable {q : ℕ} {ω : ℝ → ℝ} {a : ℝ} (K : UniversalPolynomialClock q ω a)

theorem level_monotone : Monotone K.level := by
  intro i j hij
  have hi := K.finer i
  have hj := K.finer j
  have he : K.level i-i ≤ K.level j-j := K.excessMonotone hij
  omega

theorem increment_domination (i j : ℕ) (hij : i ≤ j) :
    j-i ≤ K.level j-K.level i := by
  have hi := K.finer i
  have hj := K.finer j
  have he : K.level i-i ≤ K.level j-j := K.excessMonotone hij
  omega

theorem boundary_le_coarse (ha : 0 ≤ a) (m : ℕ) :
    polynomialDyadicScale a (K.level m) ≤ polynomialDyadicScale a m :=
  polynomialDyadicScale_antitone ha (K.finer m)

theorem level_cofinal : Tendsto K.level atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro N
  exact eventually_atTop.2 ⟨N,fun m hm => hm.trans (K.finer m)⟩

/-- A late affine upper bound with arbitrarily small excess slope.  The
constant +epsilon is retained; no linear-time bound is asserted for an
arbitrary enumeration of available scales. -/
theorem eventual_affine_upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, (K.level m : ℝ) ≤ (1+ε)*(m : ℝ)+ε := by
  filter_upwards [K.sublinear.eventually (gt_mem_nhds hε)] with m hm
  have hp : 0 < (m : ℝ)+1 := by positivity
  have he := (div_lt_iff₀ hp).mp hm
  have hcast : ((K.level m-m : ℕ) : ℝ) = (K.level m : ℝ)-(m : ℝ) :=
    Nat.cast_sub (K.finer m)
  rw [hcast] at he
  linarith

end UniversalPolynomialClock

/-- Refining the scalar geometry clock cannot increase its actual error.
The natural power also covers q=1, where the factor is delta^0=1. -/
theorem polynomialInterpolationError_monotone (q : ℕ) (ω : ℝ → ℝ)
    (hω : SubpowerModulus ω) :
    MonotoneOn (polynomialInterpolationError q ω) (Set.Ici 0) := by
  intro x hx y hy hxy
  exact mul_le_mul (pow_le_pow_left₀ hx hxy (q-1))
    (hω.monotone hx hy hxy) (hω.nonnegative x hx) (pow_nonneg hy _)

theorem polynomialDyadicError_antitone (q : ℕ) (ω : ℝ → ℝ)
    (hω : SubpowerModulus ω) (a : ℝ) (ha : 0 < a) :
    Antitone (fun m => polynomialInterpolationError q ω (polynomialDyadicScale a m)) := by
  intro i j hij
  exact polynomialInterpolationError_monotone q ω hω
    (polynomialDyadicScale_pos ha j).le (polynomialDyadicScale_pos ha i).le
    (polynomialDyadicScale_antitone ha.le hij)

namespace UniversalPolynomialClock
variable {q : ℕ} {ω : ℝ → ℝ} {a : ℝ} (K : UniversalPolynomialClock q ω a)

/-- A retained coarse gap is not shortened by the selected boundary
clock. This is only natural-number arithmetic; it supplies no geometric
subdivision or compatibility of physical histories. -/
theorem level_add_le (i j : ℕ) (hij : i ≤ j) :
    K.level i+(j-i) ≤ K.level j := by
  have hlevels := K.level_monotone hij
  have hgap := K.increment_domination i j hij
  omega

/-- The clock's boundary scales are antitone whenever the scale unit is
nonnegative. No relation between successive physical meshes is asserted. -/
theorem dyadicScale_antitone (ha : 0 ≤ a) :
    Antitone (fun m => polynomialDyadicScale a (K.level m)) := by
  intro i j hij
  exact polynomialDyadicScale_antitone ha (K.level_monotone hij)

/-- Cofinality of the selected natural levels gives actual scalar scale
decay. This conclusion does not require the ambient domain to be bounded. -/
theorem dyadicScale_tendsto_zero :
    Tendsto (fun m => polynomialDyadicScale a (K.level m)) atTop (𝓝 0) :=
  (polynomialDyadicScale_tendsto_zero a).comp K.level_cofinal

/-- Any further scalar refinement preserves the ORIGINAL coarse-index
budget. The coarse right-hand side is not changed to the finer index.
Actual mesh refinement still requires its own physical construction. -/
theorem errorBudget_of_level_le (hω : SubpowerModulus ω) (ha : 0 < a)
    (m n : ℕ) (hlevel : K.level m ≤ n) :
    polynomialInterpolationError q ω (polynomialDyadicScale a n) ≤
      (polynomialDyadicScale a m)^q :=
  (polynomialDyadicError_antitone q ω hω a ha hlevel).trans (K.errorBudget m)

end UniversalPolynomialClock

theorem polynomial_affine_excess_feasible (q : ℕ) (hq : 1 ≤ q)
    (ω : ℝ → ℝ) (hω : SubpowerModulus ω) (a : ℝ) (ha : 0 < a)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ∃ e : ℕ,
      (e : ℝ) ≤ η*((m : ℝ)+1)+C ∧
      polynomialInterpolationError q ω (polynomialDyadicScale a (m+e)) ≤
        (polynomialDyadicScale a m)^q := by
  let α : ℝ := (1+η/2)/(1+η)
  have hden : 0 < 1+η := by linarith
  have hα : 0 < α := div_pos (by linarith) hden
  have hαone : α < 1 := by
    apply (div_lt_iff₀ hden).2
    linarith
  have hαeq : α*(1+η) = 1+η/2 := by
    dsimp [α]
    exact div_mul_cancel₀ _ hden.ne'
  let β : ℝ := ((q-1 : ℕ) : ℝ)+α
  have hβ : 0 < β := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hα
  have hqcast : (q : ℝ) = ((q-1 : ℕ) : ℝ)+1 := by
    have hcast := congrArg (fun n : ℕ => (n : ℝ)) (Nat.sub_add_cancel hq)
    simpa only [Nat.cast_add, Nat.cast_one] using hcast.symm
  have hgap : (q : ℝ) ≤ β*(1+η) := by
    dsimp [β]
    nlinarith [mul_nonneg (Nat.cast_nonneg (q-1) : (0 : ℝ) ≤ (q-1 : ℕ)) hη.le]
  obtain ⟨A,hA,hHolder⟩ := hω.belowOne α hα hαone
  let r : ℝ := (2 : ℝ)^(-β)
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hrone : r < 1 := by
    simpa only [Real.rpow_zero] using
      (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by linarith : -β < 0))
  have hcoeff : 0 < A*a^β := mul_pos hA (Real.rpow_pos_of_pos ha _)
  have hdecay : Tendsto (fun n : ℕ => (A*a^β)*r^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hrone).const_mul (A*a^β)
  obtain ⟨N,hNscale,hNcoeff⟩ :=
    (((polynomialDyadicScale_tendsto_zero a).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).and
      (hdecay.eventually (gt_mem_nhds (pow_pos ha q)))).exists
  refine ⟨(N : ℝ)+1,by positivity,?_⟩
  intro m
  let c : ℕ := ⌈η*(m : ℝ)⌉₊
  have hclower : η*(m : ℝ) ≤ (c : ℝ) := Nat.le_ceil _
  have hcupper : (c : ℝ) < η*(m : ℝ)+1 :=
    Nat.ceil_lt_add_one (mul_nonneg hη.le (Nat.cast_nonneg m))
  refine ⟨c+N,?_,?_⟩
  · simp only [Nat.cast_add]
    linarith
  · let l : ℕ := m+(c+N)
    have hδ : 0 < polynomialDyadicScale a l := polynomialDyadicScale_pos ha l
    have hδone : polynomialDyadicScale a l ≤ 1 :=
      (polynomialDyadicScale_antitone ha.le (show N ≤ l by dsimp [l]; omega)).trans
        hNscale.le
    have herror : polynomialInterpolationError q ω (polynomialDyadicScale a l) ≤
        A*(polynomialDyadicScale a l)^β := by
      calc
        _ ≤ (polynomialDyadicScale a l)^(q-1) *
            (A*(polynomialDyadicScale a l)^α) :=
          mul_le_mul_of_nonneg_left (hHolder _ hδ hδone) (pow_nonneg hδ.le _)
        _ = A*(polynomialDyadicScale a l)^β := by
          rw [show β = ((q-1 : ℕ) : ℝ)+α from rfl,
            Real.rpow_add hδ, Real.rpow_natCast]
          ring
    have hexponent : -β*(l : ℝ) ≤ -β*(N : ℝ)-(q : ℝ)*(m : ℝ) := by
      dsimp [l]
      simp only [Nat.cast_add]
      nlinarith [mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg m),
        mul_le_mul_of_nonneg_left hclower hβ.le]
    have hNpower : (2 : ℝ)^(-β*(N : ℝ)) = r^N :=
      Real.rpow_mul_natCast (by norm_num) (-β) N
    change polynomialInterpolationError q ω (polynomialDyadicScale a l) ≤ _
    calc
      _ ≤ A*(polynomialDyadicScale a l)^β := herror
      _ = (A*a^β)*(2 : ℝ)^(-β*(l : ℝ)) := by
        rw [polynomialDyadicScale_rpow ha]
        ring
      _ ≤ (A*a^β)*(2 : ℝ)^(-β*(N : ℝ)-(q : ℝ)*(m : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexponent) hcoeff.le
      _ = ((A*a^β)*r^N)*(2 : ℝ)^(-(q : ℝ)*(m : ℝ)) := by
        rw [sub_eq_add_neg,Real.rpow_add (by norm_num : (0 : ℝ) < 2),hNpower]
        simp only [neg_mul,mul_assoc]
      _ ≤ a^q*(2 : ℝ)^(-(q : ℝ)*(m : ℝ)) :=
        mul_le_mul_of_nonneg_right hNcoeff.le (Real.rpow_nonneg (by norm_num) _)
      _ = (polynomialDyadicScale a m)^q := by
        rw [← Real.rpow_natCast (polynomialDyadicScale a m) q,
          polynomialDyadicScale_rpow ha,Real.rpow_natCast]

private def polynomialExcessEnvelope (e : ℕ → ℕ) : ℕ → ℕ
  | 0 => e 0
  | n+1 => max (polynomialExcessEnvelope e n) (e (n+1))

private theorem le_polynomialExcessEnvelope (e : ℕ → ℕ) (n : ℕ) :
    e n ≤ polynomialExcessEnvelope e n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_right _ _

private theorem polynomialExcessEnvelope_monotone (e : ℕ → ℕ) :
    Monotone (polynomialExcessEnvelope e) := by
  apply monotone_nat_of_le_succ
  intro n
  exact le_max_left _ _

private theorem polynomialExcessEnvelope_cast_bound (e : ℕ → ℕ) (n : ℕ) (B : ℝ)
    (h : ∀ i ≤ n, (e i : ℝ) ≤ B) :
    (polynomialExcessEnvelope e n : ℝ) ≤ B := by
  revert h
  induction n with
  | zero =>
    intro h
    simpa only [polynomialExcessEnvelope] using h 0 le_rfl
  | succ n ih =>
    intro h
    rw [polynomialExcessEnvelope,Nat.cast_max]
    exact max_le (ih (fun i hi => h i (hi.trans (Nat.le_succ n)))) (h (n+1) le_rfl)

/-- Choose the least feasible excess and take its finite running maximum.
The affine estimates with arbitrarily small slope prove sublinearity;
monotonicity of the actual scalar error preserves every original budget.
No grading parameter or physical construction occurs in this selection. -/
theorem universalPolynomialClock_exists (q : ℕ) (hq : 1 ≤ q)
    (ω : ℝ → ℝ) (hω : SubpowerModulus ω) (a : ℝ) (ha : 0 < a) :
    Nonempty (UniversalPolynomialClock q ω a) := by
  classical
  let budget : ℕ → ℕ → Prop := fun m e =>
    polynomialInterpolationError q ω (polynomialDyadicScale a (m+e)) ≤
      (polynomialDyadicScale a m)^q
  have feasible : ∀ m : ℕ, ∃ e : ℕ, budget m e := by
    obtain ⟨C,hC,hall⟩ := polynomial_affine_excess_feasible q hq ω hω a ha 1 (by norm_num)
    intro m
    obtain ⟨e,he,hbudget⟩ := hall m
    exact ⟨e,hbudget⟩
  let e : ℕ → ℕ := fun m => Nat.find (feasible m)
  have ebudget : ∀ m, budget m (e m) := fun m => Nat.find_spec (feasible m)
  have eaffine : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
      ∀ m, (e m : ℝ) ≤ η*((m : ℝ)+1)+C := by
    intro η hη
    obtain ⟨C,hC,hall⟩ := polynomial_affine_excess_feasible q hq ω hω a ha η hη
    refine ⟨C,hC,?_⟩
    intro m
    obtain ⟨j,hj,hbudget⟩ := hall m
    have he : e m ≤ j := Nat.find_min' (feasible m) hbudget
    exact (show (e m : ℝ) ≤ j from Nat.cast_le.mpr he).trans hj
  let E : ℕ → ℕ := polynomialExcessEnvelope e
  have Eaffine : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
      ∀ m, (E m : ℝ) ≤ η*((m : ℝ)+1)+C := by
    intro η hη
    obtain ⟨C,hC,he⟩ := eaffine η hη
    refine ⟨C,hC,?_⟩
    intro m
    apply polynomialExcessEnvelope_cast_bound
    intro i hi
    have hcast : (i : ℝ) ≤ m := Nat.cast_le.mpr hi
    exact (he i).trans (by nlinarith)
  have Esublinear : Tendsto (fun m => (E m : ℝ)/((m : ℝ)+1)) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.2
    intro ε hε
    have hhalf : 0 < ε/2 := half_pos hε
    obtain ⟨C,hC,hE⟩ := Eaffine (ε/2) hhalf
    obtain ⟨N,hN⟩ := exists_nat_gt (C/(ε/2))
    refine ⟨N,?_⟩
    intro m hm
    have hNm : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
    have hCbound : C < (ε/2)*((m : ℝ)+1) := by
      have hCN := (div_lt_iff₀ hhalf).mp hN
      nlinarith
    have hden : 0 < (m : ℝ)+1 := by positivity
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
    exact (div_lt_iff₀ hden).mpr (by nlinarith [hE m])
  refine ⟨{
    level := fun m => m+E m
    finer := by intro m; omega
    excessMonotone := ?_
    sublinear := ?_
    errorBudget := ?_ }⟩
  · simpa only [Nat.add_sub_cancel_left] using polynomialExcessEnvelope_monotone e
  · simpa only [Nat.add_sub_cancel_left] using Esublinear
  · intro m
    have hle : m+e m ≤ m+E m := Nat.add_le_add_left (le_polynomialExcessEnvelope e m) m
    exact (polynomialDyadicError_antitone q ω hω a ha hle).trans (ebudget m)

end RitzPk.Completion
