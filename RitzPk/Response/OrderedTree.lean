import RitzPk.Response.QuadraticMinimization
import RitzMain.Realization.ScaleSelection

/-! Ordered branching, leaf energy, and a sufficient even-depth cap
schedule. No matrices are commuted. The leaf decay premise is the actual
stationary one-generation inequality, to be established from the physical
response. These recurrences do not construct a physical mesh. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open Filter
open scoped BigOperators Topology
variable {X : Type*} [AddCommGroup X] [Module ℝ X] {ι : Type*} [Fintype ι]

def childSum (T : ι → Module.End ℝ X) (a : ι → ℝ) : Module.End ℝ X := ∑ i, a i • T i

/-- All ordered words: first traverse i, then the remaining word. -/
def orderedWordAction (T : ι → Module.End ℝ X) (a : ι → ℝ) : ℕ → X → X
  | 0, x => x
  | n+1, x => ∑ i, a i • orderedWordAction T a n (T i x)

theorem orderedWordAction_eq_pow (T : ι → Module.End ℝ X) (a : ι → ℝ) (n : ℕ) (x : X) :
    orderedWordAction T a n x = ((childSum T a)^n) x := by
  induction n generalizing x with
  | zero => simp [orderedWordAction]
  | succ n ih =>
    rw [orderedWordAction,pow_succ]
    simp_rw [ih]
    change (∑ i, a i • ((childSum T a)^n) (T i x)) = ((childSum T a)^n) (childSum T a x)
    simp only [childSum,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]

/-- Weighted leaf mass; weights r_i remain nonnegative and no child
state or relative-constant direction is dropped. -/
def leafMass (T : ι → Module.End ℝ X) (r : ι → ℝ) (S : X → ℝ) : ℕ → X → ℝ
  | 0, x => S x
  | n+1, x => ∑ i, r i * leafMass T r S n (T i x)

theorem leafMass_nonneg (T : ι → Module.End ℝ X) (r : ι → ℝ) (S : X → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hS : ∀ x, 0 ≤ S x) (n : ℕ) (x : X) : 0 ≤ leafMass T r S n x := by
  induction n generalizing x with
  | zero => exact hS x
  | succ n ih =>
    rw [leafMass]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hr i) (ih _))

theorem leafMass_decay (T : ι → Module.End ℝ X) (r : ι → ℝ) (S : X → ℝ)
    (hr : ∀ i, 0 ≤ r i) (θ : ℝ) (hθ : 0 ≤ θ)
    (hstep : ∀ x, (∑ i, r i * S (T i x)) ≤ θ * S x) (n : ℕ) (x : X) :
    leafMass T r S n x ≤ θ^n*S x := by
  induction n generalizing x with
  | zero => simp [leafMass]
  | succ n ih =>
    rw [leafMass]
    calc
      _ ≤ ∑ i, r i * (θ^n * S (T i x)) := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ih _) (hr i))
      _ = θ^n * (∑ i, r i * S (T i x)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ ≤ θ^n * (θ * S x) := mul_le_mul_of_nonneg_left (hstep x) (pow_nonneg hθ _)
      _ = θ^(n+1)*S x := by rw [pow_succ]; ring

def sourceWordEnergy (r β : ι → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => ∑ i, r i * (β i)^2 * sourceWordEnergy r β n

theorem sourceWordEnergy_eq_pow (r β : ι → ℝ) (n : ℕ) :
    sourceWordEnergy r β n = (∑ i, r i*(β i)^2)^n := by
  induction n with
  | zero => simp [sourceWordEnergy]
  | succ n ih =>
    rw [sourceWordEnergy,ih,pow_succ (∑ i, r i*(β i)^2) n,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring

/-- Use an even depth D=2(D0+bJ) to avoid fractional power conversions in
an early Lean interface. This is a sufficient special choice of the
source's linear cap schedule, not a necessity or a sparse reindexing. -/
theorem evenCapSchedule_exists (θ B γ K c : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hB : 0 ≤ B) (hγ : 0 < γ) (hK : 0 ≤ K) (hc : 0 < c) :
    ∃ b D₀ : ℕ, 1 ≤ b ∧ 1 ≤ D₀ ∧ θ^b*B ≤ γ ∧ K*θ^D₀ ≤ c/2 ∧
      ∀ J : ℕ, K*θ^(D₀+b*J)*B^J ≤ (c/2)*γ^J := by
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ1
  have hb : ∀ᶠ n : ℕ in atTop, θ^n*B < γ := by
    have ht : Tendsto (fun n : ℕ => θ^n*B) atTop (𝓝 0) := by simpa using hlim.mul_const B
    exact ht.eventually (gt_mem_nhds hγ)
  have hD : ∀ᶠ n : ℕ in atTop, K*θ^n < c/2 := by
    have ht : Tendsto (fun n : ℕ => K*θ^n) atTop (𝓝 0) := by simpa using hlim.const_mul K
    exact ht.eventually (gt_mem_nhds (by linarith : 0 < c/2))
  obtain ⟨b,hb1,hb2⟩ := ((eventually_ge_atTop (1 : ℕ)).and hb).exists
  obtain ⟨D₀,hD1,hD2⟩ := ((eventually_ge_atTop (1 : ℕ)).and hD).exists
  refine ⟨b,D₀,hb1,hD1,hb2.le,hD2.le,?_⟩
  intro J
  calc
    _ = (K*θ^D₀)*(θ^b*B)^J := by rw [pow_add θ D₀ (b*J),pow_mul θ b J,mul_pow]; ring
    _ ≤ (c/2)*γ^J := mul_le_mul hD2.le
      (pow_le_pow_left₀ (mul_nonneg (pow_nonneg hθ.le _) hB) hb2.le _)
      (pow_nonneg (mul_nonneg (pow_nonneg hθ.le _) hB) _) (by linarith)

end RitzPk
