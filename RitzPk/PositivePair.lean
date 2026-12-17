import RitzPk.PositiveAbs

/-!
# Two smooth positive tests on a prescribed neighborhood
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.PositiveTests
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory Completion
open scoped Classical ENNReal Topology Distributions

variable {d : ℕ} {D U : TopologicalSpace.Opens (E d)} {δ : ℝ}

theorem envelope (w : TestFunction D ℝ ⊤)
    (hU : tsupport (w : E d → ℝ) ⊆ (U : Set (E d)))
    (hw : ∀ x, |w x| ≤ 1) (hδ : 0 < δ) :
    ∃ A : TestFunction D ℝ ⊤, tsupport (A : E d → ℝ) ⊆ (U : Set (E d)) ∧
      (∀ x, |w x| ≤ A x ∧ A x ≤ 2) ∧ energy A ≤ energy w + δ := by
  obtain ⟨χ,hχ,hcover⟩ := exists_nonnegative_test_majorant (D ⊓ U) w.hasCompactSupport
    (fun _ hx => ⟨w.tsupport_subset hx,hU hx⟩)
  let q : TestFunction D ℝ ⊤ := ⟨χ, χ.contDiff, χ.hasCompactSupport,
    fun _ hx => (χ.tsupport_subset hx).1⟩
  have hq : tsupport (q : E d → ℝ) ⊆ (U : Set (E d)) :=
    fun _ hx => (χ.tsupport_subset hx).2
  obtain ⟨B,hB⟩ := q.hasCompactSupport.exists_bound_of_continuousOn q.continuous.continuousOn
  have hqn : 0 ≤ energy q := norm_nonneg _
  let ε := min (1/(1+|B|)) (δ/(1+energy q))
  have hp : 0 < ε := by unfold ε; positivity
  have hB' : ε * (1+|B|) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have he' : ε * (1+energy q) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨soft hp w + ε • q,?_,?_,?_⟩
  · apply (tsupport_add (soft hp w) (ε • q : TestFunction D ℝ ⊤)).trans
    refine union_subset ((tsupport_comp_subset (scalar_zero hp) _).trans hU) ?_
    exact (tsupport_comp_subset (g := fun t : ℝ => ε*t) (mul_zero ε) _).trans hq
  · intro x
    change |w x| ≤ scalar ε (w x) + ε * q x ∧ scalar ε (w x) + ε * q x ≤ 2
    have hx0 : 0 ≤ q x := hχ x
    obtain ⟨hn,hl,hr⟩ := scalar_bounds hp (w x)
    constructor
    · by_cases h : x ∈ tsupport (w : E d → ℝ)
      · exact hr.trans (add_le_add_right (le_mul_of_one_le_right hp.le (hcover x h)) _)
      · rw [image_eq_zero_of_notMem_tsupport h,abs_zero,scalar_zero hp,zero_add]
        exact mul_nonneg hp.le hx0
    · have hb : q x ≤ 1+|B| := by
        by_cases h : x ∈ tsupport (q : E d → ℝ)
        · exact (le_abs_self _).trans ((hB x h).trans ((le_abs_self B).trans (by linarith)))
        · rw [image_eq_zero_of_notMem_tsupport h]
          positivity
      linarith [hw x, mul_le_mul_of_nonneg_left hb hp.le]
  · refine (energy_add _ _).trans (add_le_add (soft_energy hp w) ?_)
    rw [energy_smul,abs_of_pos hp]
    linarith

structure Good (w : TestFunction D ℝ ⊤) (U : TopologicalSpace.Opens (E d)) (δ : ℝ)
    (p : TestFunction D ℝ ⊤) : Prop where
  inside : tsupport (p : E d → ℝ) ⊆ (U : Set (E d))
  bounds : ∀ x, |w x| ≤ p x ∧ p x ≤ 5
  cost : energy p ≤ 3 * energy w + 2 * δ

theorem pair (w : TestFunction D ℝ ⊤)
    (hU : tsupport (w : E d → ℝ) ⊆ (U : Set (E d)))
    (hw : ∀ x, |w x| ≤ 1) (hδ : 0 < δ) :
    ∃ p m : TestFunction D ℝ ⊤, Good w U δ p ∧ Good w U δ m ∧ p-m = (2:ℝ) • w := by
  obtain ⟨A,hA,hb,he⟩ := envelope w hU hw hδ
  let v := fun σ : ℝ => (2:ℝ) • A + σ • w
  have hv (σ : ℝ) (hσ : |σ| = 1) : Good w U δ (v σ) := by
    constructor
    · apply (tsupport_add ((2:ℝ) • A : TestFunction D ℝ ⊤)
        (σ • w : TestFunction D ℝ ⊤)).trans
      exact union_subset
        ((tsupport_comp_subset (g := fun t : ℝ => 2*t) (mul_zero 2) _).trans hA)
        ((tsupport_comp_subset (g := fun t : ℝ => σ*t) (mul_zero σ) _).trans hU)
    · intro x
      change |w x| ≤ 2*A x+σ*w x ∧ 2*A x+σ*w x ≤ 5
      have hh : |σ*w x| = |w x| := by rw [abs_mul,hσ,one_mul]
      have hh' := abs_le.mp hh.le
      constructor <;> linarith [(hb x).1,(hb x).2,hh'.1,hh'.2,hw x]
    · refine (energy_add _ _).trans ?_
      rw [energy_smul,energy_smul,hσ,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith
  refine ⟨v 1,v (-1),hv 1 abs_one,hv (-1) (by norm_num),?_⟩
  simp only [v,neg_smul,one_smul,two_smul]
  abel

end RitzPk.PositiveTests
