import RitzPk.IntervalV8Trace
noncomputable section
set_option autoImplicit false
namespace RitzPk.IntervalV8
open MeasureTheory Set Filter
open scoped ContDiff
variable {a b : ℝ} {g w φ : ℝ → ℝ}

open IntervalV5
variable {N : ℕ} {t : ℕ → ℝ} {u : ℝ → ℝ} {K H : ℝ}

theorem weak_ritz (hN : 0 < N) (ht : ∀ i, i < N → t i < t (i+1))
    (hh : ∀ i, i < N → t (i+1) - t i ≤ H)
    (h : WeakData (t 0) (t N) K u g w) (hk : 0 ≤ K) :
    ∃ U : ℝ → ℝ, (∀ᵐ x, x ∈ Icc (t 0) (t N) → u x = U x) ∧
      ContinuousOn U (Icc (t 0) (t N)) ∧ Solves N t g (U ∘ t) ∧
      ∀ v, Solves N t g v → (∀ i, i ≤ N → v i = U (t i)) ∧
        ∀ i, i < N → ∀ x ∈ Icc (t i) (t (i+1)),
          |U x - chord (t i) (t (i+1)) (v i) (v (i+1)) x| ≤ H^2*K/8 := by
  have hm : ∀ i j, i ≤ j → j ≤ N → t i ≤ t j := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (ht j hj).le
  have hab := (ht 0 hN).trans_le (hm 1 N hN le_rfl)
  have sub : ∀ i, i < N → Icc (t i) (t (i+1)) ⊆ Icc (t 0) (t N) :=
    fun i hi => Icc_subset_Icc (hm 0 i (Nat.zero_le _) hi.le) (hm _ _ hi le_rfl)
  have inside : ∀ i, i < N → Ioo (t i) (t (i+1)) ⊆ Ioo (t 0) (t N) :=
    fun i hi => Ioo_subset_Ioo (hm 0 i (Nat.zero_le _) hi.le) (hm _ _ hi le_rfl)
  obtain ⟨ha,hb,hu⟩ := value_rep hab h.value h.first h.trace
  obtain ⟨G,hc,he,hl⟩ := slope_rep hab h
  let U := prim (t 0) g
  have hU : ContinuousOn U (Icc (t 0) (t N)) := (prim_cont h.first).mono Icc_subset_uIcc
  have hcell := fun i hi => hU.mono (sub i hi)
  have hd := fun i hi x hx => deriv_rep hab hc he x (inside i hi hx)
  have hiG : ∀ i, i < N → IntervalIntegrable G volume (t i) (t (i+1)) := by
    intro i hi
    apply hc.intervalIntegrable.mono_set
    rw [uIcc_of_lt (ht i hi),uIcc_of_lt hab]
    exact sub i hi
  have transfer : ∀ v, Solves N t g v ↔ Solves N t G v := by
    intro v
    unfold Solves
    have e : ∀ z : ℕ → ℝ,
        ∑ i ∈ Finset.range N, (∫ x in t i..t (i+1), g x * slopeAt t z i) =
        ∑ i ∈ Finset.range N, (∫ x in t i..t (i+1), G x * slopeAt t z i) := by
      intro z
      apply Finset.sum_congr rfl
      intro i hi
      apply intervalIntegral.integral_congr_ae
      filter_upwards [he] with x hx hs
      have hi' := Finset.mem_range.mp hi
      have hx' := uIoc_subset_uIcc hs
      rw [uIcc_of_lt (ht i hi')] at hx'
      rw [hx (sub i hi' hx')]
    simp only [e]
  have hs := (transfer _).mpr (nodal ht ha hb hcell hd hiG)
  refine ⟨U,hu,hU,hs,fun v hv => ⟨unique ht hv hs,?_⟩⟩
  exact ritz_error ht ha hb hcell hd hiG ((transfer _).mp hv) hk hh
    (fun i hi y hy z hz => hl y (sub i hi (Ioo_subset_Icc_self hy))
      z (sub i hi (Ioo_subset_Icc_self hz)))

end RitzPk.IntervalV8
