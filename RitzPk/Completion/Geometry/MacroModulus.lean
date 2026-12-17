import RitzMain.Analysis.L2WeakGradient
import RitzMain.Geometry.FirstOrderRemainder
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniform first-order remainders on a finite family of closed macro faces

All derivatives are ordinary derivatives of the individual extensions.
Only points in the same compact convex face are compared. Face dimensions
may differ and distinct extensions need not have matching derivatives.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.MacroModulus
open RitzMain.Analysis.Sobolev Set Filter Metric
open scoped Topology BigOperators

variable {d : ℕ} {ι : Type*}

theorem remainder {K : Set (E d)} {f : E d → ℝ}
    (hv : Convex ℝ K) (hf : ∀ z ∈ K, ContDiffAt ℝ 1 f z)
    {x y : E d} (hx : x ∈ K) (hy : y ∈ K)
    {t B : ℝ} (hxy : dist x y ≤ t) (hB : 0 ≤ B)
    (hD : ∀ z ∈ K, dist z x ≤ t → ‖fderiv ℝ f z-fderiv ℝ f x‖ ≤ B) :
    |f y-f x-fderiv ℝ f x (y-x)| ≤ B*t := by
  let r : E d → ℝ := fun z => f z - (fderiv ℝ f x) z
  have hseg : segment ℝ x y ⊆ K := hv.segment_subset hx hy
  have hr : ∀ z ∈ segment ℝ x y,
      HasFDerivWithinAt r (fderiv ℝ f z - fderiv ℝ f x) (segment ℝ x y) z := by
    intro z hz
    have hfz := (hf z (hseg hz)).differentiableAt (by norm_num)
    exact (hfz.hasFDerivAt.sub (fderiv ℝ f x).hasFDerivAt).hasFDerivWithinAt
  have hyx : ‖y-x‖ ≤ t := by rwa [dist_comm,dist_eq_norm] at hxy
  have hbound : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ f z-fderiv ℝ f x‖ ≤ B := by
    intro z hz
    apply hD z (hseg hz)
    rw [dist_eq_norm]
    exact (norm_sub_le_of_mem_segment hz).trans hyx
  have hmean : ‖r y - r x‖ ≤ B*‖y-x‖ :=
    (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le hr hbound
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have halg : r y-r x = f y-f x-fderiv ℝ f x (y-x) := by
    simp only [r,map_sub]
    abel
  rw [halg,Real.norm_eq_abs] at hmean
  exact hmean.trans (mul_le_mul_of_nonneg_left hyx hB)

/-- Recover continuity of the ambient derivative from C¹ at each point,
without a unique-differentiability hypothesis on a thin face. -/
theorem derivative_continuous {K : Set (E d)} {f : E d → ℝ}
    (hf : ∀ z ∈ K, ContDiffAt ℝ 1 f z) : ContinuousOn (fderiv ℝ f) K := by
  intro x hx
  obtain ⟨g,⟨U,hU,hg⟩,hg₀⟩ :=
    (contDiffAt_succ_iff_hasFDerivAt (𝕜 := ℝ) (f := f) (x := x) (n := 0)).mp
      (by simpa using hf x hx)
  have heq : fderiv ℝ f =ᶠ[𝓝 x] g := by
    filter_upwards [hU] with y hy
    exact (hg y hy).fderiv
  exact (hg₀.congr_of_eventuallyEq heq).continuousAt.continuousWithinAt

/-- A negative radius admits no pairs, so the positive part augmentation
below produces a monotone function on all of ℝ. -/
def variations (K : ι → Set (E d)) (f : ι → E d → ℝ) (t : ℝ) : Set ℝ :=
  {v | ∃ i, ∃ x ∈ K i, ∃ y ∈ K i, dist x y ≤ t ∧
      v = ‖fderiv ℝ (f i) x-fderiv ℝ (f i) y‖}

theorem oscillation_nonneg (K : ι → Set (E d)) (f : ι → E d → ℝ) (t : ℝ) :
    0 ≤ sSup (variations K f t) := by
  apply Real.sSup_nonneg
  rintro v ⟨i,x,hx,y,hy,hxy,rfl⟩
  exact norm_nonneg _

variable [Finite ι]

theorem variations_bounded (K : ι → Set (E d)) (f : ι → E d → ℝ)
    (hc : ∀ i, IsCompact (K i))
    (hf : ∀ i x, x ∈ K i → ContDiffAt ℝ 1 (f i) x) (t : ℝ) :
    BddAbove (variations K f t) := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  have hp : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K i, ‖fderiv ℝ (f i) x‖ ≤ C := by
    intro i
    obtain ⟨C,hC⟩ := (hc i).exists_bound_of_continuousOn (derivative_continuous (hf i))
    exact ⟨max 0 C,le_max_left _ _,fun x hx => (hC x hx).trans (le_max_right _ _)⟩
  choose C hC hb using hp
  have hsum (i : ι) : C i ≤ ∑ j, C j :=
    Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)
  refine ⟨(∑ j, C j)+(∑ j, C j),?_⟩
  rintro v ⟨i,x,hx,y,hy,hxy,rfl⟩
  exact (norm_sub_le _ _).trans
    (add_le_add ((hb i x hx).trans (hsum i)) ((hb i y hy).trans (hsum i)))

theorem oscillation_tends_zero (K : ι → Set (E d)) (f : ι → E d → ℝ)
    (hc : ∀ i, IsCompact (K i))
    (hf : ∀ i x, x ∈ K i → ContDiffAt ℝ 1 (f i) x) :
    Tendsto (fun t => sSup (variations K f t)) (𝓝 (0 : ℝ)) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, ∀ x ∈ K i, ∀ y ∈ K i, dist x y ≤ t →
      ‖fderiv ℝ (f i) x-fderiv ℝ (f i) y‖ ≤ ε/2 := by
    apply Filter.eventually_all.mpr
    intro i
    have hu := (hc i).uniformContinuousOn_of_continuous (derivative_continuous (hf i))
    obtain ⟨r,hr,hδ⟩ := Metric.uniformContinuousOn_iff.mp hu (ε/2) (half_pos hε)
    filter_upwards [Iio_mem_nhds hr] with t ht x hx y hy hxy
    simpa only [dist_eq_norm] using (hδ x hx y hy (hxy.trans_lt ht)).le
  filter_upwards [hsmall] with t ht
  change dist (sSup (variations K f t)) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (oscillation_nonneg K f t)]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply Real.sSup_le
  · rintro v ⟨i,x,hx,y,hy,hxy,rfl⟩
    exact ht i x hx y hy hxy
  · exact (half_pos hε).le

/-- The same modulus works at all nonnegative scales and for all faces,
including a family with no indices or a face with no points. -/
theorem c1 (K : ι → Set (E d)) (f : ι → E d → ℝ)
    (hc : ∀ i, IsCompact (K i)) (hv : ∀ i, Convex ℝ (K i))
    (hf : ∀ i x, x ∈ K i → ContDiffAt ℝ 1 (f i) x) :
    ∃ ω : ℝ → ℝ, Monotone ω ∧ Tendsto ω (𝓝[>] 0) (𝓝 0) ∧
      (∀ t : ℝ, 0 < t → t ≤ ω t) ∧ ∀ i x, x ∈ K i → ∀ y ∈ K i,
        ∀ t : ℝ, 0 ≤ t → dist x y ≤ t →
          |f i y-f i x-fderiv ℝ (f i) x (y-x)| ≤ ω t*t := by
  let ω := fun t : ℝ => max 0 t + sSup (variations K f t)
  have hlo (t : ℝ) : t ≤ ω t :=
    (le_max_right 0 t).trans (le_add_of_nonneg_right (oscillation_nonneg K f t))
  refine ⟨ω,?_,?_,fun t _ => hlo t,?_⟩
  · intro s t hst
    change max 0 s + sSup (variations K f s) ≤ max 0 t + sSup (variations K f t)
    apply add_le_add (max_le_max le_rfl hst)
    apply Real.sSup_le
    · rintro v ⟨i,x,hx,y,hy,hxy,rfl⟩
      exact le_csSup (variations_bounded K f hc hf t) ⟨i,x,hx,y,hy,hxy.trans hst,rfl⟩
    · exact oscillation_nonneg K f t
  · have hplus : Tendsto (fun t : ℝ => max 0 t) (𝓝 0) (𝓝 0) := by
      simpa only [max_self] using
        (show Continuous (fun t : ℝ => max 0 t) from continuous_const.max continuous_id).tendsto 0
    have hω : Tendsto ω (𝓝 0) (𝓝 0) := by
      simpa only [ω,zero_add] using hplus.add (oscillation_tends_zero K f hc hf)
    exact hω.mono_left nhdsWithin_le_nhds
  · intro i x hx y hy t ht hxy
    apply remainder (hv i) (hf i) hx hy hxy (ht.trans (hlo t))
    intro z hz hzx
    have hmem : ‖fderiv ℝ (f i) z-fderiv ℝ (f i) x‖ ∈ variations K f t :=
      ⟨i,z,hz,x,hx,hzx,rfl⟩
    exact (le_csSup (variations_bounded K f hc hf t) hmem).trans
      (le_add_of_nonneg_left (le_max_left 0 t))

/-- Taking the finite sum costs no loss of exponent. Compactness is
included for the same interface as c1 and is unnecessary in this branch. -/
theorem holder (K : ι → Set (E d)) (f : ι → E d → ℝ)
    (_hc : ∀ i, IsCompact (K i)) (hv : ∀ i, Convex ℝ (K i))
    (hf : ∀ i x, x ∈ K i → ContDiffAt ℝ 1 (f i) x)
    (α : ℝ) (hα : 0 < α)
    (hhold : ∀ i, ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ K i, ∀ y ∈ K i,
      ‖fderiv ℝ (f i) x-fderiv ℝ (f i) y‖ ≤ A*(dist x y)^α) :
    ∃ A : ℝ, 0 < A ∧ ∀ i x, x ∈ K i → ∀ y ∈ K i,
      ∀ t : ℝ, 0 ≤ t → dist x y ≤ t →
        |f i y-f i x-fderiv ℝ (f i) x (y-x)| ≤ A*t^α*t := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  choose a ha h using hhold
  let A := (∑ i, a i)+1
  have hA : 0 < A := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg (fun i _ => ha i)) zero_lt_one
  have hle (i : ι) : a i ≤ A :=
    (Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right zero_le_one)
  refine ⟨A,hA,?_⟩
  intro i x hx y hy t ht hxy
  apply remainder (hv i) (hf i) hx hy hxy (mul_nonneg hA.le (Real.rpow_nonneg ht α))
  intro z hz hzx
  exact (h i z hz x hx).trans (mul_le_mul (hle i)
    (Real.rpow_le_rpow dist_nonneg hzx hα.le)
    (Real.rpow_nonneg dist_nonneg α) hA.le)

end RitzPk.Completion.Geometry.MacroModulus
