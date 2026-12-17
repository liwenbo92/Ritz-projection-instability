import RitzMain.Analysis.L2WeakGradient
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev Set Metric Filter
open scoped Topology BigOperators

/-- The local lift is only required to agree in the relative filter.
The open set on which the quotient is regular contains all of `s`.
Restricting the order to finite values ensures that pointwise regularity
persists on an entire neighborhood at that same order. -/
theorem compact_scalar_extension_of_finite_order {n : ℕ∞} (hn : n ≠ ⊤)
    {d : ℕ} {s : Set (E d)} (hs : IsCompact s)
    (f : E d → ℝ)
    (h : ∀ x ∈ s, ∃ g : E d → ℝ, ContDiffAt ℝ (↑n) g x ∧ g =ᶠ[𝓝[s] x] f) :
    ∃ g : E d → ℝ, ∃ U : Set (E d), IsOpen U ∧ s ⊆ U ∧
      ContDiffOn ℝ (↑n) g U ∧ EqOn g f s := by
  classical
  have hlocal : ∀ i : s, ∃ (g : E d → ℝ) (r : ℝ), 0 < r ∧
      ∀ y ∈ ball i.val r, ContDiffAt ℝ (↑n) g y ∧ (y ∈ s → g y = f y) := by
    intro i
    obtain ⟨g,hg,he⟩ := h i.val i.property
    have hd : ∀ᶠ y in 𝓝 i.val, ContDiffAt ℝ (↑n) g y :=
      hg.eventually (fun heq => hn (WithTop.coe_injective heq))
    have ha : ∀ᶠ y in 𝓝 i.val, y ∈ s → g y = f y := eventually_nhdsWithin_iff.mp he
    have hnh : {y | ContDiffAt ℝ (↑n) g y ∧ (y ∈ s → g y = f y)} ∈ 𝓝 i.val := hd.and ha
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hnh
    exact ⟨g,r,hr,fun _ hy => hb hy⟩
  choose g r hr hg using hlocal
  let b : ∀ i : s, ContDiffBump i.val := fun i =>
    ⟨r i / 4, r i / 2, by linarith [hr i], by linarith [hr i]⟩
  let w (i : s) (x : E d) := b i x * g i x
  have hz (i : s) {x : E d} (hx : x ∉ ball i.val (r i)) :
      (b i : E d → ℝ) =ᶠ[𝓝 x] (fun _ => 0) := by
    have hnot : x ∉ closedBall i.val (r i / 2) :=
      fun hmem => hx (closedBall_subset_ball (half_lt_self (hr i)) hmem)
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot] with y hy
    change ¬ dist y i.val ≤ r i / 2 at hy
    exact (b i).zero_of_le_dist (lt_of_not_ge hy).le
  have hw (i : s) : ContDiff ℝ (↑n) (w i) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ ball i.val (r i)
    · exact (b i).contDiffAt.mul (hg i x hx).1
    · have hzero : w i =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [hz i hx] with y hy
        change b i y = 0 at hy
        simp only [w,hy,zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  let V (i : s) := ball i.val (r i / 4)
  have hcover : s ⊆ ⋃ i, V i := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x,hx⟩,?_⟩
    exact mem_ball_self (div_pos (hr ⟨x,hx⟩) (by norm_num))
  obtain ⟨t,ht⟩ := hs.elim_finite_subcover V (fun _ => isOpen_ball) hcover
  let U := ⋃ i ∈ t, V i
  let A (x : E d) := ∑ i ∈ t, w i x
  let B (x : E d) := ∑ i ∈ t, b i x
  have hA : ContDiff ℝ (↑n) A := ContDiff.sum fun i _ => hw i
  have hB : ContDiff ℝ (↑n) B := ContDiff.sum fun i _ => (b i).contDiff
  have hpos (x : E d) (hx : x ∈ U) : 0 < B x := by
    obtain ⟨i,hi,hix⟩ := mem_iUnion₂.mp hx
    have hone : b i x = 1 := (b i).one_of_mem_closedBall (ball_subset_closedBall hix)
    have hle : b i x ≤ B x :=
      Finset.single_le_sum (f := fun j => b j x) (fun j _ => (b j).nonneg) hi
    exact (zero_lt_one.trans_le (hone.ge.trans hle))
  refine ⟨fun x => A x / B x,U,isOpen_biUnion (fun _ _ => isOpen_ball),ht,?_,?_⟩
  · exact hA.contDiffOn.div hB.contDiffOn (fun x hx => (hpos x hx).ne')
  · intro x hx
    change A x / B x = f x
    apply (div_eq_iff (hpos x (ht hx)).ne').mpr
    unfold A B
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change b i x * g i x = f x * b i x
    by_cases hm : x ∈ ball i.val (r i)
    · rw [(hg i x hm).2 hx,mul_comm]
    · have hb : b i x = 0 := (hz i hm).eq_of_nhds
      rw [hb,zero_mul,mul_zero]

/-- The original first-order interface. -/
theorem compact_c1_extension {d : ℕ} {s : Set (E d)} (hs : IsCompact s)
    (f : E d → ℝ)
    (h : ∀ x ∈ s, ∃ g : E d → ℝ, ContDiffAt ℝ 1 g x ∧ g =ᶠ[𝓝[s] x] f) :
    ∃ g : E d → ℝ, ∃ U : Set (E d), IsOpen U ∧ s ⊆ U ∧
      ContDiffOn ℝ 1 g U ∧ EqOn g f s :=
  compact_scalar_extension_of_finite_order (n := 1) ENat.one_ne_top hs f h

end RitzPk.Completion.Geometry
