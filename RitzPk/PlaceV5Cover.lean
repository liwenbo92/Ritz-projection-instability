import RitzPk.PlaceV5Order
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace RitzPk.CornerV5.Placing
open Finset RitzMain.Geometry.Collar
open scoped Classical Topology
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

open Filter

theorem solve (v : ι → E) (p : ι → ℕ) (inj : Function.Injective p) (x : E)
    (hx : x ∈ convexHull ℝ (Set.range v)) :
    ∃ s : Finset ι, Legal v p s ∧ s.Nonempty ∧ x ∈ convexHull ℝ (v '' (s : Set ι)) := by
  let S := {w : ι → ℝ | (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∑ i, w i • v i) = x}
  have hc : IsClosed S := by
    unfold S
    rw [Set.setOf_and,Set.setOf_and,Set.setOf_forall]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const))
  have hk : IsCompact S := by
    apply (isCompact_Icc (a:=(0:ι → ℝ)) (b:=fun _ => 1)).of_isClosed_subset hc
    intro w hw
    exact ⟨hw.1,fun i => (single_le_sum (f:=w) (fun j _ => hw.1 j) (mem_univ i)).trans_eq hw.2.1⟩
  have hn : S.Nonempty := by
    have hy : x ∈ convexHull ℝ (v '' (↑(univ : Finset ι) : Set ι)) := by simpa
    obtain ⟨w,hw,hs,_,he⟩ := (hull_image _ _ _).mp hy
    exact ⟨w,hw,hs,he⟩
  obtain ⟨w,⟨hw,hs,he⟩,hm⟩ := choose_low p inj S hk hn
  let s := univ.filter (fun i => 0 < w i)
  have hz : ∀ i, i ∉ s → w i = 0 := fun i hi =>
    le_antisymm (le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)) (hw i)
  refine ⟨s,?_,?_,(hull_image _ _ _).mpr ⟨w,hw,hs,hz,he⟩⟩
  · intro d hd ho i hi
    have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j, 0 ≤ w j + t*d j := by
      refine eventually_all.mpr fun j => ?_
      by_cases hj : j ∈ s
      · have c : Continuous (fun t : ℝ => w j + t*d j) := by fun_prop
        have a : 0 < w j + 0*d j := by simpa using (mem_filter.mp hj).2
        exact ((c.continuousWithinAt (s:=Set.Ioi 0) (x:=0)).eventually
          (lt_mem_nhds a)).mono fun _ ha => le_of_lt ha
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact add_nonneg (hw j) (mul_nonneg (le_of_lt ht) (ho _ hj))
    obtain ⟨t,ht,hpos⟩ := (hp.and self_mem_nhdsWithin).exists
    have hy : (fun j => w j + t*d j) ∈ S := by
      refine ⟨ht,?_,?_⟩
      · rw [sum_add_distrib,← mul_sum,hs,hd.1,mul_zero,add_zero]
      simp only [add_smul,mul_smul,sum_add_distrib,← smul_sum,hd.2,he,smul_zero,add_zero]
    have hh := hm _ hy i (fun j hj => by simp [hi j hj])
    exact nonneg_of_mul_nonneg_right (by simpa using hh : 0 ≤ t*d i) hpos
  by_contra hn
  have : ∑ i, w i = 0 := sum_eq_zero fun i _ => hz i fun h => hn ⟨i,h⟩
  linarith

end RitzPk.CornerV5.Placing
