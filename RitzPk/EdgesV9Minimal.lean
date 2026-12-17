import RitzPk.EdgesV9Hull
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace RitzPk.PlanarV5.Regular.Reduce
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory Metric InnerProductSpace
open scoped Classical Topology Distributions ContDiff ENNReal
local notation "V" => E 2
local notation "B" => EuclideanSpace.basisFun (Fin 2) ℝ
variable {Ω : TopologicalSpace.Opens V} {ι : Type} [Fintype ι]
variable {n : ι → V} {b : ι → ℝ}

theorem minimal (h : Cuts Ω n b) (hne : (Ω : Set V).Nonempty)
    (hb : Bornology.IsBounded (Ω : Set V)) :
    ∃ s : Finset ι, s.Nonempty ∧ Cuts Ω (fun i : s => n i) (fun i => b i) ∧
      ∀ i : s, ∃ p : V, inner ℝ (n i) p = b i ∧
        ∀ j : s, j ≠ i → b j < inner ℝ (n j) p := by
  let ok := fun s : Finset ι => ∀ x : V, x ∈ Ω ↔ ∀ i ∈ s, b i < inner ℝ (n i) x
  let S := Finset.univ.filter ok
  have hu : Finset.univ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun x => by simpa using h x⟩
  obtain ⟨s,hs,hm⟩ := S.exists_min_image Finset.card ⟨_,hu⟩
  have ht := (Finset.mem_filter.mp hs).2
  have hs' : s.Nonempty := by
    by_contra hn
    obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp hb
    have hx : (|M|+1) • B (0 : Fin 2) ∈ Ω :=
      (ht _).mpr fun i hi => (hn ⟨i,hi⟩).elim
    have hh := hM _ hx
    rw [norm_smul,(EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1,Real.norm_of_nonneg (by positivity),mul_one] at hh
    linarith [le_abs_self M]
  refine ⟨s,hs',fun x => (ht x).trans ?_,?_⟩
  · exact ⟨fun hh i => hh i i.property, fun hh i hi => hh ⟨i,hi⟩⟩
  intro i
  have hbad : ¬ ok (s.erase i.val) := by
    intro hk
    exact (not_lt_of_ge (hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)))
      (Finset.card_erase_lt_of_mem i.property)
  have hex : ∃ x : V, x ∉ Ω ∧ ∀ j ∈ s.erase i.val, b j < inner ℝ (n j) x := by
    by_contra! hn
    exact hbad fun x => ⟨fun hx j _ => (h x).mp hx j,fun hx => by
      by_contra h0
      obtain ⟨j,hj,hj'⟩ := hn x h0
      exact (hx j hj).not_ge hj'⟩
  obtain ⟨x,hx,hxe⟩ := hex
  have hi : inner ℝ (n i) x ≤ b i := by
    by_contra! h0
    apply hx
    apply (ht _).mpr
    intro j hj
    by_cases e : j = i.val
    · exact e.symm ▸ h0
    exact hxe j (Finset.mem_erase.mpr ⟨e,hj⟩)
  obtain ⟨z,hz⟩ := hne
  have hj := (h _).mp hz i
  let t := (b i - inner ℝ (n i) x)/(inner ℝ (n i) z - inner ℝ (n i) x)
  have hp := sub_pos.mpr (hi.trans_lt hj)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hi) hp.le
  have ht1 : t < 1 := (div_lt_one hp).mpr (by linarith)
  refine ⟨(1-t) • x + t • z,?_,?_⟩
  · rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    have hh := div_mul_cancel₀ (b i - inner ℝ (n i) x) hp.ne'
    change t * _ = _ at hh
    linarith
  intro j hji
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  have ha := hxe j (Finset.mem_erase.mpr ⟨fun he => hji (Subtype.ext he),j.property⟩)
  nlinarith [mul_pos (sub_pos.mpr ht1) (sub_pos.mpr ha),
    mul_nonneg ht0 (sub_nonneg.mpr ((h _).mp hz j).le)]

end RitzPk.PlanarV5.Regular.Reduce
end
