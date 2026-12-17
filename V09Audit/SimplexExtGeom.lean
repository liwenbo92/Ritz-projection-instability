import RitzPk.PresentationFaces
import RitzPk.Completion.Geometry.CompactExtension

/-! Working in label space, one coordinate carries the slack in the simplex
equation. This gives a full-dimensional closed preimage for jets. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Presentation
open RitzMain.Analysis.Sobolev Set Metric Filter
open scoped Topology NNReal Classical

variable {N : ℕ}

theorem collapse_regular (σ : Finset (Fin N)) (j : Fin N) (q : ℕ) :
    ContDiff ℝ q (collapse σ j) := by
  have hs (i : Fin N) : ContDiff ℝ q (fun t : E N => t i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N => ℝ) i).contDiff
  have hsum : ContDiff ℝ q (fun t : E N => ∑ k ∈ σ, t k) :=
    ContDiff.sum fun k _ => hs k
  apply (contDiff_piLp 2).mpr
  intro i
  change ContDiff ℝ q (fun t : E N => (if i ∈ σ then t i else 0) +
    (if i = j then 1 - ∑ k ∈ σ, t k else 0))
  apply ContDiff.add
  · by_cases hi : i ∈ σ
    · simpa only [if_pos hi] using hs i
    · simp only [if_neg hi]; exact contDiff_const
  · by_cases hi : i = j
    · simp only [if_pos hi]; exact contDiff_const.sub hsum
    · simp only [if_neg hi]; exact contDiff_const

theorem collapse_bary (σ : Finset (Fin N)) (j : Fin N) (x y : E N) {a b : ℝ}
    (hab : a+b = 1) :
    collapse σ j (a • x+b • y) = a • collapse σ j x + b • collapse σ j y := by
  ext i
  change (if i ∈ σ then a * x i + b * y i else 0) +
      (if i = j then 1 - ∑ k ∈ σ, (a * x k + b * y k) else 0) =
    a * ((if i ∈ σ then x i else 0) + (if i = j then 1 - ∑ k ∈ σ, x k else 0)) +
    b * ((if i ∈ σ then y i else 0) + (if i = j then 1 - ∑ k ∈ σ, y k else 0))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  split_ifs <;> linarith

theorem collapse_convex (σ : Finset (Fin N)) (j : Fin N) :
    Convex ℝ (collapse σ j ⁻¹' face σ) := by
  intro x hx y hy a b ha hb hab
  rw [mem_preimage,collapse_bary σ j x y hab]
  exact face_convex σ hx hy ha hb hab

theorem collapse_face {σ : Finset (Fin N)} {j : Fin N} (hj : j ∈ σ)
    {t : E N} (h : ∀ i ∈ σ, 0 ≤ collapse σ j t i) : collapse σ j t ∈ face σ := by
  have hout (i : Fin N) (hi : i ∉ σ) : collapse σ j t i = 0 := by
    simp [collapse,hi,(ne_of_mem_of_not_mem hj hi).symm]
  refine ⟨fun i => ?_,hout,?_⟩
  · by_cases hi : i ∈ σ
    · exact h i hi
    · exact (hout i hi).ge
  · simp only [collapse,WithLp.ofLp_toLp,Finset.sum_add_distrib,Finset.sum_ite_eq',
      Finset.mem_univ,if_true,← Finset.sum_filter]
    simp

theorem collapse_interior (σ : Finset (Fin N)) {j : Fin N} (hj : j ∈ σ) :
    (interior (collapse σ j ⁻¹' face σ)).Nonempty := by
  let c := ((σ.card : ℝ) + 1)⁻¹
  let x : E N := WithLp.toLp 2 (fun _ => c)
  have hc : 0 < c := by unfold c; positivity
  have h : ∀ᶠ y in 𝓝 x, ∀ i ∈ σ, 0 < collapse σ j y i := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro hi
    have hpos : 0 < collapse σ j x i := by
      simp only [collapse,x,WithLp.ofLp_toLp,if_pos hi,Finset.sum_const,nsmul_eq_mul]
      split
      · have hmul : ((σ.card : ℝ) + 1)*c = 1 := mul_inv_cancel₀ (by positivity)
        linarith
      · simpa
    have hc' : Continuous (fun y => collapse σ j y i) :=
      (scalar_smooth i).continuous.comp (collapse_regular σ j 1).continuous
    exact hc'.continuousAt.eventually (lt_mem_nhds hpos)
  refine ⟨x,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [h] with y hy
  exact collapse_face hj (fun i hi => (hy i hi).le)

end RitzPk.Presentation
end
