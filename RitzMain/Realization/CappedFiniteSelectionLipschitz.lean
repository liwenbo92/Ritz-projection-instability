import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

set_option autoImplicit false

namespace RitzMain.Geometry.Suspension
open Filter Set Topology
open scoped NNReal

noncomputable section

private theorem finiteSelection_local_bound {ι : Type*} [Finite ι] {f : ℝ → ℝ}
    {a : ι → ℝ → ℝ} {K : ℝ≥0} (hf : Continuous f)
    (ha : ∀ i, LipschitzWith K (a i)) (hsel : ∀ x, ∃ i, f x = a i x) (x : ℝ) :
    ∀ᶠ y in 𝓝 x, dist (f y) (f x) ≤ (K : ℝ) * dist y x := by
  have he : ∀ᶠ y in 𝓝 x, ∀ i, f y = a i y → f x = a i x := by
    apply eventually_all.mpr
    intro i
    by_cases hx : f x = a i x
    · exact Eventually.of_forall (fun _ _ => hx)
    · have hn : ∀ᶠ y in 𝓝 x, f y ≠ a i y :=
        (isClosed_eq hf (ha i).continuous).isOpen_compl.mem_nhds hx
      filter_upwards [hn] with y hy
      exact fun h => (hy h).elim
  filter_upwards [he] with y hy
  obtain ⟨i, hi⟩ := hsel y
  rw [hi, hy i hi]
  exact (ha i).dist_le_mul y x

private theorem scalar_lipschitz_of_local_dist_bound {f : ℝ → ℝ} {K : ℝ≥0}
    (hf : Continuous f)
    (hloc : ∀ x, ∀ᶠ y in 𝓝 x, dist (f y) (f x) ≤ (K : ℝ) * dist y x) :
    LipschitzWith K f := by
  have one_sided (x y : ℝ) : f y ≤ f x + (K : ℝ) * dist x y := by
    let γ : ℝ → ℝ := AffineMap.lineMap x y
    let g : ℝ → ℝ := f ∘ γ
    let L : ℝ := (K : ℝ) * dist x y
    have hγ : Continuous γ := AffineMap.lineMap_continuous
    have hg : Continuous g := hf.comp hγ
    have hb : ∀ ⦃t : ℝ⦄, t ∈ Icc 0 1 → g t ≤ g 0 + L * t := by
      apply image_le_of_liminf_slope_right_le_deriv_boundary hg.continuousOn
        (by simp) (by fun_prop)
      · intro t _
        have hd : HasDerivAt (fun z : ℝ => g 0 + L * z) L t := by
          simpa using ((hasDerivAt_id t).const_mul L).const_add (g 0)
        exact hd.hasDerivWithinAt
      · intro t _ r hr
        have he : ∀ᶠ z in 𝓝[>] t,
            dist (g z) (g t) ≤ (K : ℝ) * dist (γ z) (γ t) :=
          ((hγ.continuousAt.tendsto.eventually (hloc (γ t))).filter_mono nhdsWithin_le_nhds)
        apply Eventually.frequently
        filter_upwards [he, self_mem_nhdsWithin] with z hz hzt
        have hpos : 0 < z - t := sub_pos.mpr hzt
        have hd : dist (γ z) (γ t) = (z - t) * dist x y := by
          rw [dist_lineMap_lineMap, Real.dist_eq, abs_of_pos hpos]
        rw [hd, Real.dist_eq] at hz
        have hs : slope g t z ≤ L := by
          rw [slope_def_field, div_le_iff₀ hpos]
          have hle := le_abs_self (g z - g t)
          dsimp [L]
          nlinarith
        exact hs.trans_lt hr
    have h := hb (t := 1) (by constructor <;> norm_num)
    simpa [g, γ, L] using h
  apply LipschitzWith.of_le_add_mul K
  intro x y
  simpa only [dist_comm] using one_sided y x

theorem finiteScalarSelection_lipschitz {ι : Type*} [Finite ι] {f : ℝ → ℝ}
    {a : ι → ℝ → ℝ} {K : ℝ≥0} (hf : Continuous f)
    (ha : ∀ i, LipschitzWith K (a i)) (hsel : ∀ x, ∃ i, f x = a i x) :
    LipschitzWith K f :=
  scalar_lipschitz_of_local_dist_bound hf (finiteSelection_local_bound hf ha hsel)

theorem finiteScalarSelection_lipschitzOn_convex {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite ι] {S : Set E} {f : E → ℝ} {a : ι → E → ℝ} {K : ℝ≥0}
    (hS : Convex ℝ S) (hf : ContinuousOn f S) (ha : ∀ i, LipschitzWith K (a i))
    (hsel : ∀ x ∈ S, ∃ i, f x = a i x) : LipschitzOnWith K f S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  let clip : ℝ → ℝ := fun z => max 0 (min z 1)
  let γ : ℝ → E := (AffineMap.lineMap x y) ∘ clip
  have hclip : LipschitzWith 1 clip := (LipschitzWith.id.min_const (1 : ℝ)).const_max 0
  have hγ : LipschitzWith (nndist x y) γ := by
    simpa only [γ, mul_one] using (lipschitzWith_lineMap (𝕜 := ℝ) x y).comp hclip
  have hγS (r : ℝ) : γ r ∈ S := by
    apply hS.lineMap_mem hx hy
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hγ0 : γ 0 = x := by norm_num [γ, clip]
  have hγ1 : γ 1 = y := by norm_num [γ, clip]
  have hlip : LipschitzWith (K * nndist x y) (f ∘ γ) :=
    finiteScalarSelection_lipschitz (a := fun i => a i ∘ γ)
      (hf.comp_continuous hγ.continuous hγS) (fun i => (ha i).comp hγ) (fun r => hsel _ (hγS r))
  have hd := hlip.dist_le_mul (0 : ℝ) 1
  have h01 : dist (0 : ℝ) 1 = 1 := by norm_num [Real.dist_eq]
  simpa only [Function.comp_apply, hγ0, hγ1, NNReal.coe_mul, coe_nndist, h01, mul_one] using hd

private theorem continuousAffine_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E →ᴬ[ℝ] ℝ) : LipschitzWith ‖a.contLinear‖₊ (a : E → ℝ) := by
  rw [a.decomp]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Pi.add_apply, Function.const_apply, dist_add_right] using
    a.contLinear.lipschitz.dist_le_mul x y

theorem finiteAffineSelection_lipschitzOn_convex {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite ι] {S : Set E} {f : E → ℝ} (a : ι → E →ᴬ[ℝ] ℝ)
    (hS : Convex ℝ S) (hf : ContinuousOn f S) (hsel : ∀ x ∈ S, ∃ i, f x = a i x) :
    ∃ K, LipschitzOnWith K f S := by
  letI : Fintype ι := Fintype.ofFinite ι
  let K : ℝ≥0 := ∑ i, ‖(a i).contLinear‖₊
  refine ⟨K, finiteScalarSelection_lipschitzOn_convex (a := fun i => a i) hS hf ?_ hsel⟩
  intro i
  exact (continuousAffine_lipschitz (a i)).weaken
    (Finset.single_le_sum (f := fun j => ‖(a j).contLinear‖₊) (fun j _ => (show (0 : ℝ≥0) ≤ ‖(a j).contLinear‖₊ from zero_le)) (Finset.mem_univ i))

end
end RitzMain.Geometry.Suspension
