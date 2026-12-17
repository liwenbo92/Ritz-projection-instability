import RitzMain.Realization.C2LevelRayData

/-! On the actual collar solve the perturbed level equation on each fixed
normal ray. The root moves every frontier point strictly inward at all
positive fractions of the displacement. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Set Metric
open scoped NNReal

namespace RitzMain.Geometry
namespace C2LevelRayData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω : Set E} {hC2 : HasOneSidedC2Boundary Ω}

def innerSet (D : C2LevelRayData Ω hC2) : Set E := thickening D.innerRadius (frontier Ω)

def outerSet (D : C2LevelRayData Ω hC2) : Set E := thickening D.outerRadius (frontier Ω)

theorem frontier_subset_innerSet (D : C2LevelRayData Ω hC2) :
    frontier Ω ⊆ D.innerSet := by
  intro x hx
  exact mem_thickening_iff.mpr ⟨x, hx, by simpa only [dist_self] using D.inner_pos⟩

theorem innerSet_subset_outerSet (D : C2LevelRayData Ω hC2) :
    D.innerSet ⊆ D.outerSet :=
  thickening_mono (D.inner_le_outer_half.trans (half_le_self D.outer_pos.le)) _

theorem exists_inward_scalar_correction (D : C2LevelRayData Ω hC2)
    (ε : E → ℝ) {B ell q : ℝ≥0}
    (hε : LipschitzOnWith ell ε D.outerSet)
    (hB : ∀ x ∈ D.outerSet, |ε x| ≤ (B : ℝ))
    (hq : B < q)
    (hWindow : (↑(4 * (q + B)) : ℝ) ≤ D.timeRadius)
    (hSmall : (↑(ell * D.WBound) : ℝ) ≤ 1 / 4) :
    let a := 4 * (q + B)
    let K := a * (D.derivativeLip * D.WBound + D.ρLip * D.WLip) + ell * (1 + a * D.WLip)
    ∃ r : E → ℝ, LipschitzOnWith (4 * K) r D.innerSet ∧
      (∀ x ∈ D.innerSet, |r x| ≤ (a : ℝ) ∧
        D.ρ (levelRay D.W x (r x)) + ε (levelRay D.W x (r x)) + (q : ℝ) = D.ρ x) ∧
      ∀ x ∈ frontier Ω, ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
        levelRay D.W x (θ * r x) ∈ Ω := by
  let a : ℝ≥0 := 4 * (q + B)
  let K : ℝ≥0 := a * (D.derivativeLip * D.WBound + D.ρLip * D.WLip) + ell * (1 + a * D.WLip)
  let μ : ℝ≥0 := 1 / 4
  let f (x : E) (t : ℝ) := levelResidual D.ρ ε D.W x t + (q : ℝ)
  let I := Icc (-(a : ℝ)) (a : ℝ)
  have h0 : (0 : ℝ) ∈ I := ⟨neg_nonpos.mpr a.coe_nonneg, a.coe_nonneg⟩
  have hNegA : -(a : ℝ) ≤ (a : ℝ) := (neg_nonpos.mpr a.coe_nonneg).trans a.coe_nonneg
  have hA : (-(a : ℝ)) ∈ I := ⟨le_rfl, hNegA⟩
  have hA' : (a : ℝ) ∈ I := ⟨hNegA, le_rfl⟩
  have hMaps (x : E) (hx : x ∈ D.innerSet) : MapsTo (levelRay D.W x) I D.outerSet :=
    fun t ht => D.ray_mem x hx t ((abs_le.mpr ht).trans hWindow)
  have hρ := D.ρ_smooth.differentiable (by norm_num)
  have hfCont (x : E) (hx : x ∈ D.innerSet) : ContinuousOn (f x) I := by
    have hRay : Continuous (levelRay D.W x) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hρR := D.ρ_smooth.continuous.comp hRay
    have hεR := hε.continuousOn.comp hRay.continuousOn (hMaps x hx)
    exact ((hρR.continuousOn.add hεR).sub continuousOn_const).add continuousOn_const
  have hF0 (x : E) : f x 0 = ε x + (q : ℝ) := by simp [f, levelResidual, levelRay]
  have hOuter (x : E) (hx : x ∈ D.innerSet) : x ∈ D.outerSet :=
    D.innerSet_subset_outerSet hx
  have hSlope (x : E) (hx : x ∈ D.innerSet) (s : ℝ) (hs : s ∈ I)
      (t : ℝ) (ht : t ∈ I) (hst : s ≤ t) :
      (μ : ℝ) * (t - s) ≤ f x t - f x s := by
    have hSm := lower_slope_along_levelRay hρ D.W x
      (fun u hu => D.ray_derivative_lower x hx u ((abs_le.mpr hu).trans hWindow)) hs ht hst
    have hEq : levelRay D.W x t - levelRay D.W x s = (t - s) • D.W x := by
      simp only [levelRay, add_sub_add_left_eq_sub, sub_smul]
    have hDist : dist (levelRay D.W x t) (levelRay D.W x s) = (t - s) * ‖D.W x‖ := by
      rw [dist_eq_norm, hEq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)]
    have he := hε.dist_le_mul _ (hMaps x hx ht) _ (hMaps x hx hs)
    rw [Real.dist_eq, hDist] at he
    have hErr : |ε (levelRay D.W x t) - ε (levelRay D.W x s)| ≤ (1 / 4 : ℝ) * (t - s) :=
      he.trans (calc
        _ ≤ (ell : ℝ) * ((t - s) * (D.WBound : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (D.W_bound x) (sub_nonneg.mpr hst)) ell.coe_nonneg
        _ = (↑(ell * D.WBound) : ℝ) * (t - s) := by simp only [NNReal.coe_mul]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hSmall (sub_nonneg.mpr hst))
    have hErrLow := (abs_le.mp hErr).1
    dsimp only [f, levelResidual, μ]
    norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    linarith
  have haMu : (μ : ℝ) * (a : ℝ) = (q : ℝ) + (B : ℝ) := by
    norm_num [a, μ, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div] <;> ring
  have hLeft (x : E) (hx : x ∈ D.innerSet) : f x (-(a : ℝ)) ≤ 0 := by
    have hs := hSlope x hx _ hA 0 h0 (neg_nonpos.mpr a.coe_nonneg)
    rw [zero_sub, neg_neg, haMu, hF0] at hs
    have he := (abs_le.mp (hB x (hOuter x hx))).2
    linarith
  have hRight (x : E) (hx : x ∈ D.innerSet) : 0 ≤ f x (a : ℝ) := by
    have hs := hSlope x hx 0 h0 _ hA' a.coe_nonneg
    rw [sub_zero, haMu, hF0] at hs
    have he := (abs_le.mp (hB x (hOuter x hx))).1
    linarith [q.coe_nonneg]
  have hParam (x : E) (hx : x ∈ D.innerSet) (y : E) (hy : y ∈ D.innerSet)
      (t : ℝ) (ht : t ∈ I) : |f x t - f y t| ≤ (K : ℝ) * dist x y := by
    have htA : |t| ≤ (a : ℝ) := abs_le.mpr ht
    have hVar := abs_levelResidual_sub_le hρ D.derivative_lip D.ρ_lip D.W
      D.W_lip D.W_bound hε (hMaps x hx ht) (hMaps y hy ht)
    have hCoeff :
        |t| * ((D.derivativeLip : ℝ) * (D.WBound : ℝ) + (D.ρLip : ℝ) * (D.WLip : ℝ)) +
          (ell : ℝ) * (1 + |t| * (D.WLip : ℝ)) ≤ (K : ℝ) := by
      simp only [K, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one]
      exact add_le_add (mul_le_mul_of_nonneg_right htA (by positivity))
        (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right htA D.WLip.coe_nonneg)) ell.coe_nonneg)
    simpa only [f, add_sub_add_right_eq_sub] using
      hVar.trans (mul_le_mul_of_nonneg_right hCoeff dist_nonneg)
  obtain ⟨r, hLip, hR⟩ := exists_lipschitzOnWith_monotone_roots
    f a.coe_nonneg (show 0 < μ by norm_num [μ]) hfCont hLeft hRight hSlope hParam
  refine ⟨r, ?_, ?_, ?_⟩
  · have hK : K / μ = 4 * K := by
      simp [μ, mul_comm]
    rwa [hK] at hLip
  · intro x hx
    refine ⟨abs_le.mpr (hR x hx).1, ?_⟩
    have hz := (hR x hx).2
    dsimp only [f, levelResidual] at hz
    linarith
  · intro x hx θ hθ hθ'
    have hxI := D.frontier_subset_innerSet hx
    have hxO := hOuter x hxI
    have hq' : (B : ℝ) < (q : ℝ) := hq
    have hFpos : 0 < f x 0 := by
      rw [hF0]
      linarith [(abs_le.mp (hB x hxO)).1]
    have hrNeg : r x < 0 := root_negative_of_pos_at_zero a.coe_nonneg μ.coe_nonneg
      (hR x hxI).1 (hR x hxI).2 hFpos (hSlope x hxI)
    have htNeg : θ * r x < 0 := mul_neg_of_pos_of_neg hθ hrNeg
    have hthetaR : r x ≤ θ * r x := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hθ') (neg_nonneg.mpr hrNeg.le)]
    have htLower : -(a : ℝ) ≤ θ * r x := (hR x hxI).1.1.trans hthetaR
    have htI : θ * r x ∈ I := ⟨htLower, htNeg.le.trans a.coe_nonneg⟩
    have hSm := lower_slope_along_levelRay hρ D.W x
      (fun u hu => D.ray_derivative_lower x hxI u ((abs_le.mpr hu).trans hWindow))
      htI h0 htNeg.le
    have hz := (D.signs x hxO).2.1.mpr hx
    have hRayZero : levelRay D.W x 0 = x := by simp [levelRay]
    rw [hRayZero, hz] at hSm
    apply ((D.signs _ (hMaps x hxI htI)).1).mp
    linarith

end C2LevelRayData
end RitzMain.Geometry
