import RitzPk.ObstacleYoung

/-! Accumulate directional inequalities in an orthonormal physical basis. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Obstacle.Inverse
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open scoped Classical Topology RealInnerProductSpace

variable {d k : ℕ}

theorem cell_estimate (hd : 0 < d) (k : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Set (E d)), IsCompact K → Convex ℝ K →
      ∀ (z : E d) (r μ : ℝ), 0 < μ → μ ≤ r → closedBall z (r*ρ) ⊆ K → diam K ≤ r →
      ∀ (u : E d → ℝ) (c : Coefficients d k) (U : ℝ), ContDiff ℝ 1 u → 0 ≤ U →
      (∀ x ∈ K, |u x| ≤ U) →
      2*μ^2*(∫ x in K, inner ℝ (gradient u x) (gradient (evalPolynomial c) x)) ≤
        μ^2*(∫ x in K, inner ℝ (gradient (evalPolynomial c) x) (gradient (evalPolynomial c) x))
          + C*U^2*volume.real K := by
  obtain ⟨C,hC,h⟩ := scalar_estimate (d:=d) k ρ hρ
  refine ⟨d*C, by positivity,?_⟩
  intro K hK hc z r μ hμ hm hball hr u c U hu hU hs
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let p := evalPolynomial c
  let Q := fun i => RitzPk.directional (b i) p
  let T := fun i => RitzPk.directional (b i) u
  have hq (i : Fin d) : Q i ∈ totalDegreeSpace d k :=
    directional (show p ∈ totalDegreeSpace d k from ⟨c,rfl⟩) (b i)
  have hbound (i : Fin d) : 2*μ^2*(∫ x in K, T i x * Q i x) ≤
      μ^2*(∫ x in K, (Q i x)^2) + C*U^2*volume.real K :=
    h K hK hc z r μ hμ hm hball hr u _ U hu (hq i) hU hs _ (b.norm_eq_one i).le
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hbound i)
  have hq' (i : Fin d) : Continuous (Q i) := (totalDegree_contDiff (hq i)).continuous
  have ht (i : Fin d) : Continuous (T i) :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 : (∫ x in K, inner ℝ (gradient u x) (gradient p x)) =
      ∑ i, ∫ x in K, T i x * Q i x := by
    simp_rw [inner_gradients_eq_sum b]
    exact integral_finsetSum _ (fun i _ =>
      ((ht i).mul (hq' i)).continuousOn.integrableOn_compact hK)
  have h2 : (∫ x in K, inner ℝ (gradient p x) (gradient p x)) =
      ∑ i, ∫ x in K, (Q i x)^2 := by
    simp_rw [inner_gradients_eq_sum b,←sq]
    exact integral_finsetSum _ (fun i _ =>
      ((hq' i).pow 2).continuousOn.integrableOn_compact hK)
  rw [h1,h2]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  simpa only [mul_assoc] using hsum

end RitzPk.Obstacle.Inverse
