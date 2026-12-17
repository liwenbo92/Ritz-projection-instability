import RitzPk.ObstacleValue

/-! P27 (3.1), with the true full affine degree-k Ritz operator.
The ambient bounded open set, d, k and the shape bound are fixed before
the domain, mesh and source. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Obstacle.Inverse
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open scoped Classical Topology RealInnerProductSpace

variable {d k : ℕ}
open scoped Distributions ENNReal
variable {D : TopologicalSpace.Opens (E d)} {κ : ℝ}

theorem norm_algebra {μ x v g U A C P : ℝ} (hμ : 0 < μ) (hU : 0 ≤ U)
    (hA : 0 < A) (hC : 0 < C) (hP : 0 < P) (hv : 0 ≤ v)
    (hx : μ^d * x^2 ≤ A*v^2) (hp : v ≤ P*g)
    (he : μ^2 * g^2 ≤ C*U^2) :
    x ≤ Real.sqrt (A*P^2*C)*μ^(-(1+(d:ℝ)/2))*U := by
  apply le_of_sq_le_sq _ (by positivity)
  have hpow : (μ^(-(1+(d:ℝ)/2)))^2 = (μ^2*μ^d)⁻¹ := by
    rw [Real.rpow_neg hμ.le,inv_pow,←Real.rpow_mul_natCast hμ.le]
    push_cast
    rw [show (1+(d:ℝ)/2)*2 = 2+d by ring,Real.rpow_add hμ,Real.rpow_natCast]
    norm_num
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),hpow,mul_right_comm _ (μ^2*μ^d)⁻¹,
    ←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ = μ^2*(μ^d*x^2) := by ring
    _ ≤ μ^2*(A*(P*g)^2) := mul_le_mul_of_nonneg_left
      (hx.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hp _) hA.le)) (sq_nonneg _)
    _ = A*P^2*(μ^2*g^2) := by ring
    _ ≤ A*P^2*(C*U^2) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

theorem ritz_upper (hd : 2 ≤ d) (k : ℕ) (hk : 0 < κ)
    (Ω : TopologicalSpace.Opens (E d)) (hb : Bornology.IsBounded (Ω : Set (E d))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : TopologicalSpace.Opens (E d)), D ≤ Ω →
      (D : Set (E d)).Nonempty → ∀ (hD : Bornology.IsBounded (D : Set (E d)))
      (M : BoundaryFittedMesh D), M.ShapeBound κ → 0 < M.minDiameter →
      ∀ w : TestFunction D ℝ ⊤,
        physicalEssentialSup D (simplicialPkRitz hd D hD k M.complex M.finite_faces
          M.carrier_eq (H01_test D w)) ≤
          ENNReal.ofReal (C*M.minDiameter^(-(1+(d:ℝ)/2))*
            (physicalEssentialSup D (H01_test D w)).toReal) := by
  obtain ⟨C,hC,henergy⟩ := energy (by omega : 0 < d) k hk hb.isCompact_closure
  obtain ⟨A,hA,hvalue⟩ := value (by omega : 0 < d) k hk
  obtain ⟨P,hP,hp⟩ := exists_H01_poincare hd Ω hb
  refine ⟨Real.sqrt (A*P^2*C),by positivity,?_⟩
  intro D hsub hne hD M hs hμ w
  let v := simplicialPkRitz hd D hD k M.complex M.finite_faces M.carrier_eq (H01_test D w)
  have hv : v ∈ simplicialFullPk D k M.complex :=
    simplicialPkRitz_mem hd D hD k _ M.finite_faces M.carrier_eq _
  have hr : H01_dirichlet D v v = H01_dirichlet D (H01_test D w) v :=
    simplicialPkRitz_variational hd D hD k _ M.finite_faces M.carrier_eq _ ⟨v,hv⟩
  have hfin : physicalEssentialSup D (H01_test D w) ≠ ⊤ := by
    change eLpNorm ((testPairLinear D w).1 : E d → ℝ) ∞ (volume.restrict (D : Set (E d))) ≠ ⊤
    rw [eLpNorm_congr_ae (ae_restrict_of_ae (testPairLinear_value_ae D w))]
    exact (w.continuous.memLp_of_hasCompactSupport w.hasCompactSupport).2.ne
  have he := henergy D (fun _ hx => subset_closure (hsub hx)) hne M hs hμ w v _
    ENNReal.toReal_nonneg (source_bound D w hfin) hv hr
  have hpi := hp (H01_inclusion hsub v)
  rw [H01_inclusion_gradient,H01_inclusion_value] at hpi
  rw [physicalEssentialSup,eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [hvalue D hne M hs hμ v hv] with x hx
  rw [Real.norm_eq_abs]
  exact norm_algebra hμ ENNReal.toReal_nonneg hA hC hP (norm_nonneg _) hx hpi he

end RitzPk.Obstacle.Inverse
