import RitzPk.Completion.Public.PolynomialLowerTaylor

/-! Transfer the estimates on canonical node data to an arbitrarily
small reference child. A factor of H is recovered at each use of
the affine normalization in the forward direction. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.NodalImage
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentFixed FixedChart Set Metric Filter
open scoped Classical Topology NNReal

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {A L H : ℝ} {C : ℕ → ℝ}

theorem local_error (M : MappedMesh Ω) (i : Fin M.n) (hq : 0 < q)
    (hA : 0 < A) (hL : 0 < L) (hC : ∀ j, 0 < C j) (hnode : NodeRates d q C)
    (hH : 0 < H) (hu : H ≤ 1) (he : AffineControl (toRaw M i) H L)
    (hp : ModelOn (M.T i).forward (M.T i).refCell q A H) :
    (∀ x ∈ (M.T i).refCell, ∀ y ∈ (M.T i).refCell,
      dist (poly M q i x - (M.T i).forward x) (poly M q i y - (M.T i).forward y) ≤
        (A+A*C 1*L)*H^q*dist x y) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ q → ∀ x ∈ (M.T i).refCell,
      ‖iteratedFDeriv ℝ j (poly M q i) x‖ ≤ A + A*C j*L^j := by
  exact local_error_order (r := q) M i hq le_rfl (Nat.le_succ _) hA hL hC hnode hH hu he hp

theorem shrinkage {R : FixedRealization Ω} (S : RawSubdivision R) (i : Fin S.mesh.n) :
    diam (S.mesh.T i).refCell ≤ commonChartBound R * diam (S.mesh.T i).cell := by
  have hb := (image_diameter_bounds _ (common_biLipschitz R (S.parent i))
    (S.referenceInto i) (Host.chart_ref_compact (S.mesh.T i))).1
  rw [S.original_image] at hb
  rw [mul_comm]
  exact (div_le_iff₀ (commonChartBound_pos R)).mp hb

theorem forward_scale {R : FixedRealization Ω} (S : RawSubdivision R) (i : Fin S.mesh.n)
    (Y : Stage S.realization q) (hL : 0 < L)
    (he : AffineControl (toRaw S.mesh i) (diam (S.mesh.T i).refCell) L) {c : ℝ} (hc : 0 < c)
    (j : ℕ) (hb : ∀ z ∈ (S.mesh.T i).refCell, ‖iteratedFDeriv ℝ j (poly S.mesh q i) z‖ ≤ c)
    (x : E d) (hx : x ∈ (Y.mesh.T i).refCell) :
    ‖iteratedFDeriv ℝ j (Y.mesh.T i).forward x‖ ≤
      (c * (L*commonChartBound R*2)^j) * diam (Y.mesh.T i).cell ^ j := by
  let e := toRaw S.mesh i
  have hx' : e x ∈ (S.mesh.T i).refCell :=
    (Host.reparametrizeCell_parent (Y.raw.T i) (toRaw Y.raw i)).1.mapsTo hx
  have hl : ‖e.linear.toContinuousLinearMap‖ ≤ L*commonChartBound R*2*diam (Y.mesh.T i).cell := by
    have h := ChildAffine.linear_norm_of_dist e (mul_nonneg hL.le diam_nonneg)
      (fun u v => (he u v).2)
    apply h.trans
    rw [mul_assoc (L*_) 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((shrinkage S i).trans
      (mul_le_mul_of_nonneg_left (Y.toMotion.diam_bounds i).1
        (commonChartBound_pos R).le)) hL.le
  rw [mul_assoc c,← mul_pow]
  exact (ChildAffine.iteratedFDeriv_comp_affine_norm (poly S.mesh q i) e j x).trans
    (mul_le_mul (hb _ hx') (pow_le_pow_left₀ (norm_nonneg _) hl j) (by positivity) hc.le)

end RitzPk.Completion.Public.PolynomialHistory.NodalImage
