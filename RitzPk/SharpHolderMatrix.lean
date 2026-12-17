import RitzPk.SharpInverse
import RitzPk.Completion.Public.RegularHolderInverse

/-!
# Comparing normalized forward matrix derivatives at two physical points

Write h for the cell diameter. At the points h X⁻¹(x) and h X⁻¹(y), the
r-th derivative of the matrix field h⁻¹ DX(h⁻¹ ·) carries h^(-(r+1)).
At the last order the forward Hölder bound cancels this factor. At
lower orders, use the next derivative on the reference simplex. The
large-distance case follows from the one-point bounds, independently
of the diameter. No segment in the physical cell is required.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.SharpInverse
open RitzMain.Analysis.Sobolev Set Filter Metric
open RitzPk.Completion RitzPk.Completion.Public RitzPk.Completion.Geometry
open RitzPk.Completion.Public.RegularPhysical RitzPk.Completion.Public.FilteredLift
open scoped Topology Classical

variable {d m n r : ℕ} {α : ℝ} {Ω : TopologicalSpace.Opens (E d)}
  {G : RegularGeometryConstants}

/-- The local proof uses neither a bound on inverse derivatives nor
a prior inverse Hölder bound. Both extensions have order m. -/
structure HolderCell (M : MappedMesh Ω) (i : Fin M.n) (m : ℕ) (α : ℝ)
    (G : RegularGeometryConstants) where
  forwardRegular : RegularCellExtension (M.T i) m
  inverseRegular : InverseRegularCellExtension (M.T i) m
  metric : M.MetricBounds G.metric
  forwardBound : ∀ r, 1 ≤ r → r ≤ m → ∀ x ∈ (M.T i).refCell,
    ‖iteratedFDeriv ℝ r (M.T i).forward x‖ ≤ G.forward r * diam (M.T i).cell ^ r
  forwardHolder : ∀ x ∈ (M.T i).refCell, ∀ y ∈ (M.T i).refCell,
    ‖iteratedFDeriv ℝ m (M.T i).forward x - iteratedFDeriv ℝ m (M.T i).forward y‖ ≤
      G.forward (m+1) * diam (M.T i).cell ^ ((m:ℝ)+α) * dist x y ^ α

def holderCell {M : ℕ → MappedMesh Ω} (X : NormalizedHolderMaps M m α G)
    (j : ℕ) (i : Fin (M j).n) : HolderCell (M j) i m α G where
  forwardRegular := X.forwardRegular j i
  inverseRegular := X.inverseRegular j i
  metric := X.metric j
  forwardBound r hr hrm := X.forwardBound r hr hrm j i
  forwardHolder := X.forwardHolder j i

theorem rpow_le_unit_max {a : ℝ} (ha : 0 ≤ a) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    a ^ α ≤ max 1 a := by
  have hm : (1:ℝ) ≤ max 1 a := le_max_left _ _
  apply (Real.rpow_le_rpow ha (le_max_right 1 a) hα).trans
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hm hα'

set_option maxHeartbeats 900000 in
private theorem matrix_delta {T : MappedCell d} (hh : 0 < diam T.cell)
    (f : RegularCellExtension T m) (hr : r < m)
    {x y : E d} (hx : x ∈ T.refCell) (hy : y ∈ T.refCell) :
    ‖iteratedFDeriv ℝ r (matrix T) (diam T.cell • x) -
      iteratedFDeriv ℝ r (matrix T) (diam T.cell • y)‖ ≤
      (diam T.cell ^ (r+1))⁻¹ *
        ‖iteratedFDeriv ℝ (r+1) T.forward x - iteratedFDeriv ℝ (r+1) T.forward y‖ := by
  let h := diam T.cell
  let A := (h⁻¹ • ContinuousLinearMap.id ℝ (E d)).toLinearMap.toAffineMap
  let L := h⁻¹ • ContinuousLinearMap.id ℝ (E d →L[ℝ] E d)
  have hA (z : E d) : A (h • z) = z := inv_smul_smul₀ hh.ne' _
  have hL (v : E d →L[ℝ] E d) : ‖L v‖ ≤ h⁻¹ * ‖v‖ := by
    change ‖h⁻¹ • v‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh)]
  have hD : ‖A.linear.toContinuousLinearMap‖ ≤ h⁻¹ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (inv_pos.mpr hh).le
    intro v
    change ‖h⁻¹ • v‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh)]
  have hf (z : E d) (hz : z ∈ T.refCell) :
      ContDiffAt ℝ r (fderiv ℝ T.forward) (A (h • z)) := by
    rw [hA]
    exact HigherHolder.derivative
      ((f.regular.contDiffAt (f.neighborhood_open.mem_nhds (f.contains hz))).of_le
        (by exact_mod_cast (show r+1 ≤ m from hr)))
  have hp := jet_linear_delta (x := h • x) (y := h • y) A L
    (inv_pos.mpr hh).le (inv_pos.mpr hh).le hL hD (hf _ hx) (hf _ hy)
  rw [hA,hA,inv_pow,← mul_inv_rev,← pow_succ] at hp
  apply hp.trans_eq
  simp only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,← dist_eq_norm]
  rw [(continuousMultilinearCurryRightEquiv' ℝ r (E d) (E d)).symm.isometry.dist_eq]

private theorem small_delta {M : MappedMesh Ω} {i : Fin M.n} (X : HolderCell M i m α G)
    (hα : 0 < α) (hα' : α ≤ 1) (hr : r < m) (hh : 0 < diam (M.T i).cell)
    {x y : E d} (hx : x ∈ (M.T i).cell) (hy : y ∈ (M.T i).cell) (hu : dist x y ≤ 1) :
    ‖iteratedFDeriv ℝ r (matrix (M.T i)) (scaled (M.T i) x) -
      iteratedFDeriv ℝ r (matrix (M.T i)) (scaled (M.T i) y)‖ ≤
      G.forward (r+2) * max 1 G.metric * dist x y ^ α := by
  let T := M.T i
  let h := diam T.cell
  let z := dist (T.inverse x) (T.inverse y)
  have hx' := T.mapsInverse hx
  have hy' := T.mapsInverse hy
  have hz : 0 ≤ z := dist_nonneg
  have hs : h * z ≤ G.metric * dist x y := by
    have hb := (X.metric.2 i _ hx' _ hy').1
    change h / G.metric * z ≤ dist (T.forward (T.inverse x)) (T.forward (T.inverse y)) at hb
    rw [T.rightInverse hx,T.rightInverse hy,div_mul_eq_mul_div,div_le_iff₀ G.metric_pos] at hb
    exact hb.trans_eq (mul_comm _ _)
  apply (matrix_delta hh X.forwardRegular hr hx' hy').trans
  have hp : 0 < h ^ (r+1) := pow_pos hh _
  have ht : 0 ≤ dist x y ^ α := Real.rpow_nonneg dist_nonneg _
  have hG := (G.forward_pos (r+2)).le
  by_cases e : r+1 = m
  · subst m
    apply (mul_le_mul_of_nonneg_left (X.forwardHolder _ hx' _ hy') (inv_pos.mpr hp).le).trans
    calc
      _ = G.forward (r+2) * (h*z)^α := by
        rw [Real.rpow_add hh,Real.rpow_natCast,Real.mul_rpow hh.le hz]
        change (h^(r+1))⁻¹ * (G.forward (r+2) * (h^(r+1) * h^α) * z^α) = _
        field_simp [hp.ne']
        exact mul_right_comm _ _ _
      _ ≤ G.forward (r+2) * (G.metric * dist x y)^α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg hh.le hz) hs hα.le) hG
      _ ≤ _ := by
        rw [Real.mul_rpow G.metric_pos.le dist_nonneg,← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (rpow_le_unit_max G.metric_pos.le hα.le hα') hG) ht
  · have hr' : r+2 ≤ m := by omega
    have hc : Convex ℝ T.refCell := by
      change Convex ℝ (M.T i).refCell
      rw [M.refSimplex]
      exact convex_convexHull ℝ _
    let f := X.forwardRegular
    have hreg (u : E d) (hu : u ∈ T.refCell) : ContDiffAt ℝ (↑(r+2:ℕ)) T.forward u :=
      (f.regular.contDiffAt (f.neighborhood_open.mem_nhds (f.contains hu))).of_le
        (by exact_mod_cast hr')
    have hl := last_lip (n := r+1) hc hreg (X.forwardBound (r+2) (by omega) hr') _ hx' _ hy'
    have hd : dist x y ≤ dist x y ^ α := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hu hα.le hα'
    apply (mul_le_mul_of_nonneg_left hl (inv_pos.mpr hp).le).trans
    calc
      _ = G.forward (r+2) * (h*z) := by
        change (h^(r+1))⁻¹ * (G.forward (r+2) * h^(r+2) * z) = _
        rw [pow_succ h (r+1)]
        field_simp [hp.ne']
      _ ≤ G.forward (r+2) * (G.metric * dist x y) := mul_le_mul_of_nonneg_left hs hG
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right _ _) hG)
          hd dist_nonneg (mul_nonneg hG (zero_le_one.trans (le_max_left _ _)))

set_option maxHeartbeats 1200000 in
/-- Use the next forward derivative only at orders strictly below
the top. For distant pairs a uniform bound on the two jets suffices. -/
theorem matrix_pair (hd : 0 < d) (G : RegularGeometryConstants) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {m : ℕ} {α : ℝ} {Ω : TopologicalSpace.Opens (E d)},
      n < m → 0 < α → α ≤ 1 → ∀ (M : MappedMesh Ω) (i : Fin M.n)
        (_X : HolderCell M i m α G), ∀ x ∈ (M.T i).cell, ∀ y ∈ (M.T i).cell,
          BallPair n B (dist x y ^ α)
            (matrix (M.T i)) (scaled (M.T i) x) (matrix (M.T i)) (scaled (M.T i) y) := by
  let D := 1 + ∑ r ∈ Finset.range (n+3), G.forward r
  have hD : 0 < D := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun r _ => (G.forward_pos r).le)
  have hb (r : ℕ) (hr : r ≤ n+2) : G.forward r ≤ D := by
    have he : r ∈ Finset.range (n+3) := Finset.mem_range.mpr (by omega)
    exact (Finset.single_le_sum (fun s _ => (G.forward_pos s).le) he).trans
      (le_add_of_nonneg_left zero_le_one)
  let B := max (D+D) (D * max 1 G.metric)
  have hDB : D ≤ B := (le_add_of_nonneg_right hD.le).trans (le_max_left _ _)
  refine ⟨B,hD.trans_le hDB,?_⟩
  intro m α Ω hn hα hα' M i X x hx y hy
  let T := M.T i
  have hh := FixedChart.cell_diameter_pos hd M i
  have hb' (z : E d) (hz : z ∈ T.cell) : JetBall n D (matrix T) (scaled T z) :=
    matrix_ball G hn T hh X.forwardRegular _ (T.mapsInverse hz)
      (fun r hr hrm => X.forwardBound r hr hrm _ (T.mapsInverse hz))
      (fun j hj => hb _ (by omega))
  have hx' := hb' _ hx
  have hy' := hb' _ hy
  refine ⟨hx'.mono hDB,hy'.mono hDB,?_⟩
  intro r hr
  rcases le_total (dist x y) 1 with hu | hu
  · apply (small_delta X hα hα' (hr.trans_lt hn) hh hx hy hu).trans
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (hb _ (by omega)) (zero_le_one.trans (le_max_left _ _))).trans
        (le_max_right _ _)) (Real.rpow_nonneg dist_nonneg _)
  · apply (norm_sub_le _ _).trans
    apply (add_le_add (hx'.2 r hr) (hy'.2 r hr)).trans
    exact (le_max_left _ _).trans
      (le_mul_of_one_le_right (hD.trans_le hDB).le (Real.one_le_rpow hu hα.le))

end RitzPk.SharpInverse
