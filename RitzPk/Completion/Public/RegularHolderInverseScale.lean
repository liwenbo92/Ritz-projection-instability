import RitzPk.Completion.Public.RegularHolderJet
import RitzPk.Completion.Public.RegularHolderInverseJets
import RitzPk.Completion.Public.RegularFilteredInverse

/-!
# Two-point control for the diameter-scaled inverse

At two physical points x,y use the two inverse charts centered there.
The distance variable for both jets is (dist x y / diam T.cell)^α.
Every mean-value estimate is on the convex reference simplex.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularPhysical.InverseScale
open RitzMain.Analysis.Sobolev Set Filter Metric
open RitzPk.Completion.Geometry FilteredLift
open scoped Topology Classical BigOperators

variable {d m n : ℕ} {α W : ℝ}

/-- The matrix is h⁻¹ DF. Only its highest derivative requires the
forward Hölder estimate. The excess factor h^(m+α-1) is at most one. -/
theorem matrix_top {T : MappedCell d} (ha : 0 < α) (hW : 0 ≤ W)
    (hh : 0 < diam T.cell) (hu : diam T.cell ≤ 1)
    (hf : Variation (n+1) T.refCell α (W * diam T.cell ^ (((n+1:ℕ):ℝ)+α)) T.forward)
    {x y : E d} (hx : x ∈ T.refCell) (hy : y ∈ T.refCell) :
    ‖iteratedFDeriv ℝ n (matrix T) x - iteratedFDeriv ℝ n (matrix T) y‖ ≤ W * dist x y ^ α := by
  let h := diam T.cell
  let L := h⁻¹ • ContinuousLinearMap.id ℝ (E d →L[ℝ] E d)
  have hL (v : E d →L[ℝ] E d) : ‖L v‖ ≤ h⁻¹ * ‖v‖ := by
    change ‖h⁻¹ • v‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh)] <;> exact le_rfl
  have hI : ‖(AffineMap.id ℝ (E d)).linear.toContinuousLinearMap‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul] <;> exact le_rfl
  have hscale := jet_linear_delta (x := x) (y := y) (f := fderiv ℝ T.forward)
    (AffineMap.id ℝ (E d)) L (inv_pos.mpr hh).le zero_le_one hL hI
    (hf.derivative.reg _ hx) (hf.derivative.reg _ hy)
  simp only [AffineMap.id_apply,one_pow,mul_one] at hscale
  have hp : h ^ (((n+1:ℕ):ℝ)+α) ≤ h := by
    have he : (1:ℝ) ≤ (((n+1:ℕ):ℝ)+α) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hh.le hu zero_le_one he
  apply hscale.trans
  apply (mul_le_mul_of_nonneg_left (hf.derivative.bound _ hx _ hy) (inv_pos.mpr hh).le).trans
  calc
    _ ≤ h⁻¹ * (W*h * dist x y ^ α) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hW)
        (Real.rpow_nonneg dist_nonneg _)) (inv_pos.mpr hh).le
    _ = W * dist x y ^ α := by
      have hh' : h ≠ 0 := hh.ne'
      field_simp [hh'] <;> ring

set_option maxHeartbeats 1800000 in
/-- A uniform closed-cell estimate for all positive and zero orders up
through n, with the physical points already pulled back. -/
theorem matrix_pair (hd : 0 < d) (G : RegularGeometryConstants) (hn : n < m)
    (ha : 0 < α) (ha' : α ≤ 1) (hW : 0 ≤ W) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Ω : TopologicalSpace.Opens (E d)} (M : ℕ → MappedMesh Ω)
      (X : ForwardMaps M m G), (∀ j, (M j).maxDiameter ≤ 1) →
      ∀ j i, Variation m ((M j).T i).refCell α
        (W * diam ((M j).T i).cell ^ ((m:ℝ)+α)) ((M j).T i).forward →
      ∀ x ∈ ((M j).T i).cell, ∀ y ∈ ((M j).T i).cell,
        BallPair n B ((dist x y / diam ((M j).T i).cell)^α)
          (matrix ((M j).T i)) (((M j).T i).inverse x)
          (matrix ((M j).T i)) (((M j).T i).inverse y) := by
  obtain ⟨D,hD,hb⟩ := forward_ball (d := d) G (show m-1 < m by omega)
  let B := max D (max (D*G.metric) (W*G.metric^α))
  have hDB : D ≤ B := le_max_left _ _
  refine ⟨B,hD.trans_le hDB,?_⟩
  intro Ω M X hs j i hf x hx y hy
  let T := (M j).T i
  let h := diam T.cell
  let z := dist x y / h
  have hh : 0 < h := FixedChart.cell_diameter_pos hd (M j) i
  have hu : h ≤ 1 := (FixedChart.cell_diameter_bounds (M j) i).2.trans (hs j)
  have hz : 0 ≤ z := div_nonneg dist_nonneg hh.le
  have hz' : z ≤ 1 := (div_le_one hh).mpr (dist_le_diam_of_mem T.compactCell.isBounded hx hy)
  have ht := Real.rpow_nonneg hz α
  have hL := G.metric_pos
  have hx' := T.mapsInverse hx
  have hy' := T.mapsInverse hy
  have hdist : dist (T.inverse x) (T.inverse y) ≤ G.metric*z := by
    have hm := ((X.first.metric j).2 i _ hx' _ hy').1
    change h/G.metric * dist (T.inverse x) (T.inverse y) ≤
      dist (T.forward (T.inverse x)) (T.forward (T.inverse y)) at hm
    rw [T.rightInverse hx,T.rightInverse hy,div_mul_eq_mul_div,div_le_iff₀ hL] at hm
    rw [show z = dist x y / h from rfl,← mul_div_assoc,le_div_iff₀ hh,mul_comm,mul_comm G.metric]
    exact hm
  have hball (u : E d) (hu : u ∈ T.refCell) : JetBall (m-1) D (matrix T) u :=
    hb M X hs j i hh _ hu
  have hsmall (u : E d) (hu : u ∈ T.refCell) : JetBall n B (matrix T) u :=
    ⟨(hball u hu).1.of_le (by exact_mod_cast (show n ≤ m-1 by omega)),
      fun r hr => ((hball u hu).2 r (by omega)).trans hDB⟩
  refine ⟨hsmall _ hx',hsmall _ hy',?_⟩
  intro r hr
  by_cases e : r+1 = m
  · subst m
    have hm := matrix_top (T := T) (n := r) ha hW hh hu hf hx' hy'
    apply hm.trans
    apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdist ha.le) hW).trans
    rw [Real.mul_rpow hL.le hz,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) ht
  · have hr' : r+1 ≤ m-1 := by omega
    have hc : Convex ℝ T.refCell := by
      change Convex ℝ ((M j).T i).refCell
      rw [(M j).refSimplex]
      exact convex_convexHull ℝ _
    have hreg (u : E d) (hu : u ∈ T.refCell) : ContDiffAt ℝ (↑(r+1:ℕ)) (matrix T) u :=
      (hball u hu).1.of_le (by exact_mod_cast hr')
    have hd' := last_lip hc hreg (fun u hu => (hball u hu).2 (r+1) hr') _ hx' _ hy'
    have hzt : z ≤ z^α := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hz hz' ha.le ha'
    apply hd'.trans
    apply (mul_le_mul_of_nonneg_left hdist hD.le).trans
    rw [← mul_assoc]
    exact mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) hzt hz
      (hD.trans_le hDB).le

set_option maxHeartbeats 2000000 in
/-- Compose the two chart tails first with their matrix jets, then with
the fixed reciprocal. The order of the chart tail increases by one. -/
theorem chart_pair (hd : 0 < d) (G : RegularGeometryConstants) (hn : n ≤ m)
    (ha : 0 < α) (ha' : α ≤ 1) (hW : 0 ≤ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : TopologicalSpace.Opens (E d)} (M : ℕ → MappedMesh Ω)
      (X : ForwardMaps M m G), (∀ j, (M j).maxDiameter ≤ 1) →
      ∀ j i, Variation m ((M j).T i).refCell α
        (W * diam ((M j).T i).cell ^ ((m:ℝ)+α)) ((M j).T i).forward →
      ∀ x ∈ interior ((M j).T i).cell, ∀ y ∈ interior ((M j).T i).cell,
        TailPair n C ((dist x y / diam ((M j).T i).cell)^α)
          (chart ((M j).T i) x) 0 (chart ((M j).T i) y) 0 := by
  induction n with
  | zero =>
    refine ⟨1,zero_lt_one,?_⟩
    intro Ω M X hs j i hf x hx y hy
    exact ⟨⟨chart_smooth (X.inverseRegular j i) (interior_subset hx) hn,
        fun r hr hr' => by omega⟩,
      ⟨chart_smooth (X.inverseRegular j i) (interior_subset hy) hn,
        fun r hr hr' => by omega⟩,fun r hr hr' => by omega⟩
  | succ n ih =>
    obtain ⟨A,hA,ha₀⟩ := ih (by omega)
    obtain ⟨B,hB,hb⟩ := matrix_pair hd G (show n < m from hn) ha ha' hW
    obtain ⟨P,hP,hp⟩ := compose_pair n (E d) (E d) (E d →L[ℝ] E d) A B hA.le hB.le
    obtain ⟨K,hK,hk⟩ := reciprocal_pair d n G.metric P G.metric_pos
    obtain ⟨C,hC,hc⟩ := compose_pair n (E d) (E d →L[ℝ] E d) (E d →L[ℝ] E d) P K hP.le hK.le
    refine ⟨C,hC,?_⟩
    intro Ω M X hs j i hf x hx y hy
    let T := (M j).T i
    let t := (dist x y / diam T.cell)^α
    have ht : 0 ≤ t := Real.rpow_nonneg (div_nonneg dist_nonneg diam_nonneg) _
    have hx' := interior_subset hx
    have hy' := interior_subset hy
    have hmx := matrix_bounds hd (M j) (X.first.metric j) i (X.first.forwardRegular j i)
      (T.mapsInverse hx')
    have hmy := matrix_bounds hd (M j) (X.first.metric j) i (X.first.forwardRegular j i)
      (T.mapsInverse hy')
    have hmat : BallPair n B t (matrix T) (chart T x 0) (matrix T) (chart T y 0) := by
      rw [chart_zero,chart_zero]
      exact hb M X hs j i hf x hx' y hy'
    have hprod := hp _ _ _ _ 0 0 t ht (ha₀ M X hs j i hf x hx y hy) hmat
    have hk' : BallPair n K t (Ring.inverse : (E d →L[ℝ] E d) → (E d →L[ℝ] E d))
        (matrix T (chart T x 0)) Ring.inverse (matrix T (chart T y 0)) := by
      refine hk _ _ ?_ ?_ ?_ ?_ t ht hprod.dist_le
      · rw [chart_zero]; exact hmx.1
      · rw [chart_zero]; exact hmx.2
      · rw [chart_zero]; exact hmy.1
      · rw [chart_zero]; exact hmy.2
    have hfull := hc _ _ _ _ 0 0 t ht hprod.tail hk'
    refine TailPair.of_derivative (chart_smooth (X.inverseRegular j i) hx' hn)
      (chart_smooth (X.inverseRegular j i) hy' hn) ?_
    exact hfull.congr
      (derivative hd (M j) i (X.first.forwardRegular j i) (X.first.inverseRegular j i) hx)
      (derivative hd (M j) i (X.first.forwardRegular j i) (X.first.inverseRegular j i) hy)

end RitzPk.Completion.Public.RegularPhysical.InverseScale
