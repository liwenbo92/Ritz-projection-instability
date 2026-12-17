import RitzPk.SharpHolderMatrix
import RitzPk.Completion.Geometry.WeakHessian

/-!
# Sharp two-point bounds for the actual inverse extensions

Compose two jets at the same error scale dist(x,y)^α. The fixed
reciprocal operation is smooth on a neighborhood of a compact set of
uniformly conditioned matrices. Its derivatives are uniformly Lipschitz
there in the two-point sense used below. The inverse chart contributes
only its positive-order derivatives. This gives an induction that
does not require a bound on the location of the reference simplex.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set Filter Metric
open Completion Completion.Public Completion.Geometry
open Completion.Public.RegularPhysical Completion.Public.FilteredLift
open scoped Topology Classical

variable {d m n : ℕ} {α : ℝ} {Ω : TopologicalSpace.Opens (E d)}
  {G : RegularGeometryConstants}

namespace SharpInverse

set_option maxHeartbeats 1700000 in
/-- The same constant works for all higher available orders, all
exponents in (0,1], and all cells with the given forward and metric bounds. -/
theorem scaled_pair (hd : 0 < d) (G : RegularGeometryConstants) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} {α : ℝ} {Ω : TopologicalSpace.Opens (E d)},
      n ≤ m → 0 < α → α ≤ 1 → ∀ (M : MappedMesh Ω) (i : Fin M.n)
        (_X : HolderCell M i m α G), ∀ x ∈ interior (M.T i).cell, ∀ y ∈ interior (M.T i).cell,
          TailPair n C (dist x y ^ α) (scaled (M.T i)) x (scaled (M.T i)) y := by
  induction n with
  | zero =>
    refine ⟨1,zero_lt_one,?_⟩
    intro m α Ω hn hα hα' M i X x hx y hy
    exact ⟨⟨scaled_smooth X.inverseRegular (interior_subset hx) hn,
        fun r hr hr' => by omega⟩,
      ⟨scaled_smooth X.inverseRegular (interior_subset hy) hn,
        fun r hr hr' => by omega⟩,fun r hr hr' => by omega⟩
  | succ n ih =>
    obtain ⟨A,hA,ha⟩ := ih
    obtain ⟨B,hB,hb⟩ := matrix_pair hd G n
    obtain ⟨P,hP,hp⟩ := compose_pair n (E d) (E d) (E d →L[ℝ] E d) A B hA.le hB.le
    obtain ⟨K,hK,hk⟩ := reciprocal_pair d n G.metric P G.metric_pos
    obtain ⟨C,hC,hc⟩ := compose_pair n (E d) (E d →L[ℝ] E d) (E d →L[ℝ] E d) P K hP.le hK.le
    refine ⟨C,hC,?_⟩
    intro m α Ω hn hα hα' M i X x hx y hy
    let T := M.T i
    let t := dist x y ^ α
    have ht : 0 ≤ t := Real.rpow_nonneg dist_nonneg _
    have hh := FixedChart.cell_diameter_pos hd M i
    have hm : 1 ≤ m := by omega
    let f := first_extension X.forwardRegular hm
    let g := inverse_first_extension X.inverseRegular hm
    have hx' := interior_subset hx
    have hy' := interior_subset hy
    have hmx := InverseScale.matrix_bounds hd M X.metric i f (T.mapsInverse hx')
    have hmy := InverseScale.matrix_bounds hd M X.metric i f (T.mapsInverse hy')
    have hmat := hb (show n < m from hn) hα hα' M i X x hx' y hy'
    have hsc := ha (by omega : n ≤ m) hα hα' M i X x hx y hy
    have hprod := hp _ _ _ _ x y t ht hsc hmat
    have hinv : BallPair n K t (Ring.inverse : (E d →L[ℝ] E d) → (E d →L[ℝ] E d))
        (matrix T (scaled T x)) Ring.inverse (matrix T (scaled T y)) := by
      refine hk _ _ ?_ ?_ ?_ ?_ t ht hprod.dist_le
      · rw [cancel T hh]; exact hmx.1
      · rw [cancel T hh]; exact hmx.2
      · rw [cancel T hh]; exact hmy.1
      · rw [cancel T hh]; exact hmy.2
    have hall := hc _ _ _ _ x y t ht hprod.tail hinv
    refine TailPair.of_derivative (scaled_smooth X.inverseRegular hx' hn)
      (scaled_smooth X.inverseRegular hy' hn) ?_
    exact hall.congr (derivative hd M i f g hx) (derivative hd M i f g hy)

/-- Undo the single output scaling, then use continuity twice to pass
to the closed cell. Only the forward Hölder bound is in HolderCell.
The conclusion includes every positive order up to the top order. -/
theorem cell_holder (hd : 0 < d) (G : RegularGeometryConstants) :
    ∃ B : ℕ → ℝ, (∀ r, 0 < B r) ∧ ∀ {m : ℕ} {α : ℝ} {Ω : TopologicalSpace.Opens (E d)},
      0 < α → α ≤ 1 → ∀ (M : MappedMesh Ω) (i : Fin M.n) (_X : HolderCell M i m α G),
        ∀ r, 1 ≤ r → r ≤ m → ∀ x ∈ (M.T i).cell, ∀ y ∈ (M.T i).cell,
          ‖iteratedFDeriv ℝ r (M.T i).inverse x - iteratedFDeriv ℝ r (M.T i).inverse y‖ ≤
            B r / diam (M.T i).cell * dist x y ^ α := by
  choose B hB hb using scaled_pair hd G
  refine ⟨B,hB,?_⟩
  intro m α Ω hα hα' M i X r hr hrm
  let T := M.T i
  let g := X.inverseRegular
  have hh := FixedChart.cell_diameter_pos hd M i
  have hw : ContinuousOn (iteratedFDerivWithin ℝ r T.inverse g.neighborhood) g.neighborhood :=
    g.regular.continuousOn_iteratedFDerivWithin (by exact_mod_cast hrm)
      g.neighborhood_open.uniqueDiffOn
  have hg : ContinuousOn (iteratedFDeriv ℝ r T.inverse) g.neighborhood :=
    hw.congr (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := T.inverse) r g.neighborhood_open).symm
  apply InverseScale.closed_pair
    (physical_dense M i (first_extension X.forwardRegular (hr.trans hrm))) (hg.mono g.contains) hα.le
  intro x hx y hy
  have hreg (z : E d) (hz : z ∈ interior T.cell) : ContDiffAt ℝ r T.inverse z :=
    (g.regular.contDiffAt (g.neighborhood_open.mem_nhds (g.contains (interior_subset hz)))).of_le
      (by exact_mod_cast hrm)
  have h := (hb r hrm hα hα' M i X x hx y hy).delta r hr le_rfl
  unfold scaled at h
  rw [iteratedFDeriv_const_smul_apply' (hreg x hx),iteratedFDeriv_const_smul_apply' (hreg y hy),
    ← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hh] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ hh,mul_comm]
  exact h

end SharpInverse

/-- Sharp Hölder seminorm for the top inverse derivative. The constant
is fixed before the family, the stage and the Hölder exponent. No upper
bound on the physical diameter is assumed. -/
theorem sharpInverseHolderBound (hd : 0 < d) (G : RegularGeometryConstants) :
    ∃ B : ℕ → ℝ, (∀ m, 0 < B m) ∧ ∀ {m : ℕ} {α : ℝ} {Ω : TopologicalSpace.Opens (E d)},
      1 ≤ m → 0 < α → α ≤ 1 → ∀ (M : ℕ → MappedMesh Ω) (_X : NormalizedHolderMaps M m α G),
        ∀ j i x, x ∈ ((M j).T i).cell → ∀ y ∈ ((M j).T i).cell,
          ‖iteratedFDeriv ℝ m ((M j).T i).inverse x - iteratedFDeriv ℝ m ((M j).T i).inverse y‖ ≤
            B m / diam ((M j).T i).cell * dist x y ^ α := by
  obtain ⟨B,hB,hb⟩ := SharpInverse.cell_holder hd G
  refine ⟨B,hB,?_⟩
  intro m α Ω hm hα hα' M X j i
  exact hb hα hα' (M j) i (SharpInverse.holderCell X j i) m hm le_rfl

/-- Literal forward and inverse powers at a fixed length unit, including
both Euclidean seminorms on the closed cells. -/
structure HolderChartPowers (M : ℕ → MappedMesh Ω) (m : ℕ) (α ell : ℝ)
    (A B U V : ℕ → ℝ) : Prop extends ChartPowers M m ell A B where
  forwardHolder : ∀ j i x, x ∈ ((M j).T i).refCell → ∀ y ∈ ((M j).T i).refCell,
    ‖iteratedFDeriv ℝ m ((M j).T i).forward x - iteratedFDeriv ℝ m ((M j).T i).forward y‖ ≤
      U m * diam ((M j).T i).cell ^ ((m:ℝ)+α) * ell ^ (1-(m:ℝ)-α) * dist x y ^ α
  inverseHolder : ∀ j i x, x ∈ ((M j).T i).cell → ∀ y ∈ ((M j).T i).cell,
    ‖iteratedFDeriv ℝ m ((M j).T i).inverse x - iteratedFDeriv ℝ m ((M j).T i).inverse y‖ ≤
      V m * (diam ((M j).T i).cell)⁻¹ * ell ^ (1-(m:ℝ)-α) * dist x y ^ α

/-- Choose all four functions of the order at once. The conversion from
normalized constants uses ell^α ≤ max 1 ell uniformly in the exponent. -/
theorem sharpHolderChartPowers (hd : 0 < d) (G : RegularGeometryConstants)
    (ell : ℝ) (hell : 0 < ell) :
    ∃ A B U V : ℕ → ℝ, (∀ r, 0 < A r ∧ 0 < B r ∧ 0 < U r ∧ 0 < V r) ∧
      ∀ {m : ℕ} {α : ℝ} {Ω : TopologicalSpace.Opens (E d)},
        1 ≤ m → 0 < α → α ≤ 1 → ∀ (M : ℕ → MappedMesh Ω),
          NormalizedHolderMaps M m α G → HolderChartPowers M m α ell A B U V := by
  obtain ⟨A,B,hAB,hab⟩ := sharpChartPowers hd G ell hell
  obtain ⟨I,hI,hi⟩ := sharpInverseHolderBound hd G
  let c (r : ℕ) := ell ^ (1 - (r:ℝ)) / max 1 ell
  have hc (r : ℕ) : 0 < c r :=
    div_pos (Real.rpow_pos_of_pos hell _) (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨A,B,fun r => G.forward (r+1) / c r,fun r => I r / c r,
    fun r => ⟨(hAB r).1,(hAB r).2,div_pos (G.forward_pos _) (hc r),div_pos (hI r) (hc r)⟩,?_⟩
  intro m α Ω hm hα hα' M X
  have he : c m ≤ ell ^ (1 - (m:ℝ) - α) := by
    rw [Real.rpow_sub hell]
    exact div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hell _).le
      (Real.rpow_pos_of_pos hell _) (SharpInverse.rpow_le_unit_max hell.le hα.le hα')
  have hmul (t s : ℝ) (ht : 0 < t) (hs : 0 ≤ s) :
      t * s ≤ t / c m * s * ell ^ (1 - (m:ℝ) - α) := by
    calc
      _ = t / c m * s * c m := by rw [mul_right_comm,div_mul_cancel₀ _ (hc m).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left he (mul_nonneg (div_pos ht (hc m)).le hs)
  refine ⟨hab M X.toNormalizedRegularMaps,?_,?_⟩
  · intro j i x hx y hy
    apply (X.forwardHolder j i x hx y hy).trans
    exact mul_le_mul_of_nonneg_right
      (hmul _ _ (G.forward_pos _) (Real.rpow_nonneg diam_nonneg _)) (Real.rpow_nonneg dist_nonneg _)
  · intro j i x hx y hy
    have h := hi hm hα hα' M X j i x hx y hy
    rw [div_eq_mul_inv] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (hmul _ _ (hI m) (inv_nonneg.mpr diam_nonneg)) (Real.rpow_nonneg dist_nonneg _))

open MeasureTheory

/-- At the Lipschitz endpoint the inverse has a weak Hessian with
the sharp bound almost everywhere on the physical interior. -/
theorem HolderChartPowers.weakInverse {M : ℕ → MappedMesh Ω} {ell : ℝ}
    {A B U V : ℕ → ℝ} (H : HolderChartPowers M 1 1 ell A B U V)
    (hell : 0 < ell) (hV : 0 < V 1) (j : ℕ) (i : Fin (M j).n) :
    ∃ W : WeakHessianOn ((M j).T i).inverse ⟨interior ((M j).T i).cell,isOpen_interior⟩,
      ∀ᵐ x ∂volume.restrict (interior ((M j).T i).cell),
        ‖W.field x‖ ≤ V 1 / (diam ((M j).T i).cell * ell) := by
  apply Geometry.weakHessianOn_interior _ _ _ (div_nonneg hV.le (mul_nonneg diam_nonneg hell.le))
  intro x hx y hy
  have h := H.inverseHolder j i x hx y hy
  have he : 1 - ((1:ℕ):ℝ) - 1 = -1 := by norm_num
  rw [he,Real.rpow_neg_one,Real.rpow_one] at h
  exact h.trans_eq (by rw [div_eq_mul_inv,mul_inv_rev]; ring)

end RitzPk
