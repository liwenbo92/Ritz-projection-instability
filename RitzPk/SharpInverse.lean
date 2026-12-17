import RitzPk.Completion.Public.RegularFilteredInverse

/-!
# Sharp inverse powers on closed mapped cells

For h equal to the physical diameter put v(y) = h X⁻¹(y) and
A(z) = h⁻¹ DX(h⁻¹ z). The r-th derivative of A gains exactly
h^(-(r+1)) against the forward estimate for order r+1. The matrix
inverse is uniformly smooth on the compact set fixed by the metric
bounds. At physical interior points Dv is A(v)⁻¹. Positive-order
derivatives of v are bounded independently of h by induction, without
any control of its constant term. A density argument gives closed-cell
bounds for the actual inverse extensions used by the mesh.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set Filter Metric
open Completion Completion.Public Completion.Geometry
open Completion.Public.RegularPhysical Completion.Public.FilteredLift
open scoped Topology Classical

variable {d m n : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {G : RegularGeometryConstants}

namespace SharpInverse

def scaled (T : MappedCell d) (y : E d) : E d := diam T.cell • T.inverse y

def matrix (T : MappedCell d) (z : E d) : E d →L[ℝ] E d :=
  (diam T.cell)⁻¹ • fderiv ℝ T.forward ((diam T.cell)⁻¹ • z)

theorem cancel (T : MappedCell d) (hh : 0 < diam T.cell) (y : E d) :
    matrix T (scaled T y) = InverseScale.matrix T (T.inverse y) := by
  unfold matrix scaled InverseScale.matrix
  rw [inv_smul_smul₀ hh.ne']

theorem scaled_smooth {T : MappedCell d} (g : InverseRegularCellExtension T m)
    {y : E d} (hy : y ∈ T.cell) (hn : n ≤ m) : ContDiffAt ℝ n (scaled T) y := by
  have hg : ContDiffAt ℝ n T.inverse y :=
    (g.regular.contDiffAt (g.neighborhood_open.mem_nhds (g.contains hy))).of_le
      (by exact_mod_cast hn)
  have hc : ContDiffAt ℝ n (fun _ : E d => diam T.cell) y := contDiffAt_const
  exact hc.smul hg

/-- The physical coordinate is unchanged. Only the output of the inverse
map is rescaled. Equality of germs is needed solely on the interior. -/
theorem derivative (hd : 0 < d) (M : MappedMesh Ω) (i : Fin M.n)
    (f : RegularCellExtension (M.T i) 1) (g : InverseRegularCellExtension (M.T i) 1)
    {y : E d} (hy : y ∈ interior (M.T i).cell) :
    fderiv ℝ (scaled (M.T i)) =ᶠ[𝓝 y]
      Ring.inverse ∘ (matrix (M.T i) ∘ scaled (M.T i)) := by
  let T := M.T i
  let h := diam T.cell
  have hh : 0 < h := FixedChart.cell_diameter_pos hd M i
  filter_upwards [mem_interior_iff_mem_nhds.mp hy] with w hw
  have hx := T.mapsInverse hw
  obtain ⟨A,hA⟩ := f.nonsingular _ hx
  have hD := inverse_at_forward T (FixedHost.referenceOpen_closure M i).symm.subset f g hx A hA
  rw [T.rightInverse hw] at hD
  have hg : DifferentiableAt ℝ T.inverse w :=
    (g.regular.contDiffAt (g.neighborhood_open.mem_nhds (g.contains hw))).differentiableAt
      (by simp)
  change fderiv ℝ (h • T.inverse) w = Ring.inverse (matrix T (scaled T w))
  rw [(hg.hasFDerivAt.const_smul h).fderiv,hD,cancel T hh]
  unfold InverseScale.matrix
  rw [hA]
  have he : (h⁻¹ • A.toContinuousLinearMap).comp (h • A.symm.toContinuousLinearMap) =
      (1 : ℝ) • ContinuousLinearMap.id ℝ (E d) := by
    rw [one_smul]
    apply ContinuousLinearMap.ext
    intro z
    change h⁻¹ • A (h • A.symm z) = z
    rw [map_smul,A.apply_symm_apply,inv_smul_smul₀ hh.ne']
  simpa only [one_smul] using! PolynomialHistory.NodalImage.Rate.right_linear zero_lt_one he

set_option maxHeartbeats 900000 in
theorem matrix_ball (G : RegularGeometryConstants) (hn : n < m)
    (T : MappedCell d) (hh : 0 < diam T.cell)
    (f : RegularCellExtension T m) (x : E d) (hx : x ∈ T.refCell)
    (hb : ∀ r : ℕ, 1 ≤ r → r ≤ m →
      ‖iteratedFDeriv ℝ r T.forward x‖ ≤ G.forward r * diam T.cell ^ r)
    {B : ℝ} (hB : ∀ j ≤ n, G.forward (j+1) ≤ B) :
    JetBall n B (matrix T) (diam T.cell • x) := by
  let h := diam T.cell
  let A := (h⁻¹ • ContinuousLinearMap.id ℝ (E d)).toLinearMap.toAffineMap
  have hAx : A (h • x) = x := inv_smul_smul₀ hh.ne' _
  have hf : ContDiffAt ℝ (↑(n+1 : ℕ)) T.forward x :=
    (f.regular.contDiffAt (f.neighborhood_open.mem_nhds (f.contains hx))).of_le
      (by exact_mod_cast (show n+1 ≤ m from hn))
  have hd := HigherHolder.derivative hf
  have hD : ContDiffAt ℝ n (fderiv ℝ T.forward) (A (h • x)) := hAx.symm ▸ hd
  have hc : ContDiffAt ℝ n (fun _ : E d => h⁻¹) (h • x) := contDiffAt_const
  have ha : ContDiffAt ℝ n (fun z : E d => h⁻¹ • z) (h • x) := by fun_prop
  refine ⟨hc.smul (hD.comp (h • x) ha),?_⟩
  intro j hj
  let L := h⁻¹ • ContinuousLinearMap.id ℝ (E d →L[ℝ] E d)
  have hL (v : E d →L[ℝ] E d) : ‖L v‖ ≤ h⁻¹ * ‖v‖ := by
    change ‖h⁻¹ • v‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh)]
  have hA : ‖A.linear.toContinuousLinearMap‖ ≤ h⁻¹ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (inv_pos.mpr hh).le
    intro v
    change ‖h⁻¹ • v‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh)]
  have hp := jet_linear (x := h • x) (f := fderiv ℝ T.forward) (n := j)
    A L (inv_pos.mpr hh).le (inv_pos.mpr hh).le hL hA
    (hD.of_le (by exact_mod_cast hj))
  rw [hAx] at hp
  have ht := hb (j+1) (Nat.succ_pos j) (by omega)
  rw [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,LinearIsometryEquiv.norm_map] at ht
  refine hp.trans ?_
  calc
    _ ≤ h⁻¹ * (h⁻¹)^j * (G.forward (j+1) * h^(j+1)) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = G.forward (j+1) := by
      rw [inv_pow,pow_succ]
      have hne : h ≠ 0 := hh.ne'
      field_simp [hne]
    _ ≤ B := hB j hj

set_option maxHeartbeats 1500000 in
/-- For fixed dimension and forward/metric bounds, the choice of constant
at order n is simultaneous over all orders m ≥ n and all physical meshes. -/
theorem scaled_tail (hd : 0 < d) (G : RegularGeometryConstants) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, n ≤ m → ∀ {Ω : TopologicalSpace.Opens (E d)}
      (M : ℕ → MappedMesh Ω) (_X : NormalizedRegularMaps M m G),
      ∀ j i y, y ∈ interior ((M j).T i).cell → JetTail n C (scaled ((M j).T i)) y := by
  induction n with
  | zero =>
    refine ⟨1,zero_lt_one,?_⟩
    intro m hn Ω M X j i y hy
    exact ⟨scaled_smooth (X.inverseRegular j i) (interior_subset hy) hn,
      fun r hr hr' => by omega⟩
  | succ n ih =>
    let s := Finset.range (n+1)
    let B := 1 + ∑ r ∈ s, G.forward (r+1)
    have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg (fun r _ => (G.forward_pos _).le))
    have hb (r : ℕ) (hr : r ≤ n) : G.forward (r+1) ≤ B := by
      have hmem : r ∈ s := Finset.mem_range.mpr (Nat.lt_succ_of_le hr)
      exact (Finset.single_le_sum (fun a _ => (G.forward_pos (a+1)).le) hmem).trans
        (le_add_of_nonneg_left zero_le_one)
    obtain ⟨A,hA,ha⟩ := ih
    obtain ⟨K,hK,hk⟩ := inverse_ball d n G.metric G.metric_pos
    obtain ⟨P,hP,hp⟩ := comp_tail n (E d) (E d) (E d →L[ℝ] E d) A B hA.le hB.le
    obtain ⟨C,hC,hc⟩ := comp_ball n (E d) (E d →L[ℝ] E d) (E d →L[ℝ] E d) P K hP.le hK.le
    refine ⟨C,hC,?_⟩
    intro m hn Ω M X j i y hy
    let T := (M j).T i
    have hh := FixedChart.cell_diameter_pos hd (M j) i
    have hm : 1 ≤ m := by omega
    let f := first_extension (X.forwardRegular j i) hm
    let g := inverse_first_extension (X.inverseRegular j i) hm
    have hx := T.mapsInverse (interior_subset hy)
    have hvn := ha (by omega : n ≤ m) M X j i y hy
    have hbn : JetBall n B (matrix T) (scaled T y) :=
      matrix_ball G (show n < m from hn) T hh (X.forwardRegular j i) (T.inverse y) hx
        (fun r hr hrm => X.forwardBound r hr hrm j i _ hx) hb
    have hpn := hp (scaled T) (matrix T) y hvn hbn
    have hmet := InverseScale.matrix_bounds hd (M j) (X.metric j) i f hx
    have hkn : JetBall n K Ring.inverse (matrix T (scaled T y)) := by
      rw [cancel T hh]
      exact hk _ hmet.1 hmet.2
    have hcn := hc (matrix T ∘ scaled T) Ring.inverse y hpn hkn
    exact JetTail.of_derivative (scaled_smooth (X.inverseRegular j i) (interior_subset hy) hn)
      (hcn.congr (derivative hd (M j) i f g hy))

end SharpInverse

/-- The constant is uniform over the whole family, the choice of grading,
the diameter of each cell and the available regularity order m ≥ r.
It depends only on d, r and the given metric and forward constants. -/
theorem sharpInverseBound (hd : 0 < d) (G : RegularGeometryConstants) :
    ∃ I : ℕ → ℝ, (∀ r, 0 < I r) ∧ ∀ {m : ℕ} {Ω : TopologicalSpace.Opens (E d)}
      (M : ℕ → MappedMesh Ω) (_X : NormalizedRegularMaps M m G),
      ∀ r, 1 ≤ r → r ≤ m → ∀ j i x, x ∈ ((M j).T i).cell →
        ‖iteratedFDeriv ℝ r ((M j).T i).inverse x‖ ≤ I r / diam ((M j).T i).cell := by
  choose I hI htail using SharpInverse.scaled_tail hd G
  refine ⟨I,hI,?_⟩
  intro m Ω M X r hr hrm j i x hx
  let T := (M j).T i
  let g := X.inverseRegular j i
  have hh := FixedChart.cell_diameter_pos hd (M j) i
  have hw : ContinuousOn (iteratedFDerivWithin ℝ r T.inverse g.neighborhood) g.neighborhood :=
    g.regular.continuousOn_iteratedFDerivWithin (by exact_mod_cast hrm)
      g.neighborhood_open.uniqueDiffOn
  have hg : ContinuousOn (iteratedFDeriv ℝ r T.inverse) g.neighborhood :=
    hw.congr (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := T.inverse) r g.neighborhood_open).symm
  haveI : (𝓝[interior T.cell] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (physical_dense (M j) i (first_extension (X.forwardRegular j i) (hr.trans hrm)) hx)
  have ht : Tendsto (fun y => ‖iteratedFDeriv ℝ r T.inverse y‖) (𝓝[interior T.cell] x)
      (𝓝 ‖iteratedFDeriv ℝ r T.inverse x‖) := (hg.norm x (g.contains hx)).mono
        (interior_subset.trans g.contains)
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hb := (htail r hrm M X j i y hy).2 r hr le_rfl
  have hreg : ContDiffAt ℝ r T.inverse y :=
    (g.regular.contDiffAt (g.neighborhood_open.mem_nhds (g.contains (interior_subset hy)))).of_le
      (by exact_mod_cast hrm)
  unfold SharpInverse.scaled at hb
  rw [iteratedFDeriv_const_smul_apply' hreg,norm_smul,Real.norm_eq_abs,abs_of_pos hh] at hb
  exact (le_div_iff₀ hh).mpr ((mul_comm _ _).le.trans hb)

/-- The literal physical powers, including the choice of length unit.
No upper bound on cell diameter is needed for this implication. -/
structure ChartPowers (M : ℕ → MappedMesh Ω) (m : ℕ) (ell : ℝ)
    (A B : ℕ → ℝ) : Prop where
  forward : ∀ r, 1 ≤ r → r ≤ m → ∀ j i x, x ∈ ((M j).T i).refCell →
    ‖iteratedFDeriv ℝ r ((M j).T i).forward x‖ ≤
      A r * diam ((M j).T i).cell ^ r * ell ^ (1 - (r : ℝ))
  inverse : ∀ r, 1 ≤ r → r ≤ m → ∀ j i x, x ∈ ((M j).T i).cell →
    ‖iteratedFDeriv ℝ r ((M j).T i).inverse x‖ ≤
      B r * (diam ((M j).T i).cell)⁻¹ * ell ^ (1 - (r : ℝ))

/-- The forward and inverse constant functions are fixed before all
meshes and regularity orders satisfying the single normalized budget. -/
theorem sharpChartPowers (hd : 0 < d) (G : RegularGeometryConstants)
    (ell : ℝ) (hell : 0 < ell) :
    ∃ A B : ℕ → ℝ, (∀ r, 0 < A r ∧ 0 < B r) ∧
      ∀ {m : ℕ} {Ω : TopologicalSpace.Opens (E d)} (M : ℕ → MappedMesh Ω),
        NormalizedRegularMaps M m G → ChartPowers M m ell A B := by
  obtain ⟨I,hI,hi⟩ := sharpInverseBound hd G
  let c (r : ℕ) := ell ^ (1 - (r : ℝ))
  have hc (r : ℕ) : 0 < c r := Real.rpow_pos_of_pos hell _
  have he (r : ℕ) (t s : ℝ) : t / c r * s * c r = t * s := by
    rw [mul_right_comm,div_mul_cancel₀ _ (hc r).ne']
  refine ⟨fun r => G.forward r / c r,fun r => I r / c r,
    fun r => ⟨div_pos (G.forward_pos r) (hc r),div_pos (hI r) (hc r)⟩,?_⟩
  intro m Ω M X
  constructor
  · intro r hr hrm j i x hx
    exact (X.forwardBound r hr hrm j i x hx).trans_eq (he r _ _).symm
  · intro r hr hrm j i x hx
    have h := hi M X r hr hrm j i x hx
    rw [div_eq_mul_inv] at h
    exact h.trans_eq (he r _ _).symm

end RitzPk
