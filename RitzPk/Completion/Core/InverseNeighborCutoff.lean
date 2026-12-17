import RitzPk.Completion.Geometry.InverseNeighborPatch
import RitzPk.Completion.Core.CompatibleNodalError

/-!
# Actual compatible P1 cutoff on the entire original vertex star

The data equal one at the actual vertices of the central cell and zero
at every other physical point.  Only their nodal samples are used.
Original face compatibility glues the resulting affine reference
polynomials into the actual continuous mapped P1 function.

Its support lies in the entire original vertex star, its value is one
on the whole central cell, and its values lie in [0,1].  Compact interior
support gives a genuine H01 representative in each full mapped Pk
space, k >= 1.  The quantitative gradient bound uses the original AE
inverse derivative and the lower neighbor-size comparison.  It never
replaces either by a physical-cell path or Poincare assumption.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.InverseNeighbor
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation Set Metric MeasureTheory Filter
open Public CompatibleNodal
open scoped Classical BigOperators NNReal ENNReal Distributions

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def vertexData (M : MappedMesh Ω) (t : Fin M.n) (x : E d) : ℝ :=
  if ∃ a : Fin (d+1), physicalVertex M t a = x then 1 else 0

def cutoff (R : FixedRealization Ω) (t : Fin R.mesh.n) : E d → ℝ :=
  interpolant R.mesh (vertexData R.mesh t)

theorem vertexData_nonneg (M : MappedMesh Ω) (t : Fin M.n) (x : E d) :
    0 ≤ vertexData M t x := by
  unfold vertexData
  split_ifs <;> norm_num

theorem vertexData_norm_le_one (M : MappedMesh Ω) (t : Fin M.n) (x : E d) :
    ‖vertexData M t x‖ ≤ 1 := by
  unfold vertexData
  split_ifs <;> norm_num

theorem vertexData_central (M : MappedMesh Ω) (t : Fin M.n) (a : Fin (d+1)) :
    vertexData M t (physicalVertex M t a) = 1 := by
  exact if_pos ⟨a,rfl⟩

theorem vertexData_nonzero_iff (M : MappedMesh Ω) (t : Fin M.n) (x : E d) :
    vertexData M t x ≠ 0 ↔ ∃ a : Fin (d+1), physicalVertex M t a = x := by
  by_cases h : ∃ a : Fin (d+1), physicalVertex M t a = x
  · simp [vertexData,h]
  · simp [vertexData,h]

theorem active_cell_subset_star (M : MappedMesh Ω) (t i : Fin M.n)
    (a : Fin (d+1)) (ha : vertexData M t (physicalVertex M i a) ≠ 0) :
    (M.T i).cell ⊆ star M t := by
  obtain ⟨b,hb⟩ := (vertexData_nonzero_iff M t _).mp ha
  exact cell_subset_star M ⟨b,a,hb⟩

theorem referencePiece_central (M : MappedMesh Ω) (t : Fin M.n) :
    referencePiece M (vertexData M t) t = AffineMap.const ℝ (E d) (1 : ℝ) := by
  symm
  apply nodal_unique (referenceBasis M t) (vertexData M t ∘ physicalVertex M t)
  intro a
  exact (vertexData_central M t a).symm

theorem cutoff_on_central (R : FixedRealization Ω) (t : Fin R.mesh.n) :
    EqOn (cutoff R t) (fun _ => (1 : ℝ)) (R.mesh.T t).cell := by
  intro x hx
  rw [cutoff,interpolant_on_cell R (vertexData R.mesh t) t hx]
  change referencePiece R.mesh (vertexData R.mesh t) t ((R.mesh.T t).inverse x) = 1
  rw [referencePiece_central,AffineMap.const_apply]

theorem cutoff_zero_outside (R : FixedRealization Ω) (t : Fin R.mesh.n) :
    EqOn (cutoff R t) 0 (star R.mesh t)ᶜ :=
  interpolant_zero_outside R (vertexData R.mesh t) (star R.mesh t)
    (active_cell_subset_star R.mesh t)

theorem cutoff_tsupport_subset (R : FixedRealization Ω) (t : Fin R.mesh.n) :
    tsupport (cutoff R t) ⊆ star R.mesh t :=
  interpolant_tsupport_subset R (vertexData R.mesh t) (star R.mesh t)
    (active_cell_subset_star R.mesh t) (star_compact R.mesh t).isClosed

theorem cutoff_continuous (R : FixedRealization Ω) (t : Fin R.mesh.n)
    (hinside : star R.mesh t ⊆ (Ω : Set (E d))) : Continuous (cutoff R t) :=
  interpolant_continuous R (vertexData R.mesh t) (star R.mesh t)
    (active_cell_subset_star R.mesh t) hinside

theorem cutoff_range (R : FixedRealization Ω) (t : Fin R.mesh.n) (x : E d) :
    0 ≤ cutoff R t x ∧ cutoff R t x ≤ 1 := by
  unfold cutoff interpolant
  split_ifs with h
  · let i := h.choose
    have hx : (R.mesh.T i).inverse x ∈ convexHull ℝ (range (referenceBasis R.mesh i)) := by
      rw [referenceBasis_hull]
      exact (R.mesh.T i).mapsInverse h.choose_spec
    have hn : 0 ≤ piece R.mesh (vertexData R.mesh t) i x := by
      change 0 ≤ ∑ a, (referenceBasis R.mesh i).coord a ((R.mesh.T i).inverse x) *
        vertexData R.mesh t (physicalVertex R.mesh i a)
      exact Finset.sum_nonneg (fun a _ => mul_nonneg (coord_nonneg _ hx a)
        (vertexData_nonneg R.mesh t _))
    have hb : ‖piece R.mesh (vertexData R.mesh t) i x‖ ≤ 1 :=
      nodal_norm_le (referenceBasis R.mesh i) (vertexData R.mesh t ∘ physicalVertex R.mesh i)
        hx (fun a => vertexData_norm_le_one R.mesh t _)
    exact ⟨hn,le_trans (le_abs_self _) (by simpa only [Real.norm_eq_abs] using hb)⟩
  · exact ⟨le_rfl,by norm_num⟩

/-- The H01 value and weak gradient are those of the literal cutoff.
Degree k is retained through genuine P1 inclusion in the full Pk space. -/
theorem exists_fullMappedPk_cutoff (R : FixedRealization Ω) (t : Fin R.mesh.n)
    (hinside : star R.mesh t ⊆ (Ω : Set (E d))) (k : ℕ) (hk : 1 ≤ k) :
    ∃ u : (R.mesh.pkStage k).V,
      (H01_value Ω (show H01 Ω from u.val) : E d → ℝ) =ᵐ[volume] cutoff R t ∧
      (H01_gradient Ω (show H01 Ω from u.val) : E d → E d) =ᵐ[volume] gradient (cutoff R t) :=
  exists_fullMappedPk_interpolant R (vertexData R.mesh t) (star R.mesh t)
    (active_cell_subset_star R.mesh t) k hk (star_compact R.mesh t) hinside

def cutoffConstant (d : ℕ) (r L Q : ℝ) : ℝ :=
  1 + (((d+1 : ℕ) : ℝ)/r) * L * Q

theorem cutoffConstant_ge_one {r L Q : ℝ} (hr : 0 < r) (hL : 0 < L) (hQ : 1 ≤ Q) :
    1 ≤ cutoffConstant d r L Q := by
  have hQ0 : 0 ≤ Q := (by norm_num : (0 : ℝ) ≤ 1).trans hQ
  unfold cutoffConstant
  exact le_add_of_nonneg_right (by positivity)

theorem reference_cutoff_derivative_le (M : MappedMesh Ω) (t i : Fin M.n)
    {r : ℝ} (hr : 0 < r) (href : r ≤ physicalInradius (M.T i).refCell) :
    ‖nodalDerivative (referenceBasis M i) (vertexData M t ∘ physicalVertex M i)‖ ≤
      ((d+1 : ℕ) : ℝ)/r := by
  calc
    _ ≤ ∑ a, ‖coordDerivative (referenceBasis M i) a‖ *
        ‖vertexData M t (physicalVertex M i a)‖ := nodalDerivative_norm_le _ _
    _ ≤ ∑ a, ‖coordDerivative (referenceBasis M i) a‖ * 1 := by
      apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left (vertexData_norm_le_one M t _) (norm_nonneg _)
    _ = ∑ a, ‖coordDerivative (referenceBasis M i) a‖ := by simp only [mul_one]
    _ ≤ _ := reference_coord_sum_le M i hr href

/-- Actual essential gradient control on one whole star cell.  The
neighbor lower bound pays the CENTRAL cell diameter; no cell path is
used to turn the AE inverse derivative into a metric bound. -/
theorem ae_cutoff_gradient_on_cell (R : FixedRealization Ω) (t i : Fin R.mesh.n)
    {r L Q : ℝ} (hr : 0 < r) (hL : 0 < L) (hQ : 1 ≤ Q)
    (ht : 0 < diam (R.mesh.T t).cell)
    (href : r ≤ physicalInradius (R.mesh.T i).refCell)
    (hneighbor : diam (R.mesh.T t).cell/Q ≤ diam (R.mesh.T i).cell)
    (hinverse : ∀ᵐ x ∂volume.restrict (R.mesh.T i).cell,
      diam (R.mesh.T i).cell * ‖fderiv ℝ (R.mesh.T i).inverse x‖ ≤ L) :
    ∀ᵐ x ∂volume.restrict (R.mesh.T i).cell,
      ‖gradient (cutoff R t) x‖ ≤ cutoffConstant d r L Q / diam (R.mesh.T t).cell := by
  have hQ0 : 0 < Q := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hQ
  have hcompare : diam (R.mesh.T t).cell ≤ Q * diam (R.mesh.T i).cell := by
    simpa only [mul_comm] using (div_le_iff₀ hQ0).mp hneighbor
  let S : ℝ := ((d+1 : ℕ) : ℝ)/r
  have hS : 0 ≤ S := by positivity
  filter_upwards [ae_interpolant_fderiv R (vertexData R.mesh t) i,hinverse] with x hD hI
  have hnorm : ‖fderiv ℝ (interpolant R.mesh (vertexData R.mesh t)) x‖ ≤
      S * ‖fderiv ℝ (R.mesh.T i).inverse x‖ := by
    rw [hD]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (reference_cutoff_derivative_le R.mesh t i hr href)
        (norm_nonneg _))
  have hgrad : ‖gradient (cutoff R t) x‖ ≤ S * ‖fderiv ℝ (R.mesh.T i).inverse x‖ := by
    simpa only [cutoff,gradient,LinearIsometryEquiv.norm_map] using hnorm
  have hcentral : diam (R.mesh.T t).cell * ‖fderiv ℝ (R.mesh.T i).inverse x‖ ≤ Q*L := by
    calc
      _ ≤ (Q * diam (R.mesh.T i).cell) * ‖fderiv ℝ (R.mesh.T i).inverse x‖ :=
        mul_le_mul_of_nonneg_right hcompare (norm_nonneg _)
      _ = Q * (diam (R.mesh.T i).cell * ‖fderiv ℝ (R.mesh.T i).inverse x‖) := by ring
      _ ≤ Q*L := mul_le_mul_of_nonneg_left hI hQ0.le
  apply (le_div_iff₀ ht).mpr
  calc
    _ ≤ (S * ‖fderiv ℝ (R.mesh.T i).inverse x‖) * diam (R.mesh.T t).cell :=
      mul_le_mul_of_nonneg_right hgrad ht.le
    _ = S * (diam (R.mesh.T t).cell * ‖fderiv ℝ (R.mesh.T i).inverse x‖) := by ring
    _ ≤ S * (Q*L) := mul_le_mul_of_nonneg_left hcentral hS
    _ ≤ cutoffConstant d r L Q := by dsimp only [cutoffConstant,S]; nlinarith

/-- The bound is global for the actual zero-extended cutoff.  Outside
the compact entire star its ordinary gradient is literally zero. -/
theorem ae_cutoff_gradient_bound (R : FixedRealization Ω) (t : Fin R.mesh.n)
    {r L Q : ℝ} (hr : 0 < r) (hL : 0 < L) (hQ : 1 ≤ Q)
    (ht : 0 < diam (R.mesh.T t).cell)
    (href : ∀ i, VertexNeighbors R.mesh t i → r ≤ physicalInradius (R.mesh.T i).refCell)
    (hneighbor : ∀ i, VertexNeighbors R.mesh t i →
      diam (R.mesh.T t).cell/Q ≤ diam (R.mesh.T i).cell)
    (hinverse : ∀ i, VertexNeighbors R.mesh t i →
      ∀ᵐ x ∂volume.restrict (R.mesh.T i).cell,
        diam (R.mesh.T i).cell * ‖fderiv ℝ (R.mesh.T i).inverse x‖ ≤ L) :
    ∀ᵐ x ∂volume,
      ‖gradient (cutoff R t) x‖ ≤ cutoffConstant d r L Q / diam (R.mesh.T t).cell := by
  have hC : 0 ≤ cutoffConstant d r L Q :=
    (by norm_num : (0 : ℝ) ≤ 1).trans (cutoffConstant_ge_one hr hL hQ)
  have hcell (i : StarCell R.mesh t) : ∀ᵐ x ∂volume,
      x ∈ (R.mesh.T i.val).cell →
        ‖gradient (cutoff R t) x‖ ≤ cutoffConstant d r L Q / diam (R.mesh.T t).cell :=
    (ae_restrict_iff' (R.mesh.T i.val).compactCell.measurableSet).mp
      (ae_cutoff_gradient_on_cell R t i.val hr hL hQ ht
        (href i.val i.property) (hneighbor i.val i.property) (hinverse i.val i.property))
  filter_upwards [ae_all_iff.mpr hcell] with x hx
  by_cases hxs : x ∈ star R.mesh t
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hxs
    exact hx i hi
  · have hs : x ∉ tsupport (cutoff R t) :=
      fun h => hxs (cutoff_tsupport_subset R t h)
    have hz : gradient (cutoff R t) x = 0 := by
      simp only [gradient,fderiv_of_notMem_tsupport ℝ hs,map_zero]
    rw [hz,norm_zero]
    exact div_nonneg hC ht.le

end RitzPk.Completion.InverseNeighbor
