import RitzPk.Completion.Geometry.GridInterpolation
import RitzPk.Completion.Geometry.MacroModulus
import RitzPk.Completion.Geometry.GaugeGrid

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.P18
open Set Filter Metric RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzMain.Geometry.Collar RitzMain.Geometry.AffineInterpolation
open scoped NNReal Topology Classical

variable {d : ℕ}
local notation "Grid" => _root_.Geometry.SimplicialComplex ℝ (E d)

namespace GridInterpolation

def small (R : Grid) (r : ℝ) : Prop :=
  ∀ t : simplicialTopCells R, ∀ x ∈ simplicialTopCellHull R t,
    ∀ y ∈ simplicialTopCellHull R t, dist x y < r

theorem c1_on_simplex [NeZero d] (a : AffineBasis (Fin (d+1)) ℝ (E d))
    (ρ : E d → ℝ) (hρ : ContDiff ℝ 1 ρ) (ε : ℝ≥0) (hε : 0 < ε) (r₀ : ℝ) (hr₀ : 0 < r₀) :
    ∃ m : ℕ, small (enclosingDyadicGrid a m) r₀ ∧
      LipschitzOnWith ε (simplicialNodalInterpolant (enclosingDyadicGrid a m) ρ - ρ)
        (affineBasisHull a) ∧
      ∀ x ∈ affineBasisHull a, |simplicialNodalInterpolant (enclosingDyadicGrid a m) ρ x - ρ x| ≤
        (ε:ℝ)/4 := by
  let P := affineBasisHull a
  have hP : Convex ℝ P := convex_convexHull ℝ _
  have hinterior := affineBasisHull_interior_nonempty a
  obtain ⟨_,D,κ,_,hD,hκ,hgrid⟩ := exists_enclosingDyadicGrid_physical_bounds a
  let Γ : ℝ≥0 := ⟨κ,hκ.le⟩
  let J := ((d+1 : ℕ) : ℝ) * κ
  have hJ : 0 < J := by unfold J; positivity
  have he : 0 < (ε:ℝ) := hε
  let B := (ε:ℝ) / J
  have hB : 0 < B := div_pos he hJ
  have hu := (affineBasisHull_isCompact a).uniformContinuousOn_of_continuous
    (MacroModulus.derivative_continuous (f := ρ) (fun _ _ => hρ.contDiffAt))
  obtain ⟨r,hr,hosc⟩ := Metric.uniformContinuousOn_iff.mp hu B hB
  have ht : Tendsto (fun m => D * dyadic m) atTop (𝓝 0) := by
    simpa using dyadic_tendsto_zero.const_mul D
  obtain ⟨m,hm₀,hm,hm'⟩ := ((ht.eventually (Iio_mem_nhds hr₀)).and ((ht.eventually (Iio_mem_nhds hr)).and
    (ht.eventually (Iio_mem_nhds (show 0 < (ε:ℝ)/4/B by positivity))))).exists
  let K := enclosingDyadicGrid a m
  have hfinite := enclosingDyadicGrid_finite a m
  have hspace : K.space = P := enclosingDyadicGrid_space a m
  obtain ⟨hd,hshape⟩ := hgrid m
  letI : Fintype (simplicialTopCells K) := (simplicialTopCells_finite K hfinite).fintype
  let b := fullPhysicalCellBasis K
  let T := simplicialTopCellHull K
  let e := simplicialNodalInterpolant K ρ - ρ
  let L := ε
  have hcover : P = ⋃ s, T s := physicalCellHulls_cover_convex_carrier K hfinite hP hinterior hspace
  have hdiff : Differentiable ℝ ρ := hρ.differentiable (by norm_num)
  have hcont : ContinuousOn e P :=
    (simplicialNodalInterpolant_continuousOn K ρ hfinite hP hinterior hspace).sub
      hρ.continuous.continuousOn
  have hdiam (s : simplicialTopCells K) : diam (T s) ≤ D * dyadic m :=
    (hd s.val s.property.1 s.property.2).2
  refine ⟨m,?_,?_⟩
  · intro s x hx y hy
    exact (Metric.dist_le_diam_of_mem (simplicialTopCellHull_isBounded K s) hx hy).trans_lt
      ((hdiam s).trans_lt hm₀)
  have hrem (s : simplicialTopCells K) {x : E d} (hx : x ∈ T s) (i : ↥s.val) :
      ‖ρ (b s i) - ρ x - fderiv ℝ ρ x (b s i - x)‖ ≤ B * diam (T s) := by
    have hv : b s i ∈ T s := subset_convexHull ℝ _ i.property
    have hi : T s ⊆ P := fun _ hz => hcover.symm.subset (mem_iUnion.mpr ⟨s,hz⟩)
    rw [Real.norm_eq_abs]
    apply MacroModulus.remainder hP (fun _ _ => hρ.contDiffAt) (hi hx) (hi hv)
      (Metric.dist_le_diam_of_mem (simplicialTopCellHull_isBounded K s) hx hv) hB.le
    intro z hz hzx
    rw [← dist_eq_norm]
    exact (hosc z hz x (hi hx) (hzx.trans_lt ((hdiam s).trans_lt hm))).le
  have hcellDeriv : ∀ s x, x ∈ T s → ∃ A : E d →L[ℝ] ℝ,
      HasFDerivWithinAt e A (T s) x ∧ ‖A‖ ≤ (L : ℝ) := by
    intro s x hx
    let p := nodal (b s) (ρ ∘ b s)
    have hp : HasFDerivAt (p : E d → ℝ) (fderiv ℝ p x) x :=
      (nodal_hasFDerivAt (b s) (ρ ∘ b s) x).differentiableAt.hasFDerivAt
    refine ⟨fderiv ℝ p x - fderiv ℝ ρ x, ?_, ?_⟩
    · apply ((hp.sub (hdiff x).hasFDerivAt).hasFDerivWithinAt (s := T s)).congr' _ hx
      intro y hy
      change simplicialNodalInterpolant K ρ y - ρ y = p y - ρ y
      rw [simplicialNodalInterpolant_on_cell K ρ s hy]
    · have hT : convexHull ℝ (range (b s)) = T s := by
        rw [show range (b s) = (s.val : Set (E d)) from fullPhysicalCellBasis_range K s]
        rfl
      have hg := hshape s.val s.property.1 s.property.2
      have hcoord : (∑ i, ‖coordDerivative (b s) i‖) * diam (T s) ≤
          ((d + 1 : ℕ) : ℝ) * (Γ : ℝ) := by
        have ht := sum_coordDerivative_mul_diam_le_of_shape (b s) (Γ := (Γ : ℝ))
          (by rw [hT]; exact hg.1) (by rw [hT]; exact hg.2)
        simpa only [hT, Fintype.card_coe, s.property.2] using ht
      change ‖fderiv ℝ (nodal (b s) (ρ ∘ b s)) x - fderiv ℝ ρ x‖ ≤ (ε:ℝ)
      rw [nodal_fderiv,nodalDerivative_sub_firstOrder (b s) ρ x (fderiv ℝ ρ x)]
      refine (nodalDerivative_norm_le _ _).trans ?_
      calc
        _ ≤ ∑ i, ‖coordDerivative (b s) i‖ * (B * diam (T s)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrem s hx i) (norm_nonneg _)
        _ = ((∑ i, ‖coordDerivative (b s) i‖) * diam (T s)) * B := by
          rw [← Finset.sum_mul]; ring
        _ ≤ J * B := mul_le_mul_of_nonneg_right hcoord hB.le
        _ = (ε:ℝ) := mul_div_cancel₀ _ hJ.ne'
  refine ⟨LipschitzOnWith.of_dist_le_mul ?_, ?_⟩
  · intro x hx y hy
    exact dist_image_le_of_closed_piece_derivatives_on_segment T e
      (fun s => (simplicialTopCellHull_isCompact K s).isClosed) hcover.subset hcont hcellDeriv
      (hP.segment_subset hx hy)
  · intro x hx
    change x ∈ P at hx
    rw [hcover] at hx
    obtain ⟨s, hs⟩ := mem_iUnion.mp hx
    rw [simplicialNodalInterpolant_on_cell K ρ s hs, ← Real.norm_eq_abs]
    have hb : x ∈ convexHull ℝ (range (b s)) := by
      rwa [show range (b s) = (s.val : Set (E d)) from fullPhysicalCellBasis_range K s]
    rw [nodal_error_eq_remainder (b s) ρ x (fderiv ℝ ρ x)]
    apply (nodal_norm_le _ _ hb (hrem s hs)).trans
    rw [mul_comm B,← le_div_iff₀ hB]
    exact (hdiam s).trans (le_of_lt hm')

theorem residual_C1 [NeZero d] (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (g : E d → ℝ) (hg : ContDiff ℝ 1 g) (ε : ℝ≥0) (hε : 0 < ε) (r₀ : ℝ) (hr₀ : 0 < r₀) :
    ∃ (m : ℕ), small (enclosingDyadicGrid b m) r₀ ∧ ∃ (e : E d → ℝ), LipschitzWith ε e ∧ (∀ x, |e x| ≤ (ε:ℝ)/4) ∧
      GridAffine (enclosingDyadicGrid b m) (fun x => g x + e x) := by
  obtain ⟨m,hsmall,hl,hv⟩ := c1_on_simplex b g hg ε hε r₀ hr₀
  obtain ⟨e,he,hbound,hmatch⟩ := extend (show 0 ≤ (ε:ℝ)/4 by positivity) hl hv
  let R := enclosingDyadicGrid b m
  refine ⟨m,hsmall,e,he,hbound,?_⟩
  intro t
  refine ⟨nodal (fullPhysicalCellBasis R t) (g ∘ fullPhysicalCellBasis R t),?_⟩
  intro x hx
  have hxP : x ∈ affineBasisHull b := by
    rw [← enclosingDyadicGrid_space b m]
    exact R.convexHull_subset_space t.property.1 hx
  have hx' : e x = simplicialNodalInterpolant R g x - g x := hmatch hxP
  change g x + e x = _
  rw [hx',add_comm (g x),sub_add_cancel,simplicialNodalInterpolant_on_cell R g t hx]

theorem fitted_C1 [NeZero d] {Ω : TopologicalSpace.Opens (E d)}
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (g : E d → ℝ)
    (hg : ContDiff ℝ 1 g) (hs : ∀ x, x ∈ (Ω : Set (E d)) ↔ g x < 0)
    (ε : ℝ≥0) (hε : 0 < ε) (r₀ : ℝ) (hr₀ : 0 < r₀) :
    ∃ (p : E d → ℝ) (hc : Continuous p) (M : BoundaryFittedMesh (negativeOpen p hc)),
      small M.complex r₀ ∧ GridAffine M.complex p ∧ (∀ x, 0 < p x - g x ∧ |p x - g x| ≤ (ε:ℝ)) ∧
      LipschitzWith ε (fun x => p x - g x) ∧
      interior (closure (negativeOpen p hc : Set (E d))) = (negativeOpen p hc : Set (E d)) := by
  obtain ⟨b,hb⟩ := exists_simplex_enclosing_bounded (Ω : Set (E d)) hΩ
  obtain ⟨m,hsmall,hres⟩ := residual_C1 b g hg ε hε r₀ hr₀
  obtain ⟨p,hc,ha,hnz,he,hl⟩ := shift_residual b g hg.continuous ε hε m hres
  let R := enclosingDyadicGrid b m
  have hR := enclosingDyadicGrid_finite b m
  have hspace : R.space = affineBasisHull b := enclosingDyadicGrid_space b m
  have hpos : ∀ x, x ∉ R.space → 0 < p x := by
    intro x hx
    rw [hspace] at hx
    have h : 0 ≤ g x :=
      le_of_not_gt fun h => hx (interior_subset (hb ((hs x).mpr h)))
    linarith only [h,(he x).1]
  obtain ⟨M,hparent⟩ := exists_grid_cut_reference R hR b hspace p hc ha hnz hpos
  refine ⟨p,hc,M,?_,?_,he,hl,(negativeOpen_geometry R hR b hspace p hc ha hnz hpos).2.2⟩
  · intro s x hx y hy
    obtain ⟨t,ht⟩ := hparent s
    exact hsmall t x (ht hx) y (ht hy)
  intro s
  obtain ⟨t,ht'⟩ := hparent s
  obtain ⟨a,hp⟩ := ha t
  exact ⟨a,hp.mono ht'⟩

end GridInterpolation
end RitzPk.Completion.Geometry.P18
