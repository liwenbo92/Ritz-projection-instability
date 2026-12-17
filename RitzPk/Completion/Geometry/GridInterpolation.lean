import RitzPk.Completion.Geometry.GridCutReference
import RitzMain.Realization.EnclosingDyadicGrid
import RitzMain.Realization.PhysicalMeshInterpolationError
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Order.Interval.Set.Infinite

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.P18
open Set Filter Metric RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzMain.Geometry.Collar RitzMain.Geometry.AffineInterpolation
open scoped NNReal Topology Classical

variable {d : ℕ}
local notation "Grid" => _root_.Geometry.SimplicialComplex ℝ (E d)

theorem GridAffine.add_const {R : Grid} {p : E d → ℝ} (ha : GridAffine R p) (a : ℝ) :
    GridAffine R (fun x => p x + a) := by
  intro t
  obtain ⟨f,hf⟩ := ha t
  refine ⟨f + AffineMap.const ℝ (E d) a,?_⟩
  intro x hx
  change p x + a = f x + a
  rw [hf hx]

namespace GridInterpolation

/-- Only a plateau on P is required. The auxiliary cutoff does not
assert anything about the sign of g outside P. -/
theorem localize (P : Set (E d)) (hP : Bornology.IsBounded P)
    (g : E d → ℝ) (hg : ContDiff ℝ 2 g) :
    ∃ (ρ : E d → ℝ) (C : ℝ≥0), ContDiff ℝ 2 ρ ∧ LipschitzWith C (fderiv ℝ ρ) ∧
      EqOn ρ g P := by
  obtain ⟨M,hM⟩ := (isBounded_iff_subset_ball (0 : E d)).mp hP
  let φ : ContDiffBump (0 : E d) := ⟨|M|+1,|M|+2,by positivity,by linarith⟩
  let ρ (x : E d) := φ x * g x
  have hφ : ContDiff ℝ 2 (φ : E d → ℝ) := φ.contDiff
  have hρ : ContDiff ℝ 2 ρ := hφ.mul hg
  have hS : HasCompactSupport ρ := φ.hasCompactSupport.mul_right
  have hD : ContDiff ℝ 1 (fderiv ℝ ρ) := hρ.fderiv_right (by norm_num)
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hS.fderiv ℝ) hD one_ne_zero
  refine ⟨ρ,C,hρ,hC,?_⟩
  intro x hx
  have hv : φ x = 1 := by
    apply φ.one_of_mem_closedBall
    change dist x 0 ≤ |M|+1
    linarith [mem_ball.mp (hM hx),le_abs_self M]
  exact (congrArg (· * g x) hv).trans (one_mul _)

/-- The shape and diameter constants are for the uncut enclosing grids.
Pick the resolution only after the two error coefficients are fixed. -/
theorem on_simplex [NeZero d] (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (ρ : E d → ℝ) (hρ : ContDiff ℝ 2 ρ) {C : ℝ≥0} (hC : LipschitzWith C (fderiv ℝ ρ))
    (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ m : ℕ,
      LipschitzOnWith ε (simplicialNodalInterpolant (enclosingDyadicGrid b m) ρ - ρ)
        (affineBasisHull b) ∧
      ∀ x ∈ affineBasisHull b, |simplicialNodalInterpolant (enclosingDyadicGrid b m) ρ x - ρ x| ≤
        (ε:ℝ)/4 := by
  obtain ⟨_,D₀,κ,_,hD,hκ,hgrid⟩ := exists_enclosingDyadicGrid_physical_bounds b
  let D : ℝ≥0 := ⟨D₀,hD.le⟩
  let Γ : ℝ≥0 := ⟨κ,hκ.le⟩
  let J := ((d+1 : ℕ) : ℝ≥0) * Γ * C * D
  let K := C * D ^ 2
  have hJ : Tendsto (fun m => (J:ℝ) * dyadic m) atTop (𝓝 0) := by
    simpa only [mul_zero] using dyadic_tendsto_zero.const_mul (J:ℝ)
  have hK : Tendsto (fun m => (K:ℝ) * dyadic m ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0),mul_zero] using
      (dyadic_tendsto_zero.pow 2).const_mul (K:ℝ)
  have he : 0 < (ε:ℝ) := hε
  obtain ⟨m,hm,hm'⟩ := ((hJ.eventually (Iio_mem_nhds he)).and
    (hK.eventually (Iio_mem_nhds (show 0 < (ε:ℝ)/4 by positivity)))).exists
  let H : ℝ≥0 := ⟨dyadic m,(dyadic_pos m).le⟩
  have hsmall : J * H ≤ ε := by
    change ((J * H : ℝ≥0) : ℝ) ≤ (ε:ℝ)
    rw [NNReal.coe_mul]
    exact (show (J:ℝ) * dyadic m < (ε:ℝ) from hm).le
  have hsmall' : ((K * H ^ 2 : ℝ≥0) : ℝ) ≤ (ε:ℝ)/4 := by
    rw [NNReal.coe_mul,NNReal.coe_pow]
    exact (show (K:ℝ) * dyadic m ^ 2 < (ε:ℝ)/4 from hm').le
  have hc : Convex ℝ (affineBasisHull b) := convex_convexHull ℝ _
  obtain ⟨hd,hshape⟩ := hgrid m
  obtain ⟨hl,hv⟩ := simplicialNodalInterpolant_error (enclosingDyadicGrid b m)
    (enclosingDyadicGrid_finite b m) hc (affineBasisHull_interior_nonempty b)
    (enclosingDyadicGrid_space b m) (Γ := Γ) (D := D) (H := H) hshape
    (fun s hs hcard => (hd s hs hcard).2) hρ hC
  exact ⟨m,hl.weaken hsmall,fun x hx => (hv x hx).trans hsmall'⟩

/-- Scalar McShane extension followed by clipping. The two one-sided
truncations preserve the Lipschitz constant exactly. -/
theorem extend {P : Set (E d)} {e : E d → ℝ} {L : ℝ≥0} {r : ℝ}
    (hr : 0 ≤ r) (hl : LipschitzOnWith L e P) (hv : ∀ x ∈ P, |e x| ≤ r) :
    ∃ E₀ : E d → ℝ, LipschitzWith L E₀ ∧ (∀ x, |E₀ x| ≤ r) ∧ EqOn E₀ e P := by
  obtain ⟨f,hf,he⟩ := hl.extend_real
  refine ⟨fun x => max (-r) (min (f x) r),(hf.min_const r).const_max (-r),?_,?_⟩
  · intro x
    exact abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self hr) (min_le_right _ _)⟩
  · intro x hx
    obtain ⟨ha,hb⟩ := abs_le.mp (hv x hx)
    dsimp only
    rw [← he hx,min_eq_left hb,max_eq_right ha]

theorem residual [NeZero d] (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (g : E d → ℝ) (hg : ContDiff ℝ 2 g) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ (m : ℕ) (e : E d → ℝ), LipschitzWith ε e ∧ (∀ x, |e x| ≤ (ε:ℝ)/4) ∧
      GridAffine (enclosingDyadicGrid b m) (fun x => g x + e x) := by
  obtain ⟨ρ,C,hρ,hC,heq⟩ := localize _ (affineBasisHull_isCompact b).isBounded g hg
  obtain ⟨m,hl,hv⟩ := on_simplex b ρ hρ hC ε hε
  obtain ⟨e,he,hbound,hmatch⟩ := extend (show 0 ≤ (ε:ℝ)/4 by positivity) hl hv
  let R := enclosingDyadicGrid b m
  refine ⟨m,e,he,hbound,?_⟩
  intro t
  refine ⟨nodal (fullPhysicalCellBasis R t) (ρ ∘ fullPhysicalCellBasis R t),?_⟩
  intro x hx
  have hxP : x ∈ affineBasisHull b := by
    rw [← enclosingDyadicGrid_space b m]
    exact R.convexHull_subset_space t.property.1 hx
  have hx' : e x = simplicialNodalInterpolant R ρ x - ρ x := hmatch hxP
  change g x + e x = _
  rw [hx',← heq hxP,add_comm (ρ x),sub_add_cancel,simplicialNodalInterpolant_on_cell R ρ t hx]

/-- Vertex avoidance needs one scalar choice for the fixed finite grid.
Repeated forbidden values do not matter. -/
theorem avoid_vertices (R : Grid) (hR : R.faces.Finite) (f : E d → ℝ)
    {a b : ℝ} (hab : a < b) :
    ∃ δ ∈ Ioo a b, ∀ x ∈ R.vertices, f x + δ ≠ 0 := by
  have hv : R.vertices.Finite := by
    have hf : (⋃ s ∈ R.faces, (s : Set (E d))).Finite :=
      hR.biUnion (fun s _ => s.finite_toSet)
    apply hf.subset
    intro x hx
    exact mem_iUnion₂.mpr ⟨{x},R.mem_vertices.mp hx,Finset.mem_singleton_self x⟩
  obtain ⟨δ,hδ,hnot⟩ := (Set.Ioo_infinite hab).exists_notMem_finite
    (hv.image (fun x => -f x))
  refine ⟨δ,hδ,?_⟩
  intro x hx h
  exact hnot ⟨x,hx,by linarith only [h]⟩

/-- Grid-affinity is imposed on the closed carrier only. The error and
its Lipschitz bound hold in the entire ambient Euclidean space. -/
theorem shift_residual [NeZero d] (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (g : E d → ℝ) (hg : Continuous g) (ε : ℝ≥0) (hε : 0 < ε)
    (m : ℕ) (hres : ∃ (e : E d → ℝ), LipschitzWith ε e ∧ (∀ x, |e x| ≤ (ε:ℝ)/4) ∧
      GridAffine (enclosingDyadicGrid b m) (fun x => g x + e x)) :
    ∃ (p : E d → ℝ), Continuous p ∧ GridAffine (enclosingDyadicGrid b m) p ∧
      (∀ x ∈ (enclosingDyadicGrid b m).vertices, p x ≠ 0) ∧
      (∀ x, 0 < p x - g x ∧ |p x - g x| ≤ (ε:ℝ)) ∧
      LipschitzWith ε (fun x => p x - g x) := by
  obtain ⟨e,hl,hv,ha⟩ := hres
  have he : 0 < (ε:ℝ) := hε
  obtain ⟨δ,hδ,hnz⟩ := avoid_vertices _ (enclosingDyadicGrid_finite b m)
    (fun x => g x + e x) (show (ε:ℝ)/2 < 3*(ε:ℝ)/4 by linarith)
  let p (x : E d) := g x + e x + δ
  have hdiff (x : E d) : p x - g x = e x + δ := by unfold p; ring
  refine ⟨p,(hg.add hl.continuous).add continuous_const,
    ha.add_const δ,hnz,?_,?_⟩
  · intro x
    rw [hdiff]
    obtain ⟨hu,hw⟩ := abs_le.mp (hv x)
    have hp : 0 < e x + δ := by linarith only [hδ.1,hu,he]
    exact ⟨hp,by rw [abs_of_pos hp]; linarith only [hw,hδ.2]⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [hdiff,hdiff,dist_add_right]
    exact hl.dist_le_mul _ _

theorem shifted [NeZero d] (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (g : E d → ℝ) (hg : ContDiff ℝ 2 g) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ (m : ℕ) (p : E d → ℝ), Continuous p ∧ GridAffine (enclosingDyadicGrid b m) p ∧
      (∀ x ∈ (enclosingDyadicGrid b m).vertices, p x ≠ 0) ∧
      (∀ x, 0 < p x - g x ∧ |p x - g x| ≤ (ε:ℝ)) ∧
      LipschitzWith ε (fun x => p x - g x) := by
  obtain ⟨m,h⟩ := residual b g hg ε hε
  exact ⟨m,shift_residual b g hg.continuous ε hε m h⟩

end GridInterpolation
end RitzPk.Completion.Geometry.P18
