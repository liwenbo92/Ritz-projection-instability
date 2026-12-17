import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic

set_option autoImplicit false
open Set Metric Filter Topology

namespace RitzMain.Geometry

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def tangentPart (n x : E) : E := x - (inner ℝ n x) • n

theorem tangentPart_continuous (n : E) : Continuous (tangentPart n) :=
  continuous_id.sub ((continuous_const.inner continuous_id).smul continuous_const)

theorem tangentPart_smul_self {n : E} (hn : ‖n‖ = 1) (t : ℝ) :
    tangentPart n (t • n) = 0 := by
  simp [tangentPart, inner_smul_right, real_inner_self_eq_norm_sq, hn]

theorem norm_tangentPart_le {n : E} (hn : ‖n‖ = 1) (x : E) :
    ‖tangentPart n x‖ ≤ ‖x‖ := by
  have hinner : inner ℝ x n = inner ℝ n x := real_inner_comm n x
  have hsq : ‖tangentPart n x‖^2 = ‖x‖^2 - (inner ℝ n x)^2 := by
    simp only [tangentPart, norm_sub_sq_real, inner_smul_right, hinner,
      norm_smul, Real.norm_eq_abs, hn, mul_one, sq_abs]
    ring
  nlinarith [norm_nonneg (tangentPart n x), norm_nonneg x, sq_nonneg (inner ℝ n x)]

theorem tangentPart_mem_ball {n x : E} (hn : ‖n‖ = 1) {r : ℝ}
    (hx : x ∈ ball (0 : E) r) : tangentPart n x ∈ ball (0 : E) r := by
  rw [mem_ball, dist_zero_right] at hx ⊢
  exact (norm_tangentPart_le hn x).trans_lt hx

def tangentSubspace (n : E) : Submodule ℝ E := (innerSL ℝ n).ker

/-- The actual continuous linear projection, with its intrinsic target hyperplane. -/
def tangentProjection (n : E) (hn : ‖n‖ = 1) : E →L[ℝ] tangentSubspace n :=
  (ContinuousLinearMap.id ℝ E - (innerSL ℝ n).smulRight n).codRestrict
    (tangentSubspace n) (fun x => by
      change inner ℝ n (x - (inner ℝ n x) • n) = 0
      simp [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn])

@[simp] theorem tangentProjection_coe (n : E) (hn : ‖n‖ = 1) (x : E) :
    (tangentProjection n hn x : E) = tangentPart n x := rfl

@[simp] theorem tangentProjection_subspace (n : E) (hn : ‖n‖ = 1) (x : tangentSubspace n) :
    tangentProjection n hn (x : E) = x := by
  apply Subtype.ext
  change tangentPart n (x : E) = (x : E)
  have hx : inner ℝ n (x : E) = 0 := x.property
  simp [tangentPart, hx]

theorem tangentProjection_norm_le (n : E) (hn : ‖n‖ = 1) (x : E) :
    ‖tangentProjection n hn x‖ ≤ ‖x‖ := norm_tangentPart_le hn x

theorem intrinsic_height_extension_contDiffOn (n : E) (hn : ‖n‖ = 1)
    {r : ℝ} {h : tangentSubspace n → ℝ}
    (hh : ContDiffOn ℝ 2 h (ball (0 : tangentSubspace n) r)) :
    ContDiffOn ℝ 2 (h ∘ tangentProjection n hn) (ball (0 : E) r) := by
  apply hh.comp (tangentProjection n hn).contDiff.contDiffOn
  intro x hx
  rw [mem_ball, dist_zero_right] at hx ⊢
  exact (tangentProjection_norm_le n hn x).trans_lt hx

theorem ambient_height_restriction_contDiffOn (n : E) {r : ℝ} {h : E → ℝ}
    (hh : ContDiffOn ℝ 2 h (ball (0 : E) r)) :
    ContDiffOn ℝ 2 (h ∘ (tangentSubspace n).subtypeL)
      (ball (0 : tangentSubspace n) r) := by
  apply hh.comp (tangentSubspace n).subtypeL.contDiff.contDiffOn
  intro x hx
  change x ∈ ball (0 : tangentSubspace n) r
  simpa only [mem_ball, dist_zero_right] using hx

/-- A genuine one-sided continuous graph chart at a boundary point, expressed
without requiring connectedness or convexity of the ambient domain. The height
is evaluated only on the tangent hyperplane. -/
structure BoundaryGraph (Ω : Set E) (z : E) where
  radius : ℝ
  radius_pos : 0 < radius
  axis : E
  axis_unit : ‖axis‖ = 1
  height : E → ℝ
  height_zero : height 0 = 0
  height_continuous : ContinuousAt height 0
  mem_iff : ∀ x ∈ ball z radius,
    x ∈ Ω ↔ inner ℝ axis (x - z) < height (tangentPart axis (x - z))

/-- The usual intrinsic one-sided C2 graph interface, on the orthogonal hyperplane. -/
structure IntrinsicC2BoundaryGraph (Ω : Set E) (z : E) where
  radius : ℝ
  radius_pos : 0 < radius
  axis : E
  axis_unit : ‖axis‖ = 1
  height : tangentSubspace axis → ℝ
  height_zero : height 0 = 0
  height_C2 : ContDiffOn ℝ 2 height (ball (0 : tangentSubspace axis) radius)
  mem_iff : ∀ x ∈ ball z radius,
    x ∈ Ω ↔ inner ℝ axis (x - z) < height (tangentProjection axis axis_unit (x - z))

/-- The equivalent local cylinder convention, allowing different horizontal and
vertical radii. All coordinates still use the physical Euclidean inner product. -/
structure IntrinsicC2CylinderGraph (Ω : Set E) (z : E) where
  tangent_radius : ℝ
  tangent_radius_pos : 0 < tangent_radius
  vertical_radius : ℝ
  vertical_radius_pos : 0 < vertical_radius
  axis : E
  axis_unit : ‖axis‖ = 1
  height : tangentSubspace axis → ℝ
  height_zero : height 0 = 0
  height_C2 : ContDiffOn ℝ 2 height (ball (0 : tangentSubspace axis) tangent_radius)
  mem_iff : ∀ x, ‖tangentProjection axis axis_unit (x - z)‖ < tangent_radius →
    |inner ℝ axis (x - z)| < vertical_radius →
    (x ∈ Ω ↔ inner ℝ axis (x - z) < height (tangentProjection axis axis_unit (x - z)))

def IntrinsicC2CylinderGraph.toBallGraph {Ω : Set E} {z : E}
    (G : IntrinsicC2CylinderGraph Ω z) : IntrinsicC2BoundaryGraph Ω z where
  radius := min G.tangent_radius G.vertical_radius
  radius_pos := lt_min G.tangent_radius_pos G.vertical_radius_pos
  axis := G.axis
  axis_unit := G.axis_unit
  height := G.height
  height_zero := G.height_zero
  height_C2 := G.height_C2.mono (ball_subset_ball (min_le_left _ _))
  mem_iff := by
    intro x hx
    have hxn : ‖x - z‖ < min G.tangent_radius G.vertical_radius := by
      simpa only [mem_ball, dist_eq_norm] using hx
    have ht : ‖tangentProjection G.axis G.axis_unit (x - z)‖ < G.tangent_radius :=
      (tangentProjection_norm_le G.axis G.axis_unit (x - z)).trans_lt
        (hxn.trans_le (min_le_left _ _))
    have hi : |inner ℝ G.axis (x - z)| ≤ ‖x - z‖ := by
      simpa only [Real.norm_eq_abs, G.axis_unit, one_mul] using
        (norm_inner_le_norm (𝕜 := ℝ) G.axis (x - z))
    exact G.mem_iff x ht (hi.trans_lt (hxn.trans_le (min_le_right _ _)))

def IntrinsicC2BoundaryGraph.toCylinderGraph {Ω : Set E} {z : E}
    (G : IntrinsicC2BoundaryGraph Ω z) : IntrinsicC2CylinderGraph Ω z where
  tangent_radius := G.radius / 2
  tangent_radius_pos := half_pos G.radius_pos
  vertical_radius := G.radius / 2
  vertical_radius_pos := half_pos G.radius_pos
  axis := G.axis
  axis_unit := G.axis_unit
  height := G.height
  height_zero := G.height_zero
  height_C2 := G.height_C2.mono (ball_subset_ball (half_le_self G.radius_pos.le))
  mem_iff := by
    intro x ht hv
    have hsum : tangentPart G.axis (x - z) + (inner ℝ G.axis (x - z)) • G.axis = x - z := by
      simp only [tangentPart, sub_add_cancel]
    have hnorm : ‖x - z‖ ≤ ‖tangentProjection G.axis G.axis_unit (x - z)‖ +
        |inner ℝ G.axis (x - z)| := by
      change ‖x - z‖ ≤ ‖tangentPart G.axis (x - z)‖ + |inner ℝ G.axis (x - z)|
      have h := norm_add_le (tangentPart G.axis (x - z)) ((inner ℝ G.axis (x - z)) • G.axis)
      rw [hsum] at h
      simpa only [norm_smul, Real.norm_eq_abs, G.axis_unit, mul_one] using h
    have hx : x ∈ ball z G.radius := by
      rw [mem_ball, dist_eq_norm]
      linarith
    exact G.mem_iff x hx

/-- Explicit one-sided C2 boundary charts. The function is C2 on a neighborhood
in ambient coordinates; composing an intrinsic graph with the orthogonal tangent
projection gives this usual graph convention. Compactness/boundedness of the
domain are separate hypotheses in the eventual main theorem. -/
def HasOneSidedC2Boundary (Ω : Set E) : Prop :=
  ∀ z ∈ frontier Ω, ∃ G : BoundaryGraph Ω z,
    ContDiffOn ℝ 2 G.height (ball (0 : E) G.radius)

/-- The ambient-height convention imposes no extra extension assumption: both
directions from the intrinsic C2 graph are constructed on the same physical ball. -/
theorem hasOneSidedC2Boundary_iff_intrinsic {Ω : Set E} :
    HasOneSidedC2Boundary Ω ↔
      ∀ z ∈ frontier Ω, Nonempty (IntrinsicC2BoundaryGraph Ω z) := by
  constructor
  · intro h z hz
    obtain ⟨G, hG⟩ := h z hz
    refine ⟨{
      radius := G.radius
      radius_pos := G.radius_pos
      axis := G.axis
      axis_unit := G.axis_unit
      height := G.height ∘ (tangentSubspace G.axis).subtypeL
      height_zero := by simp [G.height_zero]
      height_C2 := ambient_height_restriction_contDiffOn G.axis hG
      mem_iff := ?_ }⟩
    intro x hx
    change x ∈ Ω ↔ inner ℝ G.axis (x - z) <
      G.height ((tangentProjection G.axis G.axis_unit (x - z)) : E)
    rw [tangentProjection_coe]
    exact G.mem_iff x hx
  · intro h z hz
    obtain ⟨G⟩ := h z hz
    let hA : E → ℝ := G.height ∘ tangentProjection G.axis G.axis_unit
    have hAC2 : ContDiffOn ℝ 2 hA (ball (0 : E) G.radius) :=
      intrinsic_height_extension_contDiffOn G.axis G.axis_unit G.height_C2
    have hA0 : hA 0 = 0 := by simp [hA, G.height_zero]
    have hAcont : ContinuousAt hA 0 := hAC2.continuousOn.continuousAt
      (isOpen_ball.mem_nhds (by simpa only [mem_ball, dist_self] using G.radius_pos))
    refine ⟨{
      radius := G.radius
      radius_pos := G.radius_pos
      axis := G.axis
      axis_unit := G.axis_unit
      height := hA
      height_zero := hA0
      height_continuous := hAcont
      mem_iff := ?_ }, hAC2⟩
    intro x hx
    simpa only [hA, Function.comp_apply, ← tangentProjection_coe G.axis G.axis_unit (x - z),
      tangentProjection_subspace] using G.mem_iff x hx

theorem hasOneSidedC2Boundary_iff_cylinder {Ω : Set E} :
    HasOneSidedC2Boundary Ω ↔
      ∀ z ∈ frontier Ω, Nonempty (IntrinsicC2CylinderGraph Ω z) := by
  rw [hasOneSidedC2Boundary_iff_intrinsic]
  constructor
  · intro h z hz
    obtain ⟨G⟩ := h z hz
    exact ⟨G.toCylinderGraph⟩
  · intro h z hz
    obtain ⟨G⟩ := h z hz
    exact ⟨G.toBallGraph⟩

/-- Every graph point has points outside the *closure* arbitrarily close to it. -/
theorem BoundaryGraph.exterior_ball {Ω : Set E} {z : E} (G : BoundaryGraph Ω z)
    {ε : ℝ} (hε : 0 < ε) : ∃ x ∈ ball z ε, x ∉ closure Ω := by
  let t := min (G.radius / 2) (ε / 2)
  have ht : 0 < t := lt_min (half_pos G.radius_pos) (half_pos hε)
  have htr : t < G.radius := (min_le_left _ _).trans_lt (half_lt_self G.radius_pos)
  have htε : t < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  let x := z + t • G.axis
  have hdist : dist x z = t := by
    simp only [x, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht, G.axis_unit, mul_one]
  have hxr : x ∈ ball z G.radius := by rwa [mem_ball, hdist]
  have hxε : x ∈ ball z ε := by rwa [mem_ball, hdist]
  have hpart : tangentPart G.axis (x - z) = 0 := by
    simpa only [x, add_sub_cancel_left] using tangentPart_smul_self G.axis_unit t
  let φ : E → ℝ := fun y => inner ℝ G.axis (y - z) - G.height (tangentPart G.axis (y - z))
  have hp : Continuous (fun y : E => tangentPart G.axis (y - z)) :=
    (tangentPart_continuous G.axis).comp (continuous_id.sub continuous_const)
  have hh : ContinuousAt G.height (tangentPart G.axis (x - z)) := by
    rw [hpart]
    exact G.height_continuous
  have hφ : ContinuousAt φ x :=
    (continuous_const.inner (continuous_id.sub continuous_const)).continuousAt.sub
      (hh.comp (f := fun y : E => tangentPart G.axis (y - z)) (x := x) hp.continuousAt)
  have hφx : φ x = t := by
    change inner ℝ G.axis (x - z) - G.height (tangentPart G.axis (x - z)) = t
    rw [hpart, G.height_zero, sub_zero]
    simp only [x, add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq,
      G.axis_unit, one_pow, mul_one]
  have hpos : 0 < φ x := by rwa [hφx]
  have hnpos : φ ⁻¹' Ioi 0 ∈ 𝓝 x := hφ.preimage_mem_nhds (Ioi_mem_nhds hpos)
  have hnball : ball z G.radius ∈ 𝓝 x := isOpen_ball.mem_nhds hxr
  have hncompl : Ωᶜ ∈ 𝓝 x := by
    apply mem_of_superset (inter_mem hnball hnpos)
    intro y hy
    change y ∉ Ω
    intro hyΩ
    have hlt := (G.mem_iff y hy.1).mp hyΩ
    have hgt : 0 < inner ℝ G.axis (y - z) -
        G.height (tangentPart G.axis (y - z)) := hy.2
    linarith
  have hxnot : x ∉ closure Ω := by
    have hxi : x ∈ interior Ωᶜ := mem_interior_iff_mem_nhds.mpr hncompl
    simpa only [interior_compl, mem_compl_iff] using hxi
  exact ⟨x, hxε, hxnot⟩

/-- Regular openness follows from local one-sided graphs, without a triangulation
or a global Lipschitz assumption. -/
theorem regular_open_of_boundaryGraphs {Ω : Set E} (hΩ : IsOpen Ω)
    (hgraphs : ∀ z ∈ frontier Ω, Nonempty (BoundaryGraph Ω z)) :
    interior (closure Ω) = Ω := by
  apply Subset.antisymm
  · intro z hz
    by_contra hzΩ
    have hfront : z ∈ frontier Ω := by
      rw [hΩ.frontier_eq]
      exact ⟨interior_subset hz, hzΩ⟩
    obtain ⟨G⟩ := hgraphs z hfront
    have hnhds : closure Ω ∈ 𝓝 z := mem_interior_iff_mem_nhds.mp hz
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    obtain ⟨x, hxball, hxnot⟩ := G.exterior_ball hε
    exact hxnot (hball hxball)
  · exact interior_maximal subset_closure hΩ

theorem HasOneSidedC2Boundary.regular_open {Ω : Set E} (h : HasOneSidedC2Boundary Ω)
    (hΩ : IsOpen Ω) : interior (closure Ω) = Ω := by
  apply regular_open_of_boundaryGraphs hΩ
  intro z hz
  obtain ⟨G, _hG⟩ := h z hz
  exact ⟨G⟩

end
end RitzMain.Geometry
