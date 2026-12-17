import RitzPk.Completion.Public.PrismRealization
import RitzPk.Completion.Public.FlowCone
import RitzPk.Completion.Geometry.PrismProxy
import RitzPk.Completion.Geometry.PrismOuterCell
import RitzPk.Completion.Geometry.PrismLipCover
import RitzPk.Completion.Geometry.PrismBoundaryCover

/-!
# Separate hypotheses on proxy cells and on new outer cells

The original hierarchy controls its own first-order secants. A new cell
needs scaled curvature and an inverse Lipschitz bound. Only the latter
class can meet the moving frontier. All constants precede the shift.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open RitzPk.Completion.Geometry
open scoped NNReal Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}

structure SplitBounds where
  (a b shape : ℝ)
  (curvature inverseCost : ℝ≥0)
  a_pos : 0 < a
  b_pos : 0 < b
  shape_pos : 0 < shape

def SplitBounds.imageBounds (B : SplitBounds) (R : ℝ) (hR : 0 < R) (M : ℝ≥0)
    (E : ℝ) (hE : 0 ≤ E) : PrismBounds where
  a := B.a/2
  b := 2*B.b
  shape := 4*B.shape
  radius := R
  lip := M
  error := E
  a_pos := half_pos B.a_pos
  b_pos := mul_pos (by norm_num) B.b_pos
  shape_pos := mul_pos (by norm_num) B.shape_pos
  radius_pos := hR
  error_nonneg := hE

/-- No assumption on charts of the shifted subgraph, no secant estimates
in the input, and no regularity upgrade on the original volume charts. -/
structure SplitPrism (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (B : SplitBounds) (m : ℕ) (u : E d → ℝ) where
  U : TopologicalSpace.Opens (E d)
  subgraph : (U : Set (E d)) = P.subgraph u
  M : MappedMesh U
  faces : M.FaceToFace
  compatible : M.CompatibleMaps
  boundary : M.BoundaryFitted
  shape : M.ShapeBound B.shape
  sizes : ∀ i, B.a*heightScale m ≤ diam (M.T i).cell ∧ diam (M.T i).cell ≤ B.b*heightScale m
  pieces : ∀ i, (∃ j, M.T i = (Q.mesh m).T j) ∨
    Prism.OuterCellRegular M i (prismScale m) B.curvature B.inverseCost

def HasSplitPrisms (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (B : SplitBounds) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (m : ℕ) (shift : ℝ), heightScale m ≤ δ →
    (∀ x ∈ frontier (P.proxy : Set (E d)),
      0 ≤ P.height x - (Q.nodal m P.height x - shift) ∧
      P.height x - (Q.nodal m P.height x - shift) ≤ δ) →
    Nonempty (SplitPrism P Q B m (fun x => Q.nodal m P.height x - shift))

namespace SplitPrism
variable {B : SplitBounds} {m : ℕ} {u : E d → ℝ} {L : ℝ≥0} (Z : SplitPrism P Q B m u)

abbrev outer (i : Fin Z.M.n) :=
  Prism.OuterCellRegular Z.M i (prismScale m) B.curvature B.inverseCost

theorem copy_eq {i : Fin Z.M.n} {j : Fin (Q.mesh m).n}
    (h : Z.M.T i = (Q.mesh m).T j) :
    EqOn (Prism.residual Z.M) (Prism.residual (Q.mesh m)) (Z.M.T i).cell := by
  intro x hx
  have hj : x ∈ ((Q.mesh m).T j).cell := by rw [← h]; exact hx
  have hsec := PrismProxy.same_secants Z.M (Q.mesh m) h (((Q.mesh m).T j).mapsInverse hj)
  unfold Prism.residual
  rw [Prism.assembled_on_cell Z.M Z.faces Z.compatible i hx,
    Prism.assembled_on_cell _ (Q.unchanged m).faceToFace (Q.unchanged m).compatible j hj]
  unfold Prism.secant
  rw [Function.comp_apply,Function.comp_apply,h,hsec]

theorem outer_cover (H : P.ShortHeight u L) :
    frontier (Z.U : Set (E d)) ⊆ ⋃ i : {i // Z.outer i}, (Z.M.T i.val).cell := by
  intro x hx
  have hcl := frontier_subset_closure hx
  rw [Z.M.cover] at hcl
  obtain ⟨i,hi⟩ := mem_iUnion.mp hcl
  rcases Z.pieces i with ⟨j,hj⟩ | h
  · rw [hj] at hi
    rw [Z.U.isOpen.frontier_eq,Z.subgraph] at hx
    exact (hx.2 (H.core_subset (Prism.tile_subset (Q.mesh m) j hi))).elim
  · exact mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩

theorem outer_bounds {i : Fin Z.M.n} (h : Z.outer i) :
    (∀ x ∈ (Z.M.T i).cell,
      ‖Prism.residual Z.M x‖ ≤ (↑(B.curvature * prismScale m ^ 2) : ℝ)) ∧
    LipschitzOnWith (B.inverseCost * B.curvature * prismScale m)
      (Prism.residual Z.M) (Z.M.T i).cell :=
  Prism.OuterCellRegular.bounds h (Y := Prism.assembled Z.M) (Prism.assembly_formula Z.M Z.faces Z.compatible i)

theorem frontier_bounds (B : SplitBounds) (R : ℝ) (hR : 0 < R) (M : ℝ≥0) :
    ∃ A : ℝ≥0, ∀ {m : ℕ} {u : E d → ℝ} (W : SplitPrism P Q B m u),
      P.ShortHeight u L → HasUniformLipschitzBoundary (W.U : Set (E d)) R M →
      (∀ x ∈ frontier (W.U : Set (E d)),
        dist (Prism.assembled W.M x) x ≤ (A:ℝ)*(heightScale m)^2) ∧
      ∀ x ∈ frontier (W.U : Set (E d)), ∀ y ∈ frontier (W.U : Set (E d)),
        dist (Prism.residual W.M x) (Prism.residual W.M y) ≤ (A:ℝ)*heightScale m*dist x y := by
  obtain ⟨K,hK⟩ := Prism.boundary_lip_cover (d := d) R hR M
    (B.inverseCost*B.curvature) B.curvature
  refine ⟨max B.curvature K,?_⟩
  intro m u W H hc
  have hh : prismScale m ≤ 1 := by
    change (1/2 : ℝ)^m ≤ 1
    exact pow_le_one₀ (by norm_num) (by norm_num)
  let S := fun i : {i // W.outer i} => (W.M.T i.val).cell
  have hsup : ∀ x ∈ frontier (W.U : Set (E d)),
      ‖Prism.residual W.M x‖ ≤ (↑(B.curvature * prismScale m ^ 2) : ℝ) := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (W.outer_cover H hx)
    exact (W.outer_bounds i.property).1 x hi
  have hl := hK hh W.U.isOpen hc S (Prism.residual W.M)
    (fun i => (W.M.T i.val).compactCell.isClosed) (W.outer_cover H)
    (fun i => (W.outer_bounds i.property).2) hsup
  constructor
  · intro x hx
    rw [dist_eq_norm]
    apply (hsup x hx).trans
    rw [NNReal.coe_mul,NNReal.coe_pow]
    exact mul_le_mul_of_nonneg_right
      (show (B.curvature:ℝ) ≤ ↑(max B.curvature K) from le_max_left B.curvature K) (sq_nonneg _)
  · intro x hx y hy
    apply (hl.dist_le_mul x hx y hy).trans
    rw [NNReal.coe_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show (K:ℝ) ≤ ↑(max B.curvature K) from le_max_right B.curvature K)
      (heightScale_pos m).le) dist_nonneg

/-- At the fixed auxiliary scale η the whole carrier has cellwise
Lipschitz cost ≤ Lη and sup cost ≤ Cη² for every sufficiently fine m.
This statement does not assign a rate in m to the proxy modulus. -/
theorem eventual_pieces (Q : SurfaceP1Hierarchy P.proxy) (B : SplitBounds)
    (hd : 0 < d) {η : ℝ≥0} (hη : 0 < η) :
    ∀ᶠ m in atTop, ∀ {u : E d → ℝ} (W : SplitPrism P Q B m u),
      (∀ i, LipschitzOnWith (max 1 (B.inverseCost*B.curvature)*η)
        (Prism.residual W.M) (W.M.T i).cell) ∧
      ∀ x ∈ closure (W.U : Set (E d)),
        ‖Prism.residual W.M x‖ ≤ (↑(max 1 B.curvature * η^2) : ℝ) := by
  have hη' : 0 < (η:ℝ) := hη
  have hlim := heightScale_tendsto_zero.eventually
    (Iio_mem_nhds (lt_min hη' (pow_pos hη' 2)))
  filter_upwards [Q.eventually_proxy_cells hd hη,Q.eventually_proxy_displacement hd zero_lt_one,
    hlim] with m hcell hdisp hm
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (show heightScale m < min (η:ℝ) ((η:ℝ)^2) from hm)
  have hle : prismScale m ≤ η := h₁.le
  intro u W
  constructor
  · intro i
    rcases W.pieces i with ⟨j,hj⟩ | ho
    · have hl : LipschitzOnWith η (Prism.residual W.M) (W.M.T i).cell := by
        apply LipschitzOnWith.of_dist_le_mul
        intro x hx y hy
        rw [W.copy_eq hj hx,W.copy_eq hj hy]
        rw [hj] at hx hy
        exact (hcell j).dist_le_mul _ hx _ hy
      exact hl.weaken (le_mul_of_one_le_left zero_le (le_max_left _ _))
    · exact (W.outer_bounds ho).2.weaken (mul_le_mul (le_max_right _ _) hle zero_le zero_le)
  · intro x hx
    rw [W.M.cover] at hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rcases W.pieces i with ⟨j,hj⟩ | ho
    · rw [W.copy_eq hj hi]
      rw [hj] at hi
      have hx' := Prism.tile_subset (Q.mesh m) j hi
      have h : ‖Prism.residual (Q.mesh m) x‖ ≤ heightScale m := by
        simpa only [Prism.residual,dist_eq_norm,one_mul] using hdisp x hx'
      apply (h.trans h₂.le).trans
      rw [← NNReal.coe_pow]
      exact (show η^2 ≤ max 1 B.curvature * η^2 from
        le_mul_of_one_le_left zero_le (le_max_left _ _))
    · exact ((W.outer_bounds ho).1 x hi).trans
        (show B.curvature * prismScale m ^ 2 ≤ max 1 B.curvature * η^2 from
          mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ zero_le hle 2) zero_le zero_le)

end SplitPrism
end RitzPk.Completion.Public
