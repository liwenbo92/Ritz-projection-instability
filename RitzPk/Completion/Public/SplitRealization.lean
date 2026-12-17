import RitzPk.Completion.Public.SplitPrism
import RitzPk.Completion.Geometry.SameBoundaryImage

/-!
# Two ambient extensions and one fitted image

An auxiliary scale fixed independently of the mesh certifies the topology
of the volume secants. A second extension only sees frontier values, so
it gives quadratic displacement at the true mesh scale. The two open
images coincide by segment separation. This allows the original safety
and scheduling arguments to run without any change to their statements.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open RitzPk.Completion.Geometry
open scoped NNReal Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}
  {B : SplitBounds} {m : ℕ} {u : E d → ℝ}

namespace SplitPrism

theorem small_extensions (hd : 0 < d) (A M : ℝ≥0) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ H : ℝ, 0 ≤ H → H ≤ δ →
      ∀ (S : Set (E d)) (Y : E d → E d),
        (∀ x ∈ S, dist (Y x) x ≤ (A:ℝ)*H^2) →
        (∀ x ∈ S, ∀ y ∈ S, dist (Y x-x) (Y y-y) ≤ (A:ℝ)*H*dist x y) →
        ∃ X : SecantAmbient.Extension S Y C H M, ∀ x y,
          dist (X.map x-x) (X.map y-y) ≤ (1/2:ℝ)*dist x y := by
  obtain ⟨C,δ,hC,hδ,hExt⟩ := SecantAmbient.exists_uniform hd A A.coe_nonneg M
  refine ⟨C,min δ ((1/2)/C),hC,lt_min hδ (by positivity),?_⟩
  intro H hH hm S Y h₁ h₂
  obtain ⟨hl,hr⟩ := le_min_iff.mp hm
  obtain ⟨X⟩ := hExt H hH hl S Y h₁ h₂
  refine ⟨X,fun x y => (X.residual x y).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  rw [mul_comm]
  exact (le_div_iff₀ hC).mp hr

/-- There is one fixed small auxiliary scale for every sufficiently
late mesh and every admissible shift. -/
theorem volume_maps (Q : SurfaceP1Hierarchy P.proxy) (B : SplitBounds)
    (hd : 0 < d) (R : ℝ) (hR : 0 < R) (M : ℝ≥0) :
    ∃ C h : ℝ, ∀ᶠ m in atTop, ∀ {u : E d → ℝ} (Z : SplitPrism P Q B m u),
      HasUniformLipschitzBoundary (Z.U : Set (E d)) R M →
      ∃ X : SecantAmbient.Extension (closure (Z.U : Set (E d))) (Prism.assembled Z.M) C h M,
        ∀ x y, dist (X.map x-x) (X.map y-y) ≤ (1/2:ℝ)*dist x y := by
  let J := max 1 B.curvature
  obtain ⟨K,hK⟩ := Prism.uniform_lip_cover (d := d) R hR M
    (max 1 (B.inverseCost*B.curvature)) J
  let A := max J K
  obtain ⟨C,δ,_,hδ,hExt⟩ := small_extensions hd A M
  let η : ℝ≥0 := ⟨min 1 δ,(lt_min one_pos hδ).le⟩
  have hη : 0 < η := lt_min one_pos hδ
  have hη₁ : η ≤ 1 := show min (1:ℝ) δ ≤ 1 from min_le_left _ _
  refine ⟨C,(η:ℝ),?_⟩
  filter_upwards [eventual_pieces Q B hd hη] with m hm
  intro u Z hc
  obtain ⟨hcell,hs⟩ := hm Z
  have hl := hK hη₁ Z.U.isOpen hc (fun i => (Z.M.T i).cell) (Prism.residual Z.M)
    (fun i => (Z.M.T i).compactCell.isClosed) (le_of_eq Z.M.cover) hcell hs
  refine hExt (η:ℝ) η.coe_nonneg (min_le_right _ _) (closure (Z.U : Set (E d)))
    (Prism.assembled Z.M) ?_ ?_
  · intro x hx
    rw [dist_eq_norm]
    apply (hs x hx).trans
    rw [NNReal.coe_mul,NNReal.coe_pow]
    exact mul_le_mul_of_nonneg_right
      (show (J:ℝ) ≤ (A:ℝ) from le_max_left J K) (sq_nonneg _)
  · intro x hx y hy
    apply (hl.dist_le_mul x hx y hy).trans
    rw [NNReal.coe_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show (K:ℝ) ≤ (A:ℝ) from le_max_right J K)
        η.coe_nonneg) dist_nonneg

/-- Geometric decoupling. X carries the mesh, Y supplies the prescribed
map used in the later clearance estimates. Both agree on the frontier. -/
theorem fit_of_maps [NeZero d] (Z : SplitPrism P Q B m u)
    {R C h E₀ : ℝ} {M : ℝ≥0} (hR : 0 < R)
    (hc : HasUniformLipschitzBoundary (Z.U : Set (E d)) R M)
    (X : SecantAmbient.Extension (closure (Z.U : Set (E d))) (Prism.assembled Z.M) C h M)
    (Y : SecantAmbient.Extension (frontier (Z.U : Set (E d))) (Prism.assembled Z.M)
      E₀ (heightScale m) M)
    (hx : ∀ x y, dist (X.map x-x) (X.map y-y) ≤ (1/2:ℝ)*dist x y)
    (hy : ∀ x y, dist (Y.map x-x) (Y.map y-y) ≤ (1/2:ℝ)*dist x y) :
    Nonempty (FittedPrism P (B.imageBounds R hR M E₀ Y.constant_pos.le) m u) := by
  let D : TopologicalSpace.Opens (E d) :=
    ⟨X.map '' (Z.U : Set (E d)),X.map.isOpenMap _ Z.U.isOpen⟩
  have he : Y.map '' (Z.U : Set (E d)) = (D : Set (E d)) := by
    apply same_boundary_image Z.U.isOpen Y.map X.map hy hx
    intro x h
    exact (Y.agrees h).trans (X.agrees (frontier_subset_closure h)).symm
  obtain ⟨N,htop⟩ := Prism.affine_mesh Z.M Z.faces Z.compatible Z.boundary X D rfl
  have hh := Prism.image_metrics_at Z.M (H := heightScale m) X B.shape_pos Z.shape Z.sizes
  refine ⟨{
    U := Z.U
    subgraph := Z.subgraph
    charts := hc
    Y := Y.map
    displacement := fun x _ => Y.displacement x
    residual := fun x _ y _ => Y.residual x y
    D := D
    secants := he
    mesh := N
    sizes := ?_
    shape := ?_ }⟩
  · intro s
    obtain ⟨i,hi⟩ := htop s
    rw [hi]
    exact (hh i).1
  · intro s
    obtain ⟨i,hi⟩ := htop s
    change 0 < physicalInradius (simplicialTopCellHull N.complex s) ∧
      diam (simplicialTopCellHull N.complex s) /
        physicalInradius (simplicialTopCellHull N.complex s) ≤ 4*B.shape
    rw [hi]
    exact (hh i).2

theorem small_scale_late {f : ℕ → Prop} (hf : ∀ᶠ m in atTop, f m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ m : ℕ, heightScale m ≤ ε → f m := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hf
  refine ⟨heightScale (N+1),heightScale_pos _,?_⟩
  intro m hm
  apply hN
  by_contra! h
  have he : heightScale N ≤ heightScale m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h.le
  rw [heightScale_succ] at hm
  exact (half_lt_self (heightScale_pos N)).not_ge (he.trans hm)

end SplitPrism

/-- A single construction at the ungraded scales serves both G15 clocks.
The curvature hypothesis applies only to new outer pieces. -/
theorem HasSplitPrisms.fitted (fit : HasSplitPrisms P Q B) (hd : 2 ≤ d) :
    ∃ B₀ : PrismBounds, FitsNodalPrisms P Q B₀ := by
  have hp : 0 < d := by omega
  letI : NeZero d := ⟨hp.ne'⟩
  obtain ⟨L,hL⟩ := Q.uniform_shifted_lipschitz hd (P.proxySmooth 2)
    P.height P.heightLipschitz
  obtain ⟨R,M,hR,hcharts⟩ := P.uniform_subgraph_charts hp L
  obtain ⟨A,hfront⟩ := SplitPrism.frontier_bounds (Q := Q) (L := L) B R hR M
  obtain ⟨E₀,ε,hE,hε,hY⟩ := SplitPrism.small_extensions hp A M
  obtain ⟨C,h,hvol⟩ := SplitPrism.volume_maps Q B hp R hR M
  obtain ⟨σ,hσ,hX⟩ := SplitPrism.small_scale_late hvol
  obtain ⟨δ,hδ,build⟩ := fit
  refine ⟨B.imageBounds R hR M E₀ hE.le,min (min σ ε) (min δ (P.lower/2)),
    lt_min (lt_min hσ hε) (lt_min hδ (half_pos P.lower_pos)),?_⟩
  intro m shift hm hg
  obtain ⟨hσε,hδ'⟩ := le_min_iff.mp hm
  obtain ⟨hmσ,hmε⟩ := le_min_iff.mp hσε
  obtain ⟨Z⟩ := build m shift (hδ'.trans (min_le_left _ _))
    (fun x hx => ⟨(hg x hx).1,((hg x hx).2.trans (min_le_right _ _)).trans (min_le_left _ _)⟩)
  let u := fun x => Q.nodal m P.height x - shift
  have H : P.ShortHeight u L := ⟨hL m shift,fun x hx =>
    ⟨(hg x hx).1,((hg x hx).2.trans (min_le_right _ _)).trans (min_le_right _ _)⟩⟩
  have hc : HasUniformLipschitzBoundary (Z.U : Set (E d)) R M := by
    rw [Z.subgraph]
    exact hcharts u H
  obtain ⟨X,hx⟩ := hX m hmσ Z hc
  obtain ⟨hs,hr⟩ := hfront Z H hc
  obtain ⟨Y,hy⟩ := hY (heightScale m) (heightScale_pos m).le hmε
    (frontier (Z.U : Set (E d))) (Prism.assembled Z.M) hs hr
  exact Z.fit_of_maps hR hc X Y hx hy

end RitzPk.Completion.Public
