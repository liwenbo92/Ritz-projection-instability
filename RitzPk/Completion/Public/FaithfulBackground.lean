import RitzPk.Completion.Public.FlowMotion
import RitzPk.Completion.Core.MovingFamily
import RitzPk.Completion.Geometry.SecantAmbientComposite
import RitzPk.Completion.Public.HeightSelections

/-!
# From fitted volume data to a strictly nested sequence of actual domains

The remaining geometric input concerns just one level at a time. It
contains no canonical seed, grading, support, growth, Ritz operator,
lift, ambient secant extension, clearance, nesting, or exhaustion.
The constants for extending the secant precede the safety shift.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter Metric
open RitzPk.Completion.Geometry
open scoped Topology NNReal Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

namespace FixedFlowHeight
variable (P : FixedFlowHeight Ω)

include P in
theorem ambient_nonempty : (Ω : Set (E d)).Nonempty := by
  rw [P.domain_eq]
  exact P.coreNonempty.mono (subset_closure.trans subset_union_left)

include P in
theorem ambient_bounded : Bornology.IsBounded (Ω : Set (E d)) := by
  have hc := (P.proxyBounded.isCompact_closure).of_isClosed_subset
    isClosed_frontier frontier_subset_closure
  have him := (hc.prod (isCompact_Icc (a := -P.a) (b := P.R))).image_of_continuousOn
    (P.smooth.continuousOn.mono P.smoothNeighborhood_contains)
  rw [P.domain_eq]
  apply P.coreCompact.isBounded.union
  apply him.isBounded.subset
  apply image_mono
  rintro x ⟨hp,ha,hb⟩
  exact ⟨hp,ha.le,hb.le.trans ((P.heightRange _ hp).2.trans P.upper_R.le)⟩

end FixedFlowHeight

/-- All geometric constants here must work for small vertical shifts
before their safety coefficient is chosen. -/
structure PrismBounds where
  (a b shape error radius : ℝ)
  lip : ℝ≥0
  a_pos : 0 < a
  b_pos : 0 < b
  shape_pos : 0 < shape
  error_nonneg : 0 ≤ error
  radius_pos : 0 < radius

/-- A local prescription on the volume and a genuine fitted affine
mesh of its image. No global embedding of the prescription is assumed. -/
structure FittedPrism (P : FixedFlowHeight Ω) (B : PrismBounds) (m : ℕ)
    (u : E d → ℝ) where
  U : TopologicalSpace.Opens (E d)
  subgraph : (U : Set (E d)) = P.subgraph u
  charts : HasUniformLipschitzBoundary (U : Set (E d)) B.radius B.lip
  Y : E d → E d
  displacement : ∀ x ∈ (U : Set (E d)), dist (Y x) x ≤ B.error*(heightScale m)^2
  residual : ∀ x ∈ (U : Set (E d)), ∀ y ∈ (U : Set (E d)),
    dist (Y x-x) (Y y-y) ≤ B.error*heightScale m*dist x y
  D : TopologicalSpace.Opens (E d)
  secants : Y '' (U : Set (E d)) = (D : Set (E d))
  mesh : BoundaryFittedMesh D
  sizes : ∀ s : simplicialTopCells mesh.complex,
    B.a*heightScale m ≤ diam (simplicialTopCellHull _ s) ∧
      diam (simplicialTopCellHull _ s) ≤ B.b*heightScale m
  shape : mesh.ShapeBound B.shape

/-- A purely geometric remaining input. The homeomorphism carrying
the domain to the intermediate subgraph is now derived separately. -/
def FitsNodalPrisms (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (B : PrismBounds) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (m : ℕ) (shift : ℝ), heightScale m ≤ δ →
    (∀ x ∈ frontier (P.proxy : Set (E d)),
      0 ≤ P.height x - (Q.nodal m P.height x - shift) ∧
      P.height x - (Q.nodal m P.height x - shift) ≤ δ) →
    Nonempty (FittedPrism P B m (fun x => Q.nodal m P.height x - shift))

structure HeightRoute (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (e shift : ℕ → ℝ) (f : ℕ → ℕ) (L : ℝ≥0) (C : ℝ) : Prop where
  increasing : StrictMono f
  windows : ∃ N : ℕ, ∀ t, f 0 ≤ t → ∃ j, t ≤ f j ∧ f j ≤ 2*t+N
  scale : ∀ m, (heightScale m)^2 ≤ e m
  small : Tendsto e atTop (𝓝 0)
  gap : ∃ D : ℝ, 0 < D ∧ ∀ m x, x ∈ frontier (P.proxy : Set (E d)) →
    0 ≤ P.height x - (Q.nodal m P.height x - shift m) ∧
    P.height x - (Q.nodal m P.height x - shift m) ≤ D*e m
  slope : ∀ m, LipschitzOnWith L (fun x => Q.nodal m P.height x - shift m)
    (frontier (P.proxy : Set (E d)))
  late : P.LateHeightBounds (fun m x => Q.nodal m P.height x - shift m) f L C

/-- This record refers only to geometries. Grading has not been requested. -/
structure FaithfulBackground (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (e shift : ℕ → ℝ) (f : ℕ → ℕ) where
  grid : MovingGrid Ω
  offset : ℕ
  level : ∀ j, grid.level j = f (offset+j)
  bounds : FaithfulGeometryBounds
  a_eq : bounds.a = grid.a
  b_eq : bounds.b = grid.b
  map_eq : bounds.mapLip = bounds.rate
  W : ℕ → E d ≃ₜ E d
  composite : ∀ j, SecantAmbient.Composite (W j) (Ω : Set (E d))
    (grid.domain j : Set (E d)) bounds.rate (e (grid.level j))
  charts : ∀ j, HasUniformLipschitzBoundary (grid.domain j : Set (E d))
    bounds.chartRadius bounds.chartLip
  intermediate : ℕ → TopologicalSpace.Opens (E d)
  range : ∀ j x, x ∈ frontier (P.proxy : Set (E d)) →
    0 < Q.nodal (grid.level j) P.height x - shift (grid.level j) ∧
      Q.nodal (grid.level j) P.height x - shift (grid.level j) ≤ P.upper
  slope : ∀ j, LipschitzOnWith bounds.heightLip
    (fun x => Q.nodal (grid.level j) P.height x - shift (grid.level j))
    (frontier (P.proxy : Set (E d)))
  subgraph : ∀ j, (intermediate j : Set (E d)) =
    P.subgraph (fun x => Q.nodal (grid.level j) P.height x - shift (grid.level j))
  secant : ℕ → E d ≃ₜ E d
  image : ∀ j, secant j '' (intermediate j : Set (E d)) = (grid.domain j : Set (E d))
  displacement : ∀ j x, dist (secant j x) x ≤ bounds.secant*(heightScale (grid.level j))^2
  residual : ∀ j x y, dist (secant j x-x) (secant j y-y) ≤
    bounds.secant*heightScale (grid.level j)*dist x y
  clearance : ∀ j x, x ∈ closure (intermediate j : Set (E d)) →
    2*bounds.secant*(heightScale (grid.level j))^2 < infDist x (Ω : Set (E d))ᶜ

variable {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}
  {B : PrismBounds} {e shift : ℕ → ℝ} {f : ℕ → ℕ} {L : ℝ≥0} {C : ℝ}

theorem FitsNodalPrisms.background (fit : FitsNodalPrisms P Q B) (hd : 0 < d)
    (hC : 0 < C) {ε : ℝ} (hε : 0 < ε)
    (extend : ∀ H : ℝ, 0 ≤ H → H ≤ ε → ∀ (S : Set (E d)) (Y : E d → E d),
        (∀ x ∈ S, dist (Y x) x ≤ B.error*H^2) →
        (∀ x ∈ S, ∀ y ∈ S, dist (Y x-x) (Y y-y) ≤ B.error*H*dist x y) →
        Nonempty (SecantAmbient.Extension S Y C H B.lip))
    (R : HeightRoute P Q e shift f L C) :
    Nonempty (FaithfulBackground P Q e shift f) := by
  obtain ⟨D,hD,hgap⟩ := R.gap
  obtain ⟨δ,hδ,hfit⟩ := fit
  obtain ⟨M₀,hM₀,hvertical⟩ := P.vertical_ambient hd L
  let M := M₀*max D 1
  have hM : 0 < M := mul_pos hM₀ (lt_max_of_lt_left hD)
  have hMM : M₀ ≤ M := le_mul_of_one_le_right hM₀.le (le_max_right _ _)
  let u := fun m x => Q.nodal m P.height x - shift m
  have ht := R.increasing.tendsto_atTop
  have hsmall := ht.eventually ((show Tendsto (fun i => D*e i) atTop (𝓝 0) by
    simpa only [mul_zero] using R.small.const_mul D).eventually
      (gt_mem_nhds (lt_min hδ (half_pos P.lower_pos))))
  have hscale := ht.eventually (heightScale_tendsto_zero.eventually
    (gt_mem_nhds (lt_min hδ hε)))
  obtain ⟨n,hn⟩ := eventually_atTop.mp (hsmall.and (hscale.and
    ((ht.eventually R.late.range).and ((ht.eventually R.late.clearance).and R.late.nesting))))
  let g := fun j => f (n+j)
  have hg : StrictMono g := R.increasing.comp (fun _ _ h => Nat.add_lt_add_left h n)
  have hs (j : ℕ) := hn (n+j) (Nat.le_add_right n j)
  have he (j : ℕ) : 0 ≤ e (g j) := (sq_nonneg _).trans (R.scale _)
  have hH (j : ℕ) : heightScale (g j) < min δ ε := (hs j).2.1
  have hgapCost (j : ℕ) : D*e (g j) ≤ min δ (P.lower/2) :=
    (show D*e (g j) < min δ (P.lower/2) from (hs j).1).le
  let T := fun j => Classical.choice (hfit (g j) (shift (g j))
    ((hH j).le.trans (min_le_left _ _))
    (fun x hx => ⟨(hgap _ x hx).1,(hgap _ x hx).2.trans
      ((hgapCost j).trans (min_le_left _ _))⟩))
  have hvert (j : ℕ) := hvertical (u (g j)) (D*e (g j)) (mul_nonneg hD.le (he j))
    ((hgapCost j).trans (min_le_right _ _)) (R.slope (g j)) (hgap (g j))
  choose V hVU hmove hf hb using hvert
  have hmove' (j : ℕ) (x : E d) : dist (V j x) x ≤ M*e (g j) :=
    (hmove j x).trans ((mul_assoc _ _ _).symm.le.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hM₀.le) (he j)))
  let X := fun j => Classical.choice (extend (heightScale (g j)) (heightScale_pos _).le
    ((hH j).le.trans (min_le_right _ _)) _ _ (T j).displacement (T j).residual)
  have hcover (j : ℕ) : (X j).map '' ((T j).U : Set (E d)) = ((T j).D : Set (E d)) :=
    ((X j).image_eq Subset.rfl).trans (T j).secants
  have hsub (j : ℕ) : ((T j).U : Set (E d)) = P.subgraph (u (g j)) := (T j).subgraph
  have hc (j : ℕ) : ∀ x ∈ closure ((T j).U : Set (E d)),
      2*C*(heightScale (g j))^2 < infDist x (Ω : Set (E d))ᶜ := by
    rw [hsub]
    exact (hs j).2.2.2.1
  let W := fun j => (V j).trans (X j).map
  have hw (j : ℕ) : SecantAmbient.Composite (W j) (Ω : Set (E d))
      ((T j).D : Set (E d)) (2*M+C) (e (g j)) := by
    rw [← hcover j]
    exact (X j).composite (V j) hM.le (R.scale _) ((hVU j).trans (hsub j).symm)
      (hmove' j)
      (fun x y => (hf j x y).trans (mul_le_mul_of_nonneg_right hMM dist_nonneg))
      (fun x y => (hb j x y).trans (mul_le_mul_of_nonneg_right hMM dist_nonneg))
  have hinside (j : ℕ) : closure ((T j).D : Set (E d)) ⊆ (Ω : Set (E d)) := by
    rw [← hcover j]
    exact (X j).closure_subset (hc j)
  have hnest (j : ℕ) : closure ((T j).D : Set (E d)) ⊆ ((T (j+1)).D : Set (E d)) := by
    have him (i : ℕ) : (X i).map '' P.subgraph (u (g i)) = ((T i).D : Set (E d)) :=
      (congrArg (Set.image (X i).map) (hsub i).symm).trans (hcover i)
    rw [← him j,← him (j+1)]
    have h := (hs j).2.2.2.2
    exact h (R.slope _) (X j).map (X (j+1)).map
      (X j).displacement (X (j+1)).displacement
  have hfront : (frontier (Ω : Set (E d))).Nonempty := by
    rw [P.boundary_eq]
    exact (bounded_open_frontier_nonempty hd P.proxy P.proxyBounded P.proxyNonempty).image _
  let G : MovingGrid Ω := {
    dimension_pos := hd
    bounded := P.ambient_bounded
    nonempty := P.ambient_nonempty
    a := B.a
    b := B.b
    shape := B.shape
    a_pos := B.a_pos
    b_pos := B.b_pos
    shape_pos := B.shape_pos
    level := g
    increasing := hg
    domain := fun j => (T j).D
    mesh := fun j => (T j).mesh
    domain_nonempty := fun j => by
      rw [← (hw j).domainImage]
      exact P.ambient_nonempty.image (W j)
    inside := hinside
    strictNested := hnest
    exhausts := compact_exhaustion_of_clearance hfront
      (fun j => ((T j).D : Set (E d))) (fun j => (2*M+C)*e (g j))
      (by simpa only [mul_zero,Function.comp_def] using
        (R.small.comp hg.tendsto_atTop).const_mul (2*M+C))
      (Eventually.of_forall fun j => (hw j).coreInclusion)
    mesh_bounds := fun j => ⟨(T j).sizes,(T j).shape⟩ }
  have hr : 0 < 2*M+C := by positivity
  let bounds : FaithfulGeometryBounds := {
    rate := 2*M+C
    secant := C
    a := B.a
    b := B.b
    chartRadius := B.radius/2
    chartLip := 4*graphParameterFactor B.lip
    heightLip := L
    mapLip := 2*M+C
    rate_pos := hr
    secant_pos := hC
    a_pos := B.a_pos
    b_pos := B.b_pos
    chartRadius_pos := half_pos B.radius_pos
    mapLip_pos := hr }
  refine ⟨⟨G,n,fun _ => rfl,bounds,rfl,rfl,rfl,W,hw,?_,fun j => (T j).U,
    fun j => (hs j).2.2.1,fun j => R.slope _,hsub,fun j => (X j).map,hcover,
    fun j => (X j).displacement,fun j => (X j).residual,hc⟩⟩
  intro j
  change HasUniformLipschitzBoundary ((T j).D : Set (E d)) _ _
  rw [← hcover j]
  exact (X j).charts (T j).charts

end RitzPk.Completion.Public
