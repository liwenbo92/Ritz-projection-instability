import RitzPk.Completion.Geometry.UniformClearanceHierarchy

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzMain.Geometry.Collar RitzMain.Geometry.OrderedRefinement
open RitzMain.Geometry.AffineInterpolation Set Metric Filter
open scoped Classical Pointwise Topology

variable {d : ℕ}

/-- Dimension-only finite geometry. No ambient domain, truncation,
source, grading or asymptotic family occurs among these fields. -/
structure UnboundedClearanceReference (d : ℕ) where
  dimension_pos : 0 < d
  basis : AffineBasis (Fin (d+1)) ℝ (E d)
  unitBall : closedBall (0 : E d) 1 ⊆ interior (affineBasisHull basis)
  (a b shape : ℝ)
  a_pos : 0 < a
  b_pos : 0 < b
  shape_pos : 0 < shape
  diameter : ∀ m, fullFacePhysicalDiamBounds (enclosingDyadicGrid basis m)
    (a*dyadic m) (b*dyadic m)
  shapeBound : ∀ m, fullFacePhysicalShapeBound d (enclosingDyadicGrid basis m) shape

theorem unboundedClearanceReference_exists (hd : 0 < d) :
    Nonempty (UnboundedClearanceReference d) := by
  letI : NeZero d := ⟨by omega⟩
  obtain ⟨B⟩ : Nonempty (AffineBasis (Fin (d+1)) ℝ (E d)) :=
    AffineBasis.exists_affineBasis_of_finiteDimensional (by simp [E])
  let c := centeredMacroBasis B
  obtain ⟨R,hR,hball⟩ := UniformClearance.exists_dilation_enclosing c
    (zero_mem_interior_centeredMacroBasis B)
    (closedBall (0 : E d) 1) isBounded_closedBall
  let b := scaledTranslatedBasis c (0 : E d) R hR
  obtain ⟨a,b',κ,ha,hb,hκ,hgrid⟩ := exists_enclosingDyadicGrid_physical_bounds b
  exact ⟨⟨hd,b,hball,a,b',κ,ha,hb,hκ,
    fun m => (hgrid m).1,fun m => (hgrid m).2⟩⟩

namespace UnboundedClearance

def radius (m : ℕ) : ℝ := (2 : ℝ)^m

theorem radius_pos (m : ℕ) : 0 < radius m := pow_pos (by norm_num) _

theorem radius_mono : Monotone radius := by
  intro i j hij
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hij

theorem nat_succ_le_radius (m : ℕ) : (m : ℝ)+1 ≤ radius m := by
  induction m with
  | zero => norm_num [radius]
  | succ m hm =>
    rw [radius, pow_succ]
    change (m : ℝ)+1 ≤ (2 : ℝ)^m at hm
    push_cast
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) m]

/-- Expansion and double refinement cancel one of the two dyadic
factors. No variable diameter envelope is hidden in the clock. -/
theorem radius_gridScale (m : ℕ) : radius m * dyadic (m+m) = dyadic m := by
  have hcancel : (2 : ℝ)^m*(1/2 : ℝ)^m=1 := by
    rw [← mul_pow]
    norm_num
  simp only [radius,dyadic,pow_add]
  calc
    (2 : ℝ)^m*((1/2 : ℝ)^m*(1/2 : ℝ)^m) =
        ((2 : ℝ)^m*(1/2 : ℝ)^m)*(1/2 : ℝ)^m := by ring
    _ = (1/2 : ℝ)^m := by rw [hcancel,one_mul]

def truncation (Ω : TopologicalSpace.Opens (E d)) (x : E d) (m : ℕ) :
    TopologicalSpace.Opens (E d) :=
  ⟨(Ω : Set (E d)) ∩ ball x (radius m), Ω.isOpen.inter isOpen_ball⟩

theorem truncation_inside (Ω : TopologicalSpace.Opens (E d)) (x : E d) (m : ℕ) :
    (truncation Ω x m : Set (E d)) ⊆ (Ω : Set (E d)) := fun _ h => h.1

theorem truncation_bounded (Ω : TopologicalSpace.Opens (E d)) (x : E d) (m : ℕ) :
    Bornology.IsBounded (truncation Ω x m : Set (E d)) :=
  isBounded_ball.subset (fun _ h => h.2)

theorem truncation_nonempty (Ω : TopologicalSpace.Opens (E d))
    {x : E d} (hx : x ∈ (Ω : Set (E d))) (m : ℕ) :
    (truncation Ω x m : Set (E d)).Nonempty :=
  ⟨x,hx,mem_ball_self (radius_pos m)⟩

theorem truncation_mono (Ω : TopologicalSpace.Opens (E d)) (x : E d) :
    Monotone (fun m => (truncation Ω x m : Set (E d))) := by
  intro i j hij y hy
  exact ⟨hy.1,ball_subset_ball (radius_mono hij) hy.2⟩

theorem truncation_frontier_nonempty (hd : 0 < d)
    (Ω : TopologicalSpace.Opens (E d)) {x : E d}
    (hx : x ∈ (Ω : Set (E d))) (m : ℕ) :
    (frontier (truncation Ω x m : Set (E d))).Nonempty :=
  bounded_open_frontier_nonempty hd _ (truncation_bounded Ω x m)
    (truncation_nonempty Ω hx m)

/-- Every compact subset lies in all sufficiently late bounded
truncations. This is set inclusion, not a global Hausdorff assertion. -/
theorem truncation_exhausts (Ω : TopologicalSpace.Opens (E d)) (x : E d)
    (K : Set (E d)) (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (E d))) :
    ∀ᶠ m in atTop, K ⊆ (truncation Ω x m : Set (E d)) := by
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_ball x).mp hK.isBounded
  obtain ⟨N,hN⟩ := exists_nat_gt R
  filter_upwards [eventually_ge_atTop N] with m hm
  intro y hy
  refine ⟨hKΩ hy,?_⟩
  apply ball_subset_ball _ (hR hy)
  have hNm : (N : ℝ) ≤ m := by exact_mod_cast hm
  exact (by linarith : R ≤ (m : ℝ)+1).trans (nat_succ_le_radius m)

/-- Interior clearance increases under open-set inclusion, provided
the two frontiers are nonempty. This uses actual interior balls and
never the real-valued distance to the empty set. -/
theorem frontier_clearance_mono {U V : TopologicalSpace.Opens (E d)}
    (hU : (frontier (U : Set (E d))).Nonempty)
    (hV : (frontier (V : Set (E d))).Nonempty)
    (hUV : (U : Set (E d)) ⊆ (V : Set (E d)))
    {x : E d} (hx : x ∈ (U : Set (E d))) :
    infDist x (frontier (U : Set (E d))) ≤
      infDist x (frontier (V : Set (E d))) :=
  radius_le_clearance_of_ball_subset hV
    ((ball_subset_of_clearance hU hx (le_refl _)).trans hUV)

end UnboundedClearance

namespace UnboundedClearanceReference
variable (G : UnboundedClearanceReference d)

def expandingBasis (x : E d) (m : ℕ) : AffineBasis (Fin (d+1)) ℝ (E d) :=
  scaledTranslatedBasis G.basis x (UnboundedClearance.radius m)
    (UnboundedClearance.radius_pos m)

local instance expandingLabelsFintype (m : ℕ) :
    Fintype (OrderedGridCellLabel d (dyadicResolution (m+m))
      (dyadicResolution_pos (m+m))) := by
  unfold OrderedGridCellLabel
  exact Fintype.ofFinite _

def bases (x : E d) (m : ℕ) := dyadicClearanceBases (G.expandingBasis x m) (m+m)

def domain (Ω : TopologicalSpace.Opens (E d)) (x : E d) (m : ℕ) :
    TopologicalSpace.Opens (E d) :=
  clearanceDomain (G.bases x m) (UnboundedClearance.truncation Ω x m) (dyadic m)

def mesh (Ω : TopologicalSpace.Opens (E d)) (x : E d) (m : ℕ) :
    BoundaryFittedMesh (G.domain Ω x m) :=
  clearanceMesh (G.bases x m) (UnboundedClearance.truncation Ω x m) (dyadic m)
    (macroGridBases_inter (G.expandingBasis x m)
      (dyadicResolution (m+m)) (dyadicResolution_pos (m+m)))

theorem expandingHull (x : E d) (m : ℕ) :
    physicalSectionScale x (UnboundedClearance.radius m) '' affineBasisHull G.basis =
      affineBasisHull (G.expandingBasis x m) := by
  rw [physicalSectionScale_image_affineBasisHull,← range_comp]
  have heq : physicalSectionScale x (UnboundedClearance.radius m) ∘ G.basis =
      (G.expandingBasis x m : Fin (d+1) → E d) := by
    funext i
    simp only [Function.comp_apply,expandingBasis,scaledTranslatedBasis_apply,
      physicalSectionScale]
  rw [heq]
  rfl

theorem truncation_covered (Ω : TopologicalSpace.Opens (E d)) (x : E d) (m : ℕ) :
    (UnboundedClearance.truncation Ω x m : Set (E d)) ⊆ basisUnion (G.bases x m) := by
  rw [bases,dyadicClearanceBases_union,← G.expandingHull]
  intro y hy
  let R := UnboundedClearance.radius m
  have hR : 0 < R := UnboundedClearance.radius_pos m
  refine ⟨R⁻¹ • (y-x),interior_subset (G.unitBall ?_),?_⟩
  · rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR),inv_mul_eq_div]
    apply (div_le_iff₀ hR).mpr
    simpa only [one_mul,dist_eq_norm] using (hy.2 : dist y x < R).le
  · change x + R • (R⁻¹ • (y - x)) = y
    rw [smul_inv_smul₀ hR.ne']; abel

theorem expandingGrid_bounds (x : E d) (m : ℕ) :
    fullFacePhysicalDiamBounds (enclosingDyadicGrid (G.expandingBasis x m) (m+m))
      (G.a*dyadic m) (G.b*dyadic m) ∧
    fullFacePhysicalShapeBound d
      (enclosingDyadicGrid (G.expandingBasis x m) (m+m)) G.shape := by
  have h := UniformClearance.enclosingDyadicGrid_scaled_bounds G.dimension_pos
    G.basis x (UnboundedClearance.radius m) (UnboundedClearance.radius_pos m)
    (fun n => ⟨G.diameter n,G.shapeBound n⟩) (m+m)
  have heq (c : ℝ) : (UnboundedClearance.radius m*c)*dyadic (m+m)=c*dyadic m := by
    calc
      _ = c*(UnboundedClearance.radius m*dyadic (m+m)) := by ring
      _ = _ := by rw [UnboundedClearance.radius_gridScale]
  simpa only [expandingBasis,heq] using h

theorem bases_bounds (x : E d) (m : ℕ)
    (i : OrderedGridCellLabel d (dyadicResolution (m+m)) (dyadicResolution_pos (m+m))) :
    G.a*dyadic m ≤ diam (basisHull (G.bases x m) i) ∧
      diam (basisHull (G.bases x m) i) ≤ G.b*dyadic m ∧
      0 < physicalInradius (basisHull (G.bases x m) i) ∧
      diam (basisHull (G.bases x m) i) /
        physicalInradius (basisHull (G.bases x m) i) ≤ G.shape := by
  have h := G.expandingGrid_bounds x m
  let s := basisCellVertices (G.bases x m i)
  have hs : s ∈ (enclosingDyadicGrid (G.expandingBasis x m) (m+m)).faces :=
    macroGridCellBasis_cell_mem_faces (G.expandingBasis x m)
      (dyadicResolution (m+m)) (dyadicResolution_pos (m+m)) i.val.1 i.val.2 i.property
  have hcard : s.card=d+1 := physicalBasisCellVertices_card _
  simpa only [s,coe_basisCellVertices] using!
    And.intro (h.1 s hs hcard).1 (And.intro (h.1 s hs hcard).2 (h.2 s hs hcard))

theorem compact (Ω : TopologicalSpace.Opens (E d)) (x : E d) (m : ℕ) :
    IsCompact (closure (G.domain Ω x m : Set (E d))) :=
  clearanceDomain_compact _ _ _

theorem inside_truncation (Ω : TopologicalSpace.Opens (E d)) (x : E d) (m : ℕ) :
    closure (G.domain Ω x m : Set (E d)) ⊆
      (UnboundedClearance.truncation Ω x m : Set (E d)) :=
  clearanceDomain_inside _ _ _

theorem inside (Ω : TopologicalSpace.Opens (E d)) (x : E d) (m : ℕ) :
    closure (G.domain Ω x m : Set (E d)) ⊆ (Ω : Set (E d)) :=
  (G.inside_truncation Ω x m).trans (UnboundedClearance.truncation_inside Ω x m)

theorem clearance (Ω : TopologicalSpace.Opens (E d)) (x : E d) (m : ℕ)
    {y : E d} (hy : y ∈ closure (G.domain Ω x m : Set (E d))) :
    dyadic m ≤ infDist y (frontier (UnboundedClearance.truncation Ω x m : Set (E d))) :=
  clearanceDomain_clearance _ _ _ hy

theorem deepCore (Ω : TopologicalSpace.Opens (E d)) {x : E d}
    (hx : x ∈ (Ω : Set (E d))) (m : ℕ) :
    deepInterior (UnboundedClearance.truncation Ω x m : Set (E d))
      ((G.b+1)*dyadic m) ⊆ (G.domain Ω x m : Set (E d)) := by
  simpa only [add_mul,one_mul] using!
    deepInterior_subset_clearanceDomain (G.bases x m)
      (UnboundedClearance.truncation Ω x m) (dyadic m)
      (UnboundedClearance.truncation_frontier_nonempty G.dimension_pos Ω hx m)
      (G.truncation_covered Ω x m) (fun i => (G.bases_bounds x m i).2.1)
      (dyadic_pos m).le

theorem mesh_bounds (Ω : TopologicalSpace.Opens (E d)) (x : E d) (m : ℕ) :
    (∀ s : simplicialTopCells (G.mesh Ω x m).complex,
      G.a*dyadic m ≤ diam (simplicialTopCellHull _ s) ∧
        diam (simplicialTopCellHull _ s) ≤ G.b*dyadic m) ∧
      (G.mesh Ω x m).ShapeBound G.shape := by
  refine ⟨?_,?_⟩
  · exact clearanceMesh_diameter_bounds _ _ _ _
      (fun i => ⟨(G.bases_bounds x m i).1,(G.bases_bounds x m i).2.1⟩)
  · exact clearanceMesh_shape_bound _ _ _ _
      (fun i => (G.bases_bounds x m i).2.2)

/-- The proof fixes one bounded truncation around a compact set first,
then transfers its positive clearance to every later truncation. No
uniform ambient Poincare or ambient frontier is used. -/
theorem exhausts (Ω : TopologicalSpace.Opens (E d)) {x : E d}
    (hx : x ∈ (Ω : Set (E d))) (K : Set (E d))
    (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (E d))) :
    ∀ᶠ m in atTop, K ⊆ (G.domain Ω x m : Set (E d)) := by
  obtain ⟨N,hN⟩ := (UnboundedClearance.truncation_exhausts Ω x K hK hKΩ).exists
  have hfront (m : ℕ) :=
    UnboundedClearance.truncation_frontier_nonempty G.dimension_pos Ω hx m
  obtain ⟨δ,hδ,hclear⟩ := compact_uniform_clearance (hfront N) K hK hN
  have ht : Tendsto (fun m => (G.b+1)*dyadic m) atTop (𝓝 0) := by
    simpa only [mul_zero] using dyadic_tendsto_zero.const_mul (G.b+1)
  filter_upwards [eventually_ge_atTop N,ht.eventually (Iio_mem_nhds hδ)] with m hm hsmall
  intro y hy
  apply G.deepCore Ω hx m
  refine ⟨UnboundedClearance.truncation_mono Ω x hm (hclear hy).1,?_⟩
  exact (hsmall.trans (hclear hy).2).trans_le
    (UnboundedClearance.frontier_clearance_mono (hfront N) (hfront m)
      (UnboundedClearance.truncation_mono Ω x hm) (hclear hy).1)

end UnboundedClearanceReference
end RitzPk.Completion.Geometry
