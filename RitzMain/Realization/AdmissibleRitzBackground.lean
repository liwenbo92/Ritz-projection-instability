import RitzMain.Realization.BoundaryFittedMeshMetrics
import RitzMain.Realization.ScaleSelection
import RitzMain.Geometry.OneSidedDomain
import RitzMain.Geometry.TopCellBoundaryLocality
import RitzMain.Analysis.H01DomainNorms

/-! The fixed Module A background data, physical inner localization, and boundary estimates. -/

set_option autoImplicit false
noncomputable section

namespace RitzMain.Analysis.Sobolev
open Set Metric Filter MeasureTheory RitzMain.Geometry RitzMain.Geometry.Collar ScaleSelection
open scoped Distributions ENNReal NNReal Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def deepInterior (U : Set (E d)) (r : ℝ) : Set (E d) :=
  {x | x ∈ U ∧ r < infDist x (frontier U)}

def HasUniformLipschitzBoundary (U : Set (E d)) (r : ℝ) (L : ℝ≥0) : Prop :=
  0 < r ∧ ∀ z ∈ frontier U, ∃ G : BoundaryGraph U z,
    G.radius = r ∧ LipschitzOnWith L G.height (ball 0 r)

/-- Background data for C.1. The construction does not require a common chart radius. The ENNReal Hausdorff formulation
expresses finiteness explicitly and allows the geometric constant to vanish. -/
structure AdmissibleRitzBackground (Ω : TopologicalSpace.Opens (E d)) where
  D : ℕ → TopologicalSpace.Opens (E d)
  start : ℕ
  mesh : ∀ m, start ≤ m → BoundaryFittedMesh (D m)
  a₀ : ℝ
  b₀ : ℝ
  κ₀ : ℝ
  geom : ℝ
  a₀_pos : 0 < a₀
  b₀_pos : 0 < b₀
  κ₀_pos : 0 < κ₀
  geom_nonneg : 0 ≤ geom
  inner : ∀ m, start ≤ m → D m ≤ Ω
  shape : ∀ m (hm : start ≤ m), (mesh m hm).ShapeBound κ₀
  diameter : ∀ m (hm : start ≤ m) (s : simplicialTopCells (mesh m hm).complex),
    a₀ * dyadic m ≤ diam (simplicialTopCellHull (mesh m hm).complex s) ∧
      diam (simplicialTopCellHull (mesh m hm).complex s) ≤ b₀ * dyadic m
  deep : ∀ m, start ≤ m → deepInterior (Ω : Set (E d)) (geom * dyadic m ^ 2) ⊆ D m
  hausdorff : ∀ m, start ≤ m →
    hausdorffEDist (frontier (D m : Set (E d))) (frontier (Ω : Set (E d))) ≤
      ENNReal.ofReal (geom * dyadic m ^ 2)

theorem bounded_open_frontier_nonempty (hd : 0 < d) (U : TopologicalSpace.Opens (E d))
    (hBounded : Bornology.IsBounded (U : Set (E d))) (hne : (U : Set (E d)).Nonempty) :
    (frontier (U : Set (E d))).Nonempty := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  letI : Nontrivial (E d) := inferInstance
  refine nonempty_frontier_iff.mpr ⟨hne, ?_⟩
  intro he
  exact NormedSpace.unbounded_univ ℝ (E d) (he ▸ hBounded)

theorem BoundaryFittedMesh.exists_top_cell_of_closure {U : TopologicalSpace.Opens (E d)}
    (M : BoundaryFittedMesh U) {x : E d} (hx : x ∈ closure (U : Set (E d))) :
    ∃ s : simplicialTopCells M.complex, x ∈ simplicialTopCellHull M.complex s := by
  have hcover := finite_complex_space_eq_union_full_faces_of_open_closure
    M.complex M.finite_faces (U : Set (E d)) U.isOpen M.carrier_eq
  rw [← M.carrier_eq, hcover] at hx
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
  exact ⟨⟨s, hs.1, by simpa only [E, finrank_euclideanSpace_fin] using hs.2⟩, hxs⟩

/-- All sufficiently fine backgrounds contain the same closed interior
ball and a whole background simplex strictly inside that ball. -/
theorem AdmissibleRitzBackground.exists_fixed_interior_ball (G : AdmissibleRitzBackground Ω)
    (hd : 0 < d) (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty) :
    ∃ (x : E d) (r : ℝ) (m₀ : ℕ) (hStart : G.start ≤ m₀), 0 < r ∧
      closedBall x r ⊆ (Ω : Set (E d)) ∧
      ∀ m (hm : m₀ ≤ m),
        closedBall x r ⊆ (G.D m : Set (E d)) ∧
        ∃ s : simplicialTopCells (G.mesh m (by omega)).complex,
          simplicialTopCellHull (G.mesh m (by omega)).complex s ⊆ ball x r := by
  obtain ⟨x, hx⟩ := hne
  let δ := infDist x (frontier (Ω : Set (E d))) / 2
  have hxnf : x ∉ frontier (Ω : Set (E d)) :=
    fun h => (Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr Ω.isOpen)) h hx
  have hdpos : 0 < infDist x (frontier (Ω : Set (E d))) :=
    (isClosed_frontier.notMem_iff_infDist_pos (bounded_open_frontier_nonempty hd Ω hΩ ⟨x, hx⟩)).mp hxnf
  have hδ : 0 < δ := half_pos hdpos
  have hOpen : IsOpen (deepInterior (Ω : Set (E d)) δ) :=
    Ω.isOpen.inter (isOpen_lt continuous_const (continuous_infDist_pt _))
  have hxD : x ∈ deepInterior (Ω : Set (E d)) δ := ⟨hx, half_lt_self hdpos⟩
  obtain ⟨r, hr, hBall⟩ := nhds_basis_closedBall.mem_iff.mp (hOpen.mem_nhds hxD)
  have hTgeom : Tendsto (fun m => G.geom * dyadic m ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa using (dyadic_tendsto_zero.pow 2).const_mul G.geom
  have hTdiam : Tendsto (fun m => G.b₀ * dyadic m) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using dyadic_tendsto_zero.const_mul G.b₀
  have hEventually := (hTgeom.eventually (Iio_mem_nhds hδ)).and (hTdiam.eventually (Iio_mem_nhds hr))
  obtain ⟨k, hk⟩ := eventually_atTop.mp hEventually
  let m₀ := max k G.start
  have hm₀ : G.start ≤ m₀ := le_max_right _ _
  refine ⟨x, r, m₀, hm₀, hr, (fun _ hy => (hBall hy).1), ?_⟩
  intro m hm
  have hgm : G.start ≤ m := hm₀.trans hm
  obtain ⟨hGeom, hDiam⟩ := hk m ((le_max_left _ _).trans hm)
  have hBD : closedBall x r ⊆ (G.D m : Set (E d)) := by
    intro y hy
    obtain ⟨hyΩ, hyδ⟩ := hBall hy
    exact G.deep m hgm ⟨hyΩ, hGeom.trans hyδ⟩
  have hxD' : x ∈ (G.D m : Set (E d)) := hBD (mem_closedBall_self hr.le)
  obtain ⟨s, hs⟩ := (G.mesh m hgm).exists_top_cell_of_closure (subset_closure hxD')
  refine ⟨hBD, s, ?_⟩
  intro y hy
  exact (dist_le_diam_of_mem (simplicialTopCellHull_isBounded _ s) hy hs).trans_lt
    ((G.diameter m hgm s).2.trans_lt hDiam)

/-- This equality of physical contact cells includes lower-dimensional contact.
Only the retained cell diameter is used in the local estimate. -/
theorem AdmissibleRitzBackground.final_boundary_geometry (G : AdmissibleRitzBackground Ω)
    (hd : 0 < d) (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hΩne : (Ω : Set (E d)).Nonempty)
    (m : ℕ) (hm : G.start ≤ m) (hDne : (G.D m : Set (E d)).Nonempty)
    (R : BoundaryFittedMesh (G.D m))
    (hContact : topCellBoundaryContactFaces d (G.D m : Set (E d)) R.complex =
      topCellBoundaryContactFaces d (G.D m : Set (E d)) (G.mesh m hm).complex) :
    G.a₀ * dyadic m ≤ R.maxDiameter ∧
      deepInterior (Ω : Set (E d)) ((G.geom / G.a₀ ^ 2) * R.maxDiameter ^ 2) ⊆ G.D m ∧
      hausdorffDist (frontier (G.D m : Set (E d))) (frontier (Ω : Set (E d))) ≤
        (G.geom / G.a₀ ^ 2) * R.maxDiameter ^ 2 ∧
      ∀ s : simplicialTopCells R.complex, ∀ z ∈ simplicialTopCellHull R.complex s ∩ frontier (G.D m : Set (E d)),
        infDist z (frontier (Ω : Set (E d))) ≤
          (G.geom / G.a₀ ^ 2) * diam (simplicialTopCellHull R.complex s) ^ 2 := by
  have hDbound := hΩ.subset (G.inner m hm)
  have hDfront := bounded_open_frontier_nonempty hd (G.D m) hDbound hDne
  have hΩfront := bounded_open_frontier_nonempty hd Ω hΩ hΩne
  have hHausFin : hausdorffEDist (frontier (G.D m : Set (E d))) (frontier (Ω : Set (E d))) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hDfront hΩfront
      (hDbound.closure.subset frontier_subset_closure) (hΩ.closure.subset frontier_subset_closure)
  have hHaus : hausdorffDist (frontier (G.D m : Set (E d))) (frontier (Ω : Set (E d))) ≤
      G.geom * dyadic m ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg G.geom_nonneg (sq_nonneg _)) (G.hausdorff m hm)
  have hlower {s : simplicialTopCells R.complex}
      (hs : (simplicialTopCellHull R.complex s ∩ frontier (G.D m : Set (E d))).Nonempty) :
      G.a₀ * dyadic m ≤ diam (simplicialTopCellHull R.complex s) := by
    have hsR : s.val ∈ topCellBoundaryContactFaces d (G.D m : Set (E d)) R.complex :=
      ⟨⟨s.property.1, hs⟩, s.property.2⟩
    rw [hContact] at hsR
    exact (G.diameter m hm ⟨s.val, hsR.1.1, hsR.2⟩).1
  obtain ⟨x, hx⟩ := hDfront
  obtain ⟨s, hs⟩ := R.exists_top_cell_of_closure (frontier_subset_closure hx)
  have hMax : G.a₀ * dyadic m ≤ R.maxDiameter :=
    (hlower ⟨x, hs, hx⟩).trans ((R.maxDiameter_isGreatest hDne).2 ⟨s, rfl⟩)
  have hconvert (δ : ℝ) (hδ : G.a₀ * dyadic m ≤ δ) :
      G.geom * dyadic m ^ 2 ≤ (G.geom / G.a₀ ^ 2) * δ ^ 2 := by
    have hd : dyadic m ≤ δ / G.a₀ := (le_div_iff₀ G.a₀_pos).mpr (by linarith)
    calc
      _ ≤ G.geom * (δ / G.a₀) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (dyadic_pos m).le hd _) G.geom_nonneg
      _ = _ := by rw [div_pow]; ring
  refine ⟨hMax, ?_, hHaus.trans (hconvert _ hMax), ?_⟩
  · exact fun _ hy => G.deep m hm ⟨hy.1, (hconvert _ hMax).trans_lt hy.2⟩
  · intro u z hz
    exact (infDist_le_hausdorffDist_of_mem hz.2 hHausFin).trans
      (hHaus.trans (hconvert _ (hlower ⟨z, hz⟩)))

end RitzMain.Analysis.Sobolev
