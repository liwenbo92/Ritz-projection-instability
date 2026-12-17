import RitzPk.Completion.Core.AffineHierarchy
import RitzMain.Geometry.MacroBoundaryLocality
import RitzMain.Realization.PhysicalHostCappedFilling

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzMain.Geometry.Collar RitzMain.Geometry.OrderedRefinement
open Set Metric Filter
open scoped Topology Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Select one compact support region before the exterior level or source
generation. Every late hierarchy has a whole host inside that same region,
with a quantitative inradius deduced from its actual shape bound. -/
theorem AffineHierarchy.exists_fixed_interior_hosts
    (M : BoundaryFittedMesh Ω) (H : AffineHierarchy Ω M)
    (hne : (Ω : Set (E d)).Nonempty) :
    ∃ (x : E d) (r : ℝ) (start : ℕ), 0 < r ∧
      IsCompact (closedBall x r) ∧ closedBall x r ⊆ (Ω : Set (E d)) ∧
      ∀ m, start ≤ m → ∃ s : simplicialTopCells (H.mesh m).complex,
        simplicialTopCellHull (H.mesh m).complex s ⊆ ball x r ∧
        H.a * dyadic m ≤ Metric.diam (simplicialTopCellHull (H.mesh m).complex s) ∧
        Metric.diam (simplicialTopCellHull (H.mesh m).complex s) ≤ H.b * dyadic m ∧
        (H.a / H.shape) * dyadic m ≤
          physicalInradius (simplicialTopCellHull (H.mesh m).complex s) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hx)
  have hsmall : ∀ᶠ m : ℕ in atTop, H.b * dyadic m < r := by
    have ht : Tendsto (fun m => H.b * dyadic m) atTop (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero] using dyadic_tendsto_zero.const_mul H.b
    exact ht.eventually (Iio_mem_nhds hr)
  obtain ⟨start, hstart⟩ := eventually_atTop.mp hsmall
  refine ⟨x, r, start, hr, isCompact_closedBall x r, hball, ?_⟩
  intro m hm
  obtain ⟨s, hxs⟩ := mem_iUnion.mp
    (simplicialTopCellHull_cover Ω (H.mesh m).complex (H.mesh m).finite_faces
      (H.mesh m).carrier_eq hx)
  refine ⟨s, ?_, (H.diameter m s).1, (H.diameter m s).2, ?_⟩
  · intro y hys
    exact (dist_le_diam_of_mem (simplicialTopCellHull_isBounded _ s) hys hxs).trans_lt
      ((H.diameter m s).2.trans_lt (hstart m hm))
  · rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ H.shape_pos).mpr
    calc
      H.a * dyadic m ≤ Metric.diam (simplicialTopCellHull (H.mesh m).complex s) :=
        (H.diameter m s).1
      _ ≤ H.shape * physicalInradius (simplicialTopCellHull (H.mesh m).complex s) :=
        (div_le_iff₀ (H.shapeBound m s).1).mp (H.shapeBound m s).2
      _ = _ := mul_comm _ _

section Replacement
variable (M : BoundaryFittedMesh Ω) (host : simplicialTopCells M.complex)
  (hhost : simplicialTopCellHull M.complex host ⊆ (Ω : Set (E d)))
  (F : _root_.Geometry.SimplicialComplex ℝ (E d)) (hF : F.faces.Finite)
  (hspace : F.space = convexHull ℝ (range (physicalTopCellBasis M.complex host)))
  (htrace : restrictComplex F
      (frontier (convexHull ℝ (range (physicalTopCellBasis M.complex host)))) =
    simplexBoundaryComplex (physicalTopCellBasis M.complex host))

/-- A literal physical filling replaces one whole interior cell. The
boundary-fitting proof retains every original boundary face, including
lower-dimensional faces on cracks in the actual Ω. -/
def affineReplaceMesh : BoundaryFittedMesh Ω := by
  let b := physicalTopCellBasis M.complex host
  have hbVal : basisCellVertices b = host.val := by
    apply Finset.coe_injective
    rw [coe_basisCellVertices, range_physicalTopCellBasis]
  have hb : basisCellVertices b ∈ M.complex.faces := hbVal.symm ▸ host.property.1
  have hbHull : convexHull ℝ (range b) = simplicialTopCellHull M.complex host := by
    rw [range_physicalTopCellBasis] <;> rfl
  have hbΩ : convexHull ℝ (range b) ⊆ (Ω : Set (E d)) := hbHull.symm ▸ hhost
  let R := replaceMacroComplex M.complex b hb F hspace htrace
  refine {
    complex := R
    finite_faces := replaceMacroComplex_finite_faces _ _ _ _ _ _ M.finite_faces hF
    carrier_eq := (replaceMacroComplex_space _ _ _ _ _ _).trans M.carrier_eq
    interior_fit := ?_
    boundary_fit := ?_ }
  · intro s
    rcases (replaceMacroComplex_mem_faces M.complex b hb F hspace htrace s.val).mp
      s.property.1 with hs | hs
    · exact M.interior_fit ⟨s.val, hs.1, s.property.2⟩
    · exact interior_subset.trans
        ((replaceMacroComplex_filling_face_hull_subset b F hspace hs).trans hbΩ)
  · intro x hx
    obtain ⟨s, hs, hxs, hboundary⟩ := M.boundary_fit x hx
    refine ⟨s, ?_, hxs, hboundary⟩
    exact (replaceMacroComplex_mem_faces_iff_of_boundary_contact M.complex b hb F hspace htrace
      Ω.isOpen hbΩ ⟨x, hxs, hx⟩).mpr hs

/-- Exact face membership exposes both the unchanged background and the
new filling. It is stronger than a statement about their closed carriers. -/
theorem affineReplaceMesh_mem_faces (s : Finset (E d)) :
    s ∈ (affineReplaceMesh M host hhost F hF hspace htrace).complex.faces ↔
      (s ∈ M.complex.faces ∧ s ≠ host.val) ∨ s ∈ F.faces := by
  let b := physicalTopCellBasis M.complex host
  have hbVal : basisCellVertices b = host.val := by
    apply Finset.coe_injective
    rw [coe_basisCellVertices, range_physicalTopCellBasis]
  let hb : basisCellVertices b ∈ M.complex.faces := hbVal.symm ▸ host.property.1
  change s ∈ (replaceMacroComplex M.complex b hb F hspace htrace).faces ↔ _
  simpa only [hbVal] using replaceMacroComplex_mem_faces M.complex b hb F hspace htrace s

/-- The entire actual filling, with all its faces, is retained. -/
theorem affineReplaceMesh_filling_le :
    F ≤ (affineReplaceMesh M host hhost F hF hspace htrace).complex := by
  intro s hs
  exact (affineReplaceMesh_mem_faces M host hhost F hF hspace htrace s).mpr (Or.inr hs)

theorem affineReplaceMesh_retains_old_face (s : Finset (E d))
    (hs : s ∈ M.complex.faces) (hne : s ≠ host.val) :
    s ∈ (affineReplaceMesh M host hhost F hF hspace htrace).complex.faces :=
  (affineReplaceMesh_mem_faces M host hhost F hF hspace htrace s).mpr (Or.inl ⟨hs, hne⟩)

/-- Shape comes from the actual old and new full cells, and remains
uniform whenever those two bounds are uniform. -/
theorem affineReplaceMesh_shape {κold κnew : ℝ}
    (hold : M.ShapeBound κold) (hnew : fullFacePhysicalShapeBound d F κnew) :
    (affineReplaceMesh M host hhost F hF hspace htrace).ShapeBound (max κold κnew) := by
  intro s
  rcases (affineReplaceMesh_mem_faces M host hhost F hF hspace htrace s.val).mp
    s.property.1 with hs | hs
  · obtain ⟨hr, hshape⟩ := hold ⟨s.val, hs.1, s.property.2⟩
    exact ⟨hr, hshape.trans (le_max_left _ _)⟩
  · obtain ⟨hr, hshape⟩ := hnew s.val hs s.property.2
    exact ⟨hr, hshape.trans (le_max_right _ _)⟩

/-- The old minimum is retained separately from the new-cell scale.
Taking only the latter would be invalid for a general supplied background. -/
theorem affineReplaceMesh_extrema
    (hne : (Ω : Set (E d)).Nonempty) (lo hi : ℝ)
    (hdiam : ∀ s ∈ F.faces, s.card = d + 1 →
      lo ≤ Metric.diam (convexHull ℝ (s : Set (E d))) ∧
        Metric.diam (convexHull ℝ (s : Set (E d))) ≤ hi) :
    let R := affineReplaceMesh M host hhost F hF hspace htrace
    R.minDiameter ≤ R.maxDiameter ∧
      min M.minDiameter lo ≤ R.minDiameter ∧ R.maxDiameter ≤ max M.maxDiameter hi := by
  apply BoundaryFittedMesh.diameter_extrema_bounds _ hne
  intro s
  rcases (affineReplaceMesh_mem_faces M host hhost F hF hspace htrace s.val).mp
    s.property.1 with hs | hs
  · let t : simplicialTopCells M.complex := ⟨s.val, hs.1, s.property.2⟩
    exact ⟨(min_le_left _ _).trans ((M.minDiameter_isLeast hne).2 ⟨t, rfl⟩),
      ((M.maxDiameter_isGreatest hne).2 ⟨t, rfl⟩).trans (le_max_left _ _)⟩
  · exact ⟨(min_le_right _ _).trans (hdiam s.val hs s.property.2).1,
      (hdiam s.val hs s.property.2).2.trans (le_max_right _ _)⟩

end Replacement
end RitzPk.Completion
