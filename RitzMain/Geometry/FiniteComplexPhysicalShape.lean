import RitzMain.Geometry.PhysicalInradius
import RitzMain.Geometry.SimplexFillingPurity

set_option autoImplicit false
open Set Metric
namespace RitzMain.Geometry
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

def fullFacePhysicalShapeBound (d : ℕ) (K : _root_.Geometry.SimplicialComplex ℝ E)
    (κ : ℝ) : Prop :=
  ∀ s ∈ K.faces, s.card = d + 1 →
    0 < physicalInradius (convexHull ℝ (s : Set E)) ∧
      Metric.diam (convexHull ℝ (s : Set E)) / physicalInradius (convexHull ℝ (s : Set E)) ≤ κ

theorem full_face_physicalInradius_pos {d : ℕ} (b : AffineBasis (Fin (d + 1)) ℝ E)
    (K : _root_.Geometry.SimplicialComplex ℝ E) {s : Finset E}
    (hs : s ∈ K.faces) (hcard : s.card = d + 1) :
    0 < physicalInradius (convexHull ℝ (s : Set E)) := by
  letI : FiniteDimensional ℝ E := b.finiteDimensional
  have hb : d + 1 = Module.finrank ℝ E + 1 := by
    simpa only [Fintype.card_fin] using b.card_eq_finrank_add_one
  have hcs : Fintype.card s = Module.finrank ℝ E + 1 := by
    simpa only [Fintype.card_coe] using hcard.trans hb
  have htop : affineSpan ℝ (s : Set E) = ⊤ := by
    have h := (K.indep hs).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr hcs
    have hrange : range ((↑) : s → E) = (s : Set E) := by ext x; simp
    rw [hrange] at h
    exact h
  obtain ⟨c, hc⟩ := interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr htop
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  exact physicalInradius_pos_of_closedBall (s.finite_toSet.isCompact_convexHull ℝ).isBounded hr hball

theorem exists_finite_complex_full_face_shape_bound {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ E)
    (K : _root_.Geometry.SimplicialComplex ℝ E) (hfinite : K.faces.Finite) :
    ∃ κ : ℝ, 0 < κ ∧ fullFacePhysicalShapeBound d K κ := by
  let f : Finset E → ℝ := fun s =>
    Metric.diam (convexHull ℝ (s : Set E)) / physicalInradius (convexHull ℝ (s : Set E))
  obtain ⟨M, hM⟩ := (hfinite.image f).bddAbove
  refine ⟨|M| + 1, by positivity, ?_⟩
  intro s hs hc
  refine ⟨full_face_physicalInradius_pos b K hs hc, ?_⟩
  exact (hM ⟨s, hs, rfl⟩).trans (by linarith [le_abs_self M])

theorem full_face_physical_diam_pos {d : ℕ} (b : AffineBasis (Fin (d + 1)) ℝ E)
    (K : _root_.Geometry.SimplicialComplex ℝ E) {s : Finset E}
    (hs : s ∈ K.faces) (hcard : s.card = d + 1) :
    0 < Metric.diam (convexHull ℝ (s : Set E)) := by
  have hp := full_face_physicalInradius_pos b K hs hcard
  have hne : (convexHull ℝ (s : Set E)).Nonempty := by
    obtain ⟨x, hx⟩ := K.nonempty_of_mem_faces hs
    exact ⟨x, subset_convexHull ℝ _ hx⟩
  have h := physicalInradius_le_half_diam hne (s.finite_toSet.isCompact_convexHull ℝ).isBounded
  linarith

omit [Nontrivial E] in
theorem fullFacePhysicalShapeBound_mono {d : ℕ}
    {K : _root_.Geometry.SimplicialComplex ℝ E} {κ κ' : ℝ}
    (hK : fullFacePhysicalShapeBound d K κ) (hκ : κ ≤ κ') :
    fullFacePhysicalShapeBound d K κ' := by
  intro s hs hc
  exact ⟨(hK s hs hc).1, (hK s hs hc).2.trans hκ⟩

omit [Nontrivial E] in
theorem fullFacePhysicalShapeBound_of_face_cover (d : ℕ)
    (K D C L : _root_.Geometry.SimplicialComplex ℝ E) (κK κD κC : ℝ)
    (hK : fullFacePhysicalShapeBound d K κK) (hD : fullFacePhysicalShapeBound d D κD)
    (hC : fullFacePhysicalShapeBound d C κC)
    (hcover : ∀ s ∈ L.faces, s ∈ K.faces ∨ s ∈ D.faces ∨ s ∈ C.faces) :
    fullFacePhysicalShapeBound d L (max κK (max κD κC)) := by
  intro s hs hc
  rcases hcover s hs with hsK | hsD | hsC
  · exact ⟨(hK s hsK hc).1, (hK s hsK hc).2.trans (le_max_left _ _)⟩
  · exact ⟨(hD s hsD hc).1, (hD s hsD hc).2.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  · exact ⟨(hC s hsC hc).1, (hC s hsC hc).2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- The bound is chosen from the two fixed finite physical parts and the
fixed core bound before any later core/replacement complexes are introduced. -/
theorem exists_fixed_parts_physical_shape_bound {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ E)
    (K C : _root_.Geometry.SimplicialComplex ℝ E)
    (hKfinite : K.faces.Finite) (hCfinite : C.faces.Finite) (κD : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (D L : _root_.Geometry.SimplicialComplex ℝ E),
      fullFacePhysicalShapeBound d D κD →
      (∀ s ∈ L.faces, s ∈ K.faces ∨ s ∈ D.faces ∨ s ∈ C.faces) →
      fullFacePhysicalShapeBound d L κ := by
  obtain ⟨κK, hκK, hK⟩ := exists_finite_complex_full_face_shape_bound b K hKfinite
  obtain ⟨κC, _hκC, hC⟩ := exists_finite_complex_full_face_shape_bound b C hCfinite
  refine ⟨max κK (max κD κC), hκK.trans_le (le_max_left _ _), ?_⟩
  intro D L hD hcover
  exact fullFacePhysicalShapeBound_of_face_cover d K D C L κK κD κC hK hD hC hcover

end
end RitzMain.Geometry
