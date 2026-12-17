import RitzPk.Completion.Geometry.HostReferenceCollar
import RitzMain.Geometry.PhysicalSimilarityInradius

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar Set Metric
open scoped Classical Pointwise

variable {d : ℕ} {Q : TopologicalSpace.Opens (E d)}

/-- Both constants are selected from the fixed collar alone, before a
later core or canonical signal/depth is supplied. -/
theorem fixed_collar_minimum_shape (hd : 0<d)
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) (C : PkComplex d) (hC : C.faces.Finite) :
    ∃ a κ : ℝ, 0<a ∧ 0<κ ∧
      (∀ s∈C.faces, s.card=d+1 → a≤diam (convexHull ℝ (s:Set (E d)))) ∧
      fullFacePhysicalShapeBound d C κ := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  letI : Nontrivial (E d) := inferInstance
  obtain ⟨κ,hκ,hshape⟩ := exists_finite_complex_full_face_shape_bound b C hC
  let f : Finset (E d) → ℝ := fun s => 1/diam (convexHull ℝ (s:Set (E d)))
  obtain ⟨M,hM⟩ := (hC.image f).bddAbove
  let L := |M|+1
  have hL : 0<L := by dsimp [L]; positivity
  refine ⟨1/L,κ,one_div_pos.mpr hL,hκ,?_,hshape⟩
  intro s hs hcard
  have hp := full_face_physical_diam_pos b C hs hcard
  have hinv : 1/diam (convexHull ℝ (s:Set (E d)))≤L :=
    (hM ⟨s,hs,rfl⟩).trans (by dsimp [L]; linarith [le_abs_self M])
  apply (div_le_iff₀ hL).mpr
  simpa only [mul_comm] using (div_le_iff₀ hp).mp hinv

/-- Every actual scalar-image core face has the exact scaled diameter
and the original physical shape ratio. -/
theorem scalar_core_face_bounds (R : BoundaryFittedMesh Q)
    (hQne : (Q:Set (E d)).Nonempty) {κ δ : ℝ} (hshape : R.ShapeBound κ) (hδ : 0<δ)
    {s : Finset (E d)} (hs : s∈(scalarBoundaryComplex R.complex δ hδ.ne').faces)
    (hcard : s.card=d+1) :
    δ*R.minDiameter≤diam (convexHull ℝ (s:Set (E d))) ∧
      0<physicalInradius (convexHull ℝ (s:Set (E d))) ∧
      diam (convexHull ℝ (s:Set (E d)))/physicalInradius (convexHull ℝ (s:Set (E d)))≤κ := by
  letI : DecidableEq (E d) := fun a b => Classical.propDecidable (a=b)
  obtain ⟨t,ht,rfl⟩ := (scalarBoundaryComplex_mem_faces R.complex δ hδ.ne' s).mp hs
  have htcard : t.card=d+1 := by
    rwa [Finset.card_image_of_injective _ (scalarBoundaryMap_injective δ hδ.ne')] at hcard
  let t' : simplicialTopCells R.complex := ⟨t,ht,htcard⟩
  have hmin : R.minDiameter≤diam (convexHull ℝ (t:Set (E d))) :=
    (R.minDiameter_isLeast hQne).2 ⟨t',rfl⟩
  have htshape := hshape t'
  have htne : (convexHull ℝ (t:Set (E d))).Nonempty := by
    obtain ⟨x,hx⟩ := R.complex.nonempty_of_mem_faces ht
    exact ⟨x,subset_convexHull ℝ _ hx⟩
  have hHull : convexHull ℝ ((t.image (scalarBoundaryMap δ):Finset (E d)):Set (E d))=
      (fun x:E d => 0+δ • x) '' convexHull ℝ (t:Set (E d)) := by
    rw [convexHull_finset_affineImage]
    change (fun x:E d => δ • x) '' _=(fun x:E d => 0+δ • x) '' _
    simp only [zero_add]
  rw [hHull]
  refine ⟨?_,?_⟩
  · rw [diam_similarity _ 0 δ hδ]
    exact mul_le_mul_of_nonneg_left hmin hδ.le
  · rcases subsingleton_or_nontrivial (E d) with h | h
    · have he : (fun x : E d => 0 + δ • x) = id := funext fun _ => Subsingleton.elim _ _
      rw [he, Set.image_id]; exact htshape
    have hp := physical_shape_ratio_similarity htne
      (t.finite_toSet.isCompact_convexHull ℝ).isBounded htshape.1 (0:E d) δ hδ
    exact ⟨hp.1,hp.2.trans_le htshape.2⟩

/-- Both old-core and fixed-collar terms survive the actual finite
minimum. The full-cell shape is computed on those same actual faces. -/
theorem fitted_reference_minimum_shape (R F : BoundaryFittedMesh Q)
    (hQne : (Q:Set (E d)).Nonempty) (C : PkComplex d) {δ a κR κC : ℝ}
    (hδ : 0<δ) (hRshape : R.ShapeBound κR)
    (hCmin : ∀ s∈C.faces, s.card=d+1 → a≤diam (convexHull ℝ (s:Set (E d))))
    (hCshape : fullFacePhysicalShapeBound d C κC)
    (hfaces : F.complex.faces=(scalarBoundaryComplex R.complex δ hδ.ne').faces∪C.faces) :
    min (δ*R.minDiameter) a≤F.minDiameter ∧ F.ShapeBound (max κR κC) := by
  have hmin : ∀ s : simplicialTopCells F.complex,
      min (δ*R.minDiameter) a≤diam (simplicialTopCellHull F.complex s) := by
    intro s
    have hs := s.property.1
    rw [hfaces] at hs
    rcases hs with hs | hs
    · exact (min_le_left _ _).trans
        (scalar_core_face_bounds R hQne hRshape hδ hs s.property.2).1
    · exact (min_le_right _ _).trans (hCmin s.val hs s.property.2)
  constructor
  · obtain ⟨s,hs⟩ := (F.minDiameter_isLeast hQne).1
    exact hs ▸ hmin s
  · intro s
    have hs := s.property.1
    rw [hfaces] at hs
    rcases hs with hs | hs
    · have hb := (scalar_core_face_bounds R hQne hRshape hδ hs s.property.2).2
      exact ⟨hb.1,hb.2.trans (le_max_left _ _)⟩
    · have hb := hCshape s.val hs s.property.2
      exact ⟨hb.1,hb.2.trans (le_max_right _ _)⟩

/-- The collar's fixed positive minimum is paid at the original h³/s
scale. No lower bound on h or upper bound on the returned signal is
inserted. Constants are fixed from δ, the signed constant, collar and s₀. -/
theorem padding_minimum_calibration {δ a c s₀ h s : ℝ}
    (hδ : 0<δ) (ha : 0<a) (hc : 0<c) (hs₀ : 0<s₀)
    (hh : 0<h) (hh1 : h≤1) (hs : s₀≤s) :
    min (δ*c) (a*s₀)*h^3/s≤min (δ*(c*h^3/s)) a := by
  have hspos : 0<s := hs₀.trans_le hs
  have hmc : 0≤min (δ*c) (a*s₀) := le_min (by positivity) (by positivity)
  have hh3 : h^3≤1 := pow_le_one₀ hh.le hh1
  apply le_min
  · have hmul := mul_le_mul_of_nonneg_right (min_le_left (δ*c) (a*s₀)) (pow_nonneg hh.le 3)
    have hdiv := div_le_div_of_nonneg_right hmul hspos.le
    convert hdiv using 1 <;> ring
  · apply (div_le_iff₀ hspos).mpr
    have hh' := mul_le_mul_of_nonneg_left hh3 hmc
    have hs' := (min_le_right (δ*c) (a*s₀)).trans
      (mul_le_mul_of_nonneg_left hs ha.le)
    rw [mul_one] at hh'; exact hh'.trans hs'

end RitzPk.Completion.Geometry.Host
