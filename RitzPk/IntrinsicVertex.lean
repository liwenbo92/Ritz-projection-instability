import RitzPk.IntrinsicFacet

/-!
# Interior physical vertices are intrinsic to a face-to-face partition
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.IntrinsicApproximation
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation Set Metric MeasureTheory Filter
open Public CompatibleNodal Geometry.ExceptionalClusters
open scoped Classical BigOperators NNReal ENNReal Distributions Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

open RitzMain.Geometry.OrderedRefinement
open Geometry.FixedChart (forward_injOn physicalFace_univ)

theorem physical_coord_zero (M : MappedMesh Ω) (i : Fin M.n)
    (s : Finset (Fin (d+1))) {x : E d} (hx : x ∈ M.physicalFace i s)
    {j : Fin (d+1)} (hj : j ∉ s) : (referenceBasis M i).coord j ((M.T i).inverse x) = 0 := by
  obtain ⟨z,hz,rfl⟩ := hx
  rw [(M.T i).leftInverse (referenceFace_subset M i s hz)]
  exact coord_eq_zero_on_vertex_face (referenceBasis M i) (s : Set (Fin (d+1))) hz hj

/-- Any common point of the closed star has zero coordinate at b,
because some other cell abuts the facet opposite b. -/
theorem star_coord (R : Frame Ω) (i : Fin R.mesh.n) (a : Fin (d+1))
    (ha : physicalVertex R.mesh i a ∈ (Ω : Set (E d))) {y : E d}
    (hy : ∀ j, physicalVertex R.mesh i a ∈ (R.mesh.T j).cell → y ∈ (R.mesh.T j).cell)
    (b : Fin (d+1)) (hab : b ≠ a) :
    (referenceBasis R.mesh i).coord b ((R.mesh.T i).inverse y) = 0 := by
  obtain ⟨z,hz,hnot,hΩ,hpos⟩ := exists_facet R i a b hab ha
  have hni : (R.mesh.T i).forward z ∉ interior (R.mesh.T i).cell := by
    intro h
    apply hnot
    simpa only [(R.mesh.T i).leftInverse hz] using
      inverse_interior R.dim _ (R.chartBiLipschitz i) h
  obtain ⟨l,hil,hl⟩ := another_cell R.mesh i hΩ hni
  obtain ⟨s,t,hs,_⟩ := R.faceToFace i l hil
  have hz' : (R.mesh.T i).forward z ∈ R.mesh.physicalFace i s := by
    rw [← hs]
    exact ⟨(R.mesh.T i).mapsForward hz,hl⟩
  have hh (j) (hj : j ≠ b) : j ∈ s := by
    by_contra hn
    have he := physical_coord_zero R.mesh i s hz' hn
    rw [(R.mesh.T i).leftInverse hz] at he
    exact (hpos j hj).ne' he
  have ha' : physicalVertex R.mesh i a ∈ (R.mesh.T l).cell := by
    have hv : physicalVertex R.mesh i a ∈ R.mesh.physicalFace i s :=
      ⟨_,subset_convexHull ℝ _ (mem_image_of_mem _ (hh a hab.symm)),rfl⟩
    rw [← hs] at hv
    exact hv.2
  have hys : y ∈ R.mesh.physicalFace i s := by
    rw [← hs]
    exact ⟨hy i (physicalVertex_mem R.mesh i a),hy l ha'⟩
  apply physical_coord_zero R.mesh i s hys
  intro hb
  have hu : s = Finset.univ :=
    Finset.eq_univ_of_forall fun j => if hj : j = b then hj.symm ▸ hb else hh j hj
  have he : (R.mesh.T i).cell ∩ (R.mesh.T l).cell = (R.mesh.T i).cell := by
    rw [hs,hu,physicalFace_univ]
  have hp := (isOpen_interior.measure_pos volume (R.mesh.interiorsNonempty i)).trans_le
    (measure_mono interior_subset)
  exact hp.ne' (by rw [← he]; exact R.mesh.aeDisjoint hil)

theorem star_unique (R : Frame Ω) (i : Fin R.mesh.n) (a : Fin (d+1))
    (ha : physicalVertex R.mesh i a ∈ (Ω : Set (E d))) {y : E d}
    (hy : ∀ j, physicalVertex R.mesh i a ∈ (R.mesh.T j).cell → y ∈ (R.mesh.T j).cell) :
    physicalVertex R.mesh i a = y := by
  let A := referenceBasis R.mesh i
  let z := (R.mesh.T i).inverse y
  have h0 (b) (h : b ≠ a) : A.coord b z = 0 := star_coord R i a ha hy b h
  have h1 := A.sum_coord_apply_eq_one z
  rw [Finset.sum_eq_single a (fun b _ h => h0 b h) (by simp)] at h1
  have he : A a = z := by
    apply A.ext_elem
    intro b
    by_cases h : b = a
    · subst b
      exact (A.coord_apply_eq a).trans h1.symm
    · exact (A.coord_apply_ne h).trans (h0 b h).symm
  exact (congrArg (R.mesh.T i).forward he).trans
    ((R.mesh.T i).rightInverse (hy i (physicalVertex_mem R.mesh i a)))

/-- No assumption on boundary vertices is needed. -/
theorem vertex_alignment (R : Frame Ω) (i : Fin R.mesh.n) (a : Fin (d+1))
    (ha : physicalVertex R.mesh i a ∈ (Ω : Set (E d)))
    (j : Fin R.mesh.n) (hj : physicalVertex R.mesh i a ∈ (R.mesh.T j).cell) :
    ∃ b, physicalVertex R.mesh i a = physicalVertex R.mesh j b := by
  let x := physicalVertex R.mesh i a
  let A := referenceBasis R.mesh j
  let z := (R.mesh.T j).inverse x
  have hp : ∃ b, A.coord b z ≠ 0 := by
    by_contra! hn
    have h := A.sum_coord_apply_eq_one z
    simp [hn] at h
  obtain ⟨b,hb⟩ := hp
  refine ⟨b,star_unique R i a ha ?_⟩
  intro l hl
  by_cases h : j = l
  · subst l
    exact physicalVertex_mem _ _ _
  obtain ⟨s,t,hs,_⟩ := R.faceToFace j l h
  have hx : x ∈ R.mesh.physicalFace j s := by rw [← hs]; exact ⟨hj,hl⟩
  have hbs : b ∈ s := by
    by_contra hn
    exact hb (physical_coord_zero R.mesh j s hx hn)
  have hv : physicalVertex R.mesh j b ∈ R.mesh.physicalFace j s :=
    ⟨_,subset_convexHull ℝ _ (mem_image_of_mem _ hbs),rfl⟩
  rw [← hs] at hv
  exact hv.2

end RitzPk.Completion.IntrinsicApproximation
