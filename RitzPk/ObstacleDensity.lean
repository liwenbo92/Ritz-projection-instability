import RitzPk.ObstacleFacet
import RitzPk.Completion.Geometry.SurfaceLipCharts
import Mathlib.Analysis.Convex.Intrinsic

/-! A null set for the ambient Hausdorff measure cannot remove a relative
neighborhood from a full boundary facet. This applies even at vertices. -/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Obstacle
open Set Metric RitzMain.Analysis.Sobolev RitzMain.Geometry ResolvedDomain
open scoped Classical Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

open MeasureTheory

private theorem dense_of_model {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {U : Set V} {F : V → E d} (hF : Isometry F) {x : V}
    (hmem : x ∈ closure (interior U)) {B : Set (E d)}
    (hB : Measure.hausdorffMeasure (Module.finrank ℝ V : ℝ) B = 0) :
    F x ∈ closure ((F '' interior U) \ B) := by
  apply Metric.mem_closure_iff.mpr
  intro r hr
  obtain ⟨z,hz,hzr⟩ := Metric.mem_closure_iff.mp hmem r hr
  let W := interior U ∩ ball x r
  have hzW : z ∈ W := ⟨hz,show dist z x < r by rwa [dist_comm]⟩
  have hn : ¬F '' W ⊆ B := by
    intro h
    let m : ℝ := Module.finrank ℝ V
    have h0 : Measure.hausdorffMeasure m (F '' W) = 0 := measure_mono_null h hB
    rw [hF.hausdorffMeasure_image (Or.inl (by dsimp [m];positivity))] at h0
    have hp := (isOpen_interior.inter isOpen_ball : IsOpen W).measure_pos
      (Measure.hausdorffMeasure (Module.finrank ℝ V : ℝ)) ⟨z,hzW⟩
    exact hp.ne' h0
  obtain ⟨_,⟨v,hv,rfl⟩,hvb⟩ := Set.not_subset.mp hn
  exact ⟨F v,⟨⟨v,hv.1,rfl⟩,hvb⟩,by rw [hF.dist_eq,dist_comm]; exact hv.2⟩

theorem dense_intrinsic_sdiff {S : Set (E d)} (hs : Convex ℝ S)
    {B : Set (E d)}
    (hB : Measure.hausdorffMeasure (Module.finrank ℝ (affineSpan ℝ S).direction : ℝ) B = 0)
    {x : E d} (hx : x ∈ S) :
    x ∈ closure (intrinsicInterior ℝ S \ B) := by
  let A := affineSpan ℝ S
  let x' : A := ⟨x,subset_affineSpan ℝ _ hx⟩
  letI : Nonempty A := ⟨x'⟩
  let e : A.direction ≃ᵃⁱ[ℝ] A := (AffineIsometryEquiv.constVSub ℝ x').symm
  let F : A.direction → E d := fun v => (e v).val
  have hF : Isometry F := isometry_subtype_coe.comp e.isometry
  let U := F ⁻¹' S
  have hi : interior U = e ⁻¹' interior (Subtype.val ⁻¹' S : Set A) :=
    e.toHomeomorph.preimage_interior (Subtype.val ⁻¹' S : Set A) |>.symm
  have hne : (interior U).Nonempty := by
    rw [hi]
    obtain ⟨_,z,hz,_⟩ := (intrinsicInterior_nonempty hs).mpr ⟨x,hx⟩
    exact ⟨e.symm z,show e (e.symm z) ∈ _ by rwa [e.apply_symm_apply]⟩
  have hc : Convex ℝ U := hs.affine_preimage
    (A.subtype.comp e.toAffineEquiv.toAffineMap)
  have hmem : e.symm x' ∈ closure (interior U) := by
    rw [hc.closure_interior_eq_closure_of_nonempty_interior hne]
    apply subset_closure
    change (e (e.symm x') : E d) ∈ S
    rw [e.apply_symm_apply]; exact hx
  have h := dense_of_model hF hmem hB
  have hh : F (e.symm x') = x := by unfold F;rw [e.apply_symm_apply]
  rw [hh] at h
  apply closure_mono _ h
  rintro y ⟨⟨u,hu,rfl⟩,hb⟩
  rw [hi] at hu
  exact ⟨⟨e u,hu,rfl⟩,hb⟩

theorem dense_facet (M : BoundaryFittedMesh D) {f : Finset (E d)}
    (hf : f ∈ M.complex.faces) (hc : f.card = d)
    {B : Set (E d)} (hB : Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ) B = 0) :
    convexHull ℝ (f : Set (E d)) ⊆
      closure (intrinsicInterior ℝ (convexHull ℝ (f : Set (E d))) \ B) := by
  have hp := Finset.card_pos.mpr (M.complex.nonempty_of_mem_faces hf)
  have hr := (M.complex.indep hf).finrank_vectorSpan
    (show Fintype.card f = d-1+1 by rw [Fintype.card_coe];omega)
  have he : range (fun y : f => (y : E d)) = (f : Set (E d)) := by ext;simp
  rw [he] at hr
  intro x hx
  apply dense_intrinsic_sdiff (convex_convexHull _ _) _ hx
  rw [affineSpan_convexHull,direction_affineSpan,hr]
  exact hB

end RitzPk.Obstacle
