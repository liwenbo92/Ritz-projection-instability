import RitzPk.PresentationNormal

/-!
# Closed-facet coverage, including the original edges and vertices

For any given original facet its parameter simplex is the union of the
label images of exactly the assigned reference facets. First cover the
strictly positive coordinates, then use a finite closed union.
-/

noncomputable section
set_option autoImplicit false
namespace RitzPk.Presentation
open RitzMain.Analysis.Sobolev Set Metric Filter
open scoped Topology NNReal Classical

variable {N d : ℕ}

open Completion Completion.Geometry
variable {q : ℕ} {Ω : TopologicalSpace.Opens (E d)} {B : Data Ω q N}
  {P : BoundaryPresentation Ω q}

theorem interior_point {σ : Finset (Fin N)} (h : 0 < σ.card) :
    ∃ z ∈ face σ, ∀ i ∈ σ, 0 < z i := by
  let z : E N := WithLp.toLp 2 (fun i => if i ∈ σ then (σ.card : ℝ)⁻¹ else 0)
  have hc : (σ.card : ℝ) ≠ 0 := by positivity
  refine ⟨z,⟨?_,?_,?_⟩,?_⟩
  · intro i
    change 0 ≤ if i ∈ σ then (σ.card : ℝ)⁻¹ else 0
    split <;> positivity
  · intro i hi
    simp [z,hi]
  · simp [z,hc]
  · intro i hi
    simp only [z,if_pos hi]
    positivity

theorem closed_cover_positive {σ : Finset (Fin N)} (h : 0 < σ.card) {U : Set (E N)}
    (hu : IsClosed U) (hpos : ∀ z ∈ face σ, (∀ i ∈ σ, 0 < z i) → z ∈ U) :
    face σ ⊆ U := by
  obtain ⟨z,hz,hp⟩ := interior_point h
  intro x hx
  let f (r : ℝ) := (1-r) • x + r • z
  have hcont : Continuous f := by unfold f; fun_prop
  have h0 : Tendsto f (𝓝[>] 0) (𝓝 x) := by
    simpa only [show f 0 = x by simp [f]] using (hcont.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply hu.mem_of_tendsto h0
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 from one_pos))]
    with r (hr : 0 < r) (hr' : r < 1)
  have ha := sub_nonneg.mpr hr'.le
  apply hpos _ (face_convex σ hx hz ha hr.le (sub_add_cancel 1 r))
  intro i hi
  change 0 < (1-r)*x i + r*z i
  exact add_pos_of_nonneg_of_pos (mul_nonneg ha (hx.1 i)) (mul_pos hr (hp i hi))

namespace Refinement
variable (H : Refinement B P)

theorem compact_ref (P : BoundaryPresentation Ω q) (i : Fin P.count) :
    IsCompact (refFace P i) :=
  ((P.face i).finite_toSet.image (P.realization.mesh.vertices (P.cell i))).isCompact_convexHull ℝ

theorem cover_parameter (hd : 0 < d) (σ : Finset (Fin N)) (hσ : σ ∈ B.facets) :
    face σ = ⋃ i, ⋃ (_ : (H.part i).σ = σ), (H.part i).label '' refFace P i := by
  apply Subset.antisymm
  · refine closed_cover_positive (by rwa [B.size σ hσ]) ?_ ?_
    · apply isClosed_iUnion_of_finite
      intro i
      apply isClosed_iUnion_of_finite
      intro _
      exact ((compact_ref P i).image (aff_smooth (H.part i).label (n := 1)).continuous).isClosed
    · intro z hz hp
      have hy : B.β z ∈ ⋃ i, physFace P i := by
        change B.β z ∈ ⋃ i, P.realization.mesh.physicalFace (P.cell i) (P.face i)
        rw [P.cover,← B.image]
        exact mem_image_of_mem _ (face_subset hσ hz)
      obtain ⟨i,ξ,hξ,he⟩ := mem_iUnion.mp hy
      let p := H.part i
      have heq : p.label ξ = z := B.injective (face_subset p.mem (p.maps hξ))
        (face_subset hσ hz) ((p.param hξ).symm.trans he)
      have ht : z ∈ face p.σ := heq ▸ p.maps hξ
      have hsub : σ ⊆ p.σ := fun i hi => by_contra fun hn => (hp i hi).ne' (ht.2.1 i hn)
      have hparent : p.σ = σ := (Finset.eq_of_subset_of_card_le hsub
        (by rw [B.size σ hσ,B.size _ p.mem])).symm
      exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hparent,ξ,hξ,heq⟩⟩
  · apply iUnion_subset
    intro i
    apply iUnion_subset
    intro hi
    rw [← hi]
    exact (H.part i).maps.image_subset

theorem cover_physical (hd : 0 < d) (σ : Finset (Fin N)) (hσ : σ ∈ B.facets) :
    B.β '' face σ = ⋃ i, ⋃ (_ : (H.part i).σ = σ), physFace P i := by
  rw [H.cover_parameter hd σ hσ]
  simp_rw [image_iUnion,image_image]
  apply iUnion_congr
  intro i
  apply iUnion_congr
  intro _
  exact image_congr (H.part i).param.symm

end Refinement

end RitzPk.Presentation
