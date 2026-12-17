import RitzPk.PresentationCoverage
import RitzPk.Completion.Geometry.PieceNormalDomainAgreement

noncomputable section
set_option autoImplicit false
namespace RitzPk.Presentation
open RitzMain.Geometry RitzMain.Analysis.Sobolev Completion Completion.Geometry Set Filter
open scoped Topology Classical

variable {N d q : ℕ} {Ω : TopologicalSpace.Opens (E d)} {B : Data Ω q N}
  {P : BoundaryPresentation Ω q}

/-- Branch values are prescribed only as continuous extensions from the
relative interiors of the original parameter simplices. -/
structure Incident (B : Data Ω q N) where
  pieces : Finset (Finset (Fin N))
  original : pieces ⊆ B.skeleton
  exact : ∀ τ ∈ pieces, ∀ j : Fin d, ∃ p ∈ totalDegreeSpace N q,
    EqOn (fun x => B.β x j) p (face τ)
  branch : Finset (Fin N) → E d → E d
  continuous : ∀ σ ∈ B.facets, ContinuousOn (branch σ) (B.β '' face σ)
  extendsNormal : ∀ σ ∈ B.facets, ∀ z ∈ face σ, (∀ i ∈ σ, 0 < z i) →
    ∀ n, IsOutwardNormal Ω (B.β z) n → branch σ (B.β z) = n
  agree : ∀ σ ∈ B.facets, ∀ τ ∈ B.facets, ∀ x ∈ B.β '' face σ, x ∈ B.β '' face τ →
    x ∉ B.β '' carrier pieces → branch σ x = branch τ x

namespace Refinement
variable (H : Refinement B P)

theorem positive_label (hd : 0 < d) (i : Fin P.count) {x : E N}
    (hx : x ∈ (H.part i).label '' refFace P i) :
    ∃ z ∈ (H.part i).label '' refFace P i, ∀ j ∈ (H.part i).σ, 0 < z j := by
  let p := H.part i
  let U := p.label '' refFace P i
  have hu : U ⊆ face p.σ := p.maps.image_subset
  have hconv : Convex ℝ U := (convex_convexHull ℝ _).affine_image p.label
  obtain ⟨ξ,hξ,rfl⟩ := hx
  obtain ⟨w,hw,hw'⟩ := interior_point (show 0 < p.σ.card by rwa [B.size _ p.mem])
  have one (j : Fin N) (hj : j ∈ p.σ) : ∃ y ∈ U, 0 < y j := by
    by_contra! h
    have hz (z) (h : z ∈ U) (hz : z j ≤ 0) : z j = 0 :=
      le_antisymm hz ((hu h).1 _)
    have he (η) (hη : η ∈ refFace P i) : p.label η j = 0 :=
      hz _ ⟨η,hη,rfl⟩ (h _ ⟨η,hη,rfl⟩)
    let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N => ℝ) j
    have hall := H.entire_plane hd i L (ξ := ξ) (fun η hη => by
      change p.label η j - p.label ξ j = 0
      rw [he _ hη,he _ hξ,sub_self]) w hw
    change w j - p.label ξ j = 0 at hall
    rw [he _ hξ,sub_zero] at hall
    exact (hw' j hj).ne' hall
  suffices ∀ s : Finset (Fin N), s ⊆ p.σ → ∃ z ∈ U, ∀ j ∈ s, 0 < z j from
    this _ (Finset.Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨_,⟨ξ,hξ,rfl⟩,by simp⟩
  | @insert j t _ ih =>
    intro hs
    obtain ⟨v,hv,hv'⟩ := one j (hs (Finset.mem_insert_self _ _))
    obtain ⟨z,hz,hz'⟩ := ih ((Finset.subset_insert _ _).trans hs)
    refine ⟨_,hconv hv hz (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num),?_⟩
    intro l hl
    change 0 < (1/2:ℝ)*v l + (1/2:ℝ)*z l
    rcases Finset.mem_insert.mp hl with rfl|hlt
    · linarith [(hu hz).1 l]
    · linarith [(hu hv).1 l,hz' _ hlt]

theorem positive_off (σ) (hσ : σ ∈ B.facets) (z) (hz : z ∈ face σ)
    (hp : ∀ i ∈ σ, 0 < z i) : B.β z ∉ B.β '' carrier B.skeleton := by
  rintro ⟨w,hw,he⟩
  have heq := B.injective (B.skeleton_subset hw) (face_subset hσ hz) he
  subst w
  obtain ⟨τ,hτ,hz'⟩ := mem_iUnion₂.mp hw
  obtain ⟨υ,hυ,ht⟩ := (B.mem_skeleton τ).mp hτ
  have hsub : σ ⊆ τ := fun j hj => by_contra fun h => (hp j hj).ne' (hz'.2.1 _ h)
  exact (not_lt_of_ge (Finset.card_le_card hsub)) (by
    rw [B.size _ hσ,← B.size _ hυ]
    exact Finset.card_lt_card ht)

end Refinement
end RitzPk.Presentation
