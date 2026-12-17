import RitzPk.FitV8WeakNormals
noncomputable section
set_option autoImplicit false
namespace RitzPk.Presentation
open RitzMain.Geometry RitzMain.Analysis.Sobolev Completion Completion.Geometry Set Filter
open scoped Topology Classical

variable {N d q : ℕ} {Ω : TopologicalSpace.Opens (E d)} {B : Data Ω q N}
  {P : BoundaryPresentation Ω q}

structure IncidentAt (B : Data Ω q N) (g : ℕ) where
  pieces : Finset (Finset (Fin N))
  original : pieces ⊆ B.skeleton
  exact : ∀ τ ∈ pieces, ∀ j : Fin d, ∃ p ∈ totalDegreeSpace N g,
    EqOn (fun x => B.β x j) p (face τ)
  branch : Finset (Fin N) → E d → E d
  continuous : ∀ σ ∈ B.facets, ContinuousOn (branch σ) (B.β '' face σ)
  extendsNormal : ∀ σ ∈ B.facets, ∀ z ∈ face σ, (∀ i ∈ σ, 0 < z i) →
    ∀ n, IsOutwardNormal Ω (B.β z) n → branch σ (B.β z) = n
  agree : ∀ σ ∈ B.facets, ∀ τ ∈ B.facets, ∀ x ∈ B.β '' face σ, x ∈ B.β '' face τ →
    x ∉ B.β '' carrier pieces → branch σ x = branch τ x

variable {g : ℕ}
namespace Refinement
variable (H : Refinement B P)

theorem branch_at (hd : 2 ≤ d) (hq : 1 ≤ q) (J : IncidentAt B g) (i : Fin P.count)
    {x : E d} (hx : x ∈ physFace P i) :
    PieceNormal.closedPieceNormal P i x = J.branch (H.part i).σ x := by
  let p := H.part i
  let U := p.label '' refFace P i
  have hu : U ⊆ face p.σ := p.maps.image_subset
  have hconv : Convex ℝ U := (convex_convexHull ℝ _).affine_image p.label
  obtain ⟨ξ,hξ,rfl⟩ := hx
  rw [p.param hξ,Function.comp_apply]
  let u := p.label ξ
  have huu : u ∈ U := ⟨ξ,hξ,rfl⟩
  have hphys : MapsTo B.β U (physFace P i) := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨y,hy,p.param hy⟩
  obtain ⟨w,hw,hp⟩ := H.positive_label (by omega) i huu
  let f (r : ℝ) := (1-r) • u + r • w
  have hcont : Continuous f := by unfold f; fun_prop
  have h0 : Tendsto f (𝓝[>] 0) (𝓝 u) := by
    simpa only [show f 0 = u by simp [f]] using
      (hcont.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), f r ∈ U ∧ ∀ j ∈ p.σ, 0 < f r j := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)]
      with r (hr : 0 < r) (hr' : r < 1)
    have ha := sub_nonneg.mpr hr'.le
    refine ⟨hconv huu hw ha hr.le (sub_add_cancel 1 r),?_⟩
    intro j hj
    change 0 < (1-r)*u j + r*w j
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha ((hu huu).1 j)) (mul_pos hr (hp j hj))
  have hf : Tendsto f (𝓝[>] 0) (𝓝[U] u) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0,he.mono (fun _ h => h.1)⟩
  have hβ := B.continuous.mono (hu.trans (face_subset p.mem))
  have h₁ := (PieceNormal.closedPieceNormal_continuous (by omega) P i).comp hβ hphys
  have h₂ := (J.continuous _ p.mem).comp hβ (fun y hy => mem_image_of_mem _ (hu hy))
  apply tendsto_nhds_unique_of_eventuallyEq ((h₁ u huu).tendsto.comp hf)
    ((h₂ u huu).tendsto.comp hf)
  obtain ⟨n,_,hn⟩ := H.original_outward hd hq
  filter_upwards [he] with r hr
  have hv := hn (B.β (f r)) ⟨B.image.subset (mem_image_of_mem _ (face_subset p.mem (hu hr.1))),
    positive_off _ p.mem _ (hu hr.1) hr.2⟩
  exact (PieceNormal.closedPieceNormal_eq_of_isOutwardNormal P i (hphys hr.1) hv).trans
    (J.extendsNormal _ p.mem _ (hu hr.1) hr.2 _ hv).symm

include H in
theorem actual_at (hd : 2 ≤ d) (hq : 1 ≤ q) (J : IncidentAt B g) :
    ∃ D : B.Joins g, D.pieces = J.pieces := by
  let W := PieceNormal.actualClosedPieceNormals hd hq P
  have hsub : carrier J.pieces ⊆ carrier B.facets :=
    (iUnion₂_subset fun _ h => face_subset (J.original h)).trans B.skeleton_subset
  have hc := (carrier_compact J.pieces).image_of_continuousOn (B.continuous.mono hsub)
  obtain ⟨D,hs,_⟩ := StationaryNormal.data_of_agreement P W _ hc.isClosed (by
    intro i j x hi hj hx
    exact (H.branch_at hd hq J i hi).trans
      ((J.agree _ (H.part i).mem _ (H.part j).mem _ (H.physical_subset i hi)
        (H.physical_subset j hj) hx).trans (H.branch_at hd hq J j hj).symm))
  refine ⟨⟨J.pieces,J.original,J.exact,D.normal,?_,?_⟩,rfl⟩
  · rw [← hs]
    exact D.normalValid hd hq
  · rw [← hs]
    exact D.normalContinuous

end Refinement

theorem realize_at (hd : 2 ≤ d) (hq : 1 ≤ q) (B : Data Ω q N)
    (J : IncidentAt B g) :
    ∃ P : BoundaryPresentation Ω q, Nonempty (Refinement B P) ∧
      ∃ H : P.MixedJoins g, H.selected = B.β '' carrier J.pieces := by
  obtain ⟨P,⟨F⟩⟩ := realize hd hq B
  obtain ⟨D,he⟩ := F.actual_at hd hq J
  obtain ⟨H,hH⟩ := F.joins g D
  exact ⟨P,⟨F⟩,H,he ▸ hH⟩

end RitzPk.Presentation
