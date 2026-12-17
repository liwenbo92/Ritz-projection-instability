import RitzPk.PresentationSpan
import RitzPk.StationaryNormal

/-!
# Across the artificial seams of a single smooth parameter facet

The actual closed-piece normal is stationary on the whole original
parameter plane. We use the Lipschitz inverse of the original closed
patch to get stationarity on the physical boundary at non-join points.
-/

noncomputable section
set_option autoImplicit false
namespace RitzPk.Presentation
open RitzMain.Analysis.Sobolev Set Metric Filter
open scoped Topology NNReal Classical

variable {N d : ℕ}

open Completion Completion.Geometry RitzMain.Geometry
variable {q g : ℕ} {Ω : TopologicalSpace.Opens (E d)} {B : Data Ω q N}
  {P : BoundaryPresentation Ω q}
namespace Refinement
variable (H : Refinement B P)

variable (W : ClosedOriginalPieceNormals P)

theorem aff_hasFDerivAt (a : E d →ᵃ[ℝ] E N) (x : E d) :
    HasFDerivAt a a.linear.toContinuousLinearMap x := by
  rw [show (a : E d → E N) = fun x => a.linear.toContinuousLinearMap x + a 0 from
    funext (aff_apply a)]
  exact a.linear.toContinuousLinearMap.hasFDerivAt.add_const _

theorem parameter_stationary (hd : 0 < d) (hq : 1 ≤ q) (i : Fin P.count)
    {ξ : E d} (hξ : ξ ∈ refFace P i) :
    HasFDerivWithinAt
      (fun z => inner ℝ (W.normal i ((P.realization.mesh.T (P.cell i)).forward ξ))
        ((B.patch (H.part i).σ (H.part i).mem).map z)) (0 : E N →L[ℝ] ℝ)
        (face (H.part i).σ) ((H.part i).label ξ) := by
  let p := H.part i
  let T := B.patch p.σ p.mem
  let n := W.normal i ((P.realization.mesh.T (P.cell i)).forward ξ)
  let L := (innerSL ℝ n).comp (fderiv ℝ T.map (p.label ξ))
  have hg := (T.regular.contDiffAt (T.isOpen.mem_nhds (T.contains (p.maps hξ)))).differentiableAt
    (by exact_mod_cast (show q ≠ 0 by omega))
  have he : fderiv ℝ (P.extension i).map ξ =
      (fderiv ℝ T.map (p.label ξ)).comp p.label.linear.toContinuousLinearMap := by
    rw [H.chart i]
    exact (hg.hasFDerivAt.comp ξ (aff_hasFDerivAt p.label ξ)).fderiv
  apply MixedJoin.hasFDerivWithinAt_zero_of_annihilates_chords
    ((innerSL ℝ n).hasFDerivAt.comp (p.label ξ) hg.hasFDerivAt)
  apply H.entire_plane hd i L (ξ := ξ)
  intro η hη
  have ht := W.tangent i ξ hξ (η-ξ) (Submodule.subset_span ⟨η,hη,ξ,hξ,rfl⟩)
  rw [he] at ht
  have he' : (H.part i).label η - (H.part i).label ξ = p.label.linear (η - ξ) := by
    simpa only [vsub_eq_sub] using! (p.label.linearMap_vsub η ξ).symm
  rw [he']
  exact ht

end Refinement

namespace Data
variable (B : Data Ω q N)

theorem unique_piece {σ τ : Finset (Fin N)} (hσ : σ ∈ B.facets) (hτ : τ ∈ B.facets)
    {x : E d} (hx : x ∈ B.β '' face σ) (hx' : x ∈ B.β '' face τ)
    (h : x ∉ B.β '' carrier B.skeleton) : σ = τ := by
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨w,hw,he⟩ := hx'
  have heq := B.injective (face_subset hτ hw) (face_subset hσ hz) he
  subst w
  have hsub : σ ⊆ τ := by
    intro j hj
    by_contra hnj
    have hproper : σ.erase j ∈ B.skeleton :=
      (B.mem_skeleton _).mpr ⟨σ,hσ,Finset.erase_ssubset hj⟩
    apply h
    refine ⟨z,face_subset hproper ⟨hz.1,?_,hz.2.2⟩,rfl⟩
    intro i hi
    by_cases he' : i = j
    · exact he' ▸ hw.2.1 j hnj
    · exact hz.2.1 i (fun h' => hi (Finset.mem_erase.mpr ⟨he',h'⟩))
  exact Finset.eq_of_subset_of_card_le hsub (by rw [B.size σ hσ,B.size τ hτ])

theorem piece_near {σ : Finset (Fin N)} (hσ : σ ∈ B.facets)
    {x : E d} (hx : x ∈ B.β '' face σ) (h : x ∉ B.β '' carrier B.skeleton) :
    B.β '' face σ ∈ 𝓝[frontier (Ω : Set (E d))] x := by
  let U := ⋃ τ ∈ B.facets.erase σ, B.β '' face τ
  have hc : IsClosed U := by
    apply (B.facets.erase σ).finite_toSet.isClosed_biUnion
    intro τ hτ
    have hm := (Finset.mem_erase.mp hτ).2
    exact ((face_compact τ).image_of_continuousOn (B.continuous.mono (face_subset hm))).isClosed
  have hxU : x ∈ Uᶜ := by
    intro hu
    obtain ⟨τ,hτ,ht⟩ := mem_iUnion₂.mp hu
    have hh := Finset.mem_erase.mp hτ
    exact hh.1 (B.unique_piece hσ hh.2 hx ht h).symm
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hc.isOpen_compl.mem_nhds hxU)]
    with y hy hyU
  rw [← B.image] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  obtain ⟨τ,hτ,ht⟩ := mem_iUnion₂.mp hz
  by_cases he : τ = σ
  · subst τ
    exact mem_image_of_mem _ ht
  · exact (hyU (mem_iUnion₂.mpr ⟨τ,Finset.mem_erase.mpr ⟨he,hτ⟩,mem_image_of_mem _ ht⟩)).elim

end Data

end RitzPk.Presentation
