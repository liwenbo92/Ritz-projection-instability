import RitzPk.PresentationSecant

/-!
# The full original skeleton needs no supplied normal field

Use the unit normals of the refined closed pieces only as witnesses.
Stationarity on the entire original smooth patch forces their agreement
away from the original proper faces. New edges have no trace condition.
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

include H in
theorem physical_stationary (hd : 0 < d) (hq : 1 ≤ q)
    (i : Fin P.count) (x : E d) (hx : x ∈ physFace P i)
    (hne : x ∉ B.β '' carrier B.skeleton) :
    HasFDerivWithinAt (fun y => inner ℝ (W.normal i x) y)
      (0 : E d →L[ℝ] ℝ) (frontier (Ω : Set (E d))) x := by
  obtain ⟨M,h1,hM⟩ := B.inverse_bound
  let φ := Function.invFunOn B.β (carrier B.facets)
  have he : LeftInvOn φ B.β (carrier B.facets) := B.injective.leftInvOn_invFunOn
  let p := H.part i
  let T := B.patch p.σ p.mem
  have hsub : face p.σ ⊆ carrier B.facets := face_subset p.mem
  have hlip : LipschitzOnWith M φ (B.β '' face p.σ) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
    rw [he (hsub hy),he (hsub hz)]
    exact hM y (hsub hy) z (hsub hz)
  have hx' := H.physical_subset i hx
  have hnear := B.piece_near p.mem hx' hne
  apply HasFDerivWithinAt.mono_of_mem_nhdsWithin _ hnear
  obtain ⟨ξ,hξ,rfl⟩ := hx
  have hb : φ ((P.realization.mesh.T (P.cell i)).forward ξ) = p.label ξ := by
    rw [p.param hξ,Function.comp_apply,he (hsub (p.maps hξ))]
  refine MixedJoin.hasFDerivWithinAt_zero_of_lipschitz_pullback hx'
    (hlip.continuousOn _ hx') hb ?_ ?_ (H.parameter_stationary W hd hq i hξ)
    (C := (M:ℝ)) ?_ ?_
  · rintro _ ⟨z,hz,rfl⟩
    rwa [he (hsub hz)]
  · rintro _ ⟨z,hz,rfl⟩
    rw [he (hsub hz)]
    exact congrArg (fun y => inner ℝ (W.normal i _) y) (T.agrees hz).symm
  · exact zero_lt_one.trans_le (by exact_mod_cast h1)
  · intro y hy
    rw [← hb]
    simpa only [dist_eq_norm] using! hlip.dist_le_mul y hy _ hx'

include H in
theorem original_outward (hd : 2 ≤ d) (hq : 1 ≤ q) :
    ∃ n : E d → E d, ContinuousOn n (frontier (Ω : Set (E d)) \ B.β '' carrier B.skeleton) ∧
     ∀ x ∈ frontier (Ω : Set (E d)) \ B.β '' carrier B.skeleton, IsOutwardNormal Ω x (n x) := by
  have hc := (carrier_compact B.skeleton).image_of_continuousOn (B.continuous.mono B.skeleton_subset)
  let W := PieceNormal.actualClosedPieceNormals hd hq P
  obtain ⟨n,hn,hv,_⟩ := StationaryNormal.exists_outward hd hq P W _ hc.isClosed
    (H.physical_stationary W (by omega) hq)
  exact ⟨n,hn,hv⟩

end Refinement

namespace Data
variable (B : Data Ω q N)

def ExactSkeleton (g : ℕ) : Prop :=
  ∀ τ ∈ B.skeleton, ∀ j : Fin d, ∃ p ∈ totalDegreeSpace N g, EqOn (fun x => B.β x j) p (face τ)

theorem skeleton_joins (hd : 2 ≤ d) (hq : 1 ≤ q) (he : B.ExactSkeleton g) :
    ∃ J : B.Joins g, J.pieces = B.skeleton := by
  obtain ⟨P,⟨H⟩⟩ := realize hd hq B
  obtain ⟨n,hn,hv⟩ := H.original_outward hd hq
  exact ⟨⟨B.skeleton,Subset.rfl,he,n,hv,hn⟩,rfl⟩

end Data

end RitzPk.Presentation
