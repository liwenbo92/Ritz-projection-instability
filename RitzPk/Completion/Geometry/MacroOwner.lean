import RitzPk.Completion.Geometry.HeightApproximationData
import RitzPk.Completion.Geometry.FixedChartTopology
import RitzMain.Geometry.RelativeSupportingFaces
import RitzMain.Geometry.FrustumFaceIncidence

/-!
# One original boundary face for the entire fine reference face

Take one relative interior point. If its boundary owner differs from
the designated parent, the common exposed face contains the image
of the whole fine face. The original compatible affine transition
then gives coordinates in the actual boundary owner. Repeat the
exposed-face argument there. No regularity across seams is used.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.MacroFace
open RitzMain.Analysis.Sobolev RitzMain.Geometry.Collar Set

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

/-- A relative interior maximizer of the pulled-back exposing
functional forces equality on the entire source. -/
theorem maps_to_exposed {P T F : Set (E d)} {u : E d}
    (hu : u ∈ intrinsicInterior ℝ P) {A : E d →ᵃ[ℝ] E d}
    (hA : MapsTo A P T) (hF : IsExposed ℝ T F) (hau : A u ∈ F) :
    MapsTo A P F := by
  obtain ⟨l,hl,hmax⟩ := exposing_functional_level_at hF hau
  let L : E d →L[ℝ] ℝ := l.comp A.linear.toContinuousLinearMap
  have he (x : E d) : L x = l (A x) - l (A 0) := by
    have hm : A.linear x = A x - A 0 := by
      simpa only [vsub_eq_sub,sub_zero] using A.linearMap_vsub x (0 : E d)
    change l (A.linear x) = _
    rw [hm,map_sub]
  have hb (x : E d) (hx : x ∈ P) : L x ≤ L u := by
    rw [he,he]
    linarith [hmax _ (hA hx)]
  have hfull : {x ∈ P | L x = L u} = P := by
    by_contra hproper
    exact proper_exposed_not_mem_intrinsicInterior (isExposed_level_of_le P L _ hb)
      hproper (show u ∈ {x ∈ P | L x = L u} from ⟨intrinsicInterior_subset hu,rfl⟩) hu
  intro x hx
  have hx' : x ∈ {x ∈ P | L x = L u} := by rwa [hfull]
  rw [hl]
  refine ⟨hA hx,?_⟩
  have heq : L x = L u := hx'.2
  rw [he,he] at heq
  linarith

/-- Membership in the actual physical face at one point suffices. -/
theorem maps_to_reference (M : MappedMesh D) (i : Fin M.n)
    (s : Finset (Fin (d+1))) {P : Set (E d)} {u : E d}
    (hu : u ∈ intrinsicInterior ℝ P) {A : E d →ᵃ[ℝ] E d}
    (hA : MapsTo A P (M.T i).refCell)
    (hp : (M.T i).forward (A u) ∈ M.physicalFace i s) :
    MapsTo A P (M.referenceFace i s) := by
  have hF : IsExposed ℝ (M.T i).refCell (M.referenceFace i s) := by
    rw [← FixedChart.referenceBasis_hull M i]
    exact simplex_vertex_face_isExposed (FixedChart.referenceBasis M i) (s : Set (Fin (d+1)))
  apply maps_to_exposed hu hA hF
  obtain ⟨v,hv,he⟩ := hp
  have hvu := FixedChart.forward_injOn M i (FixedChart.referenceFace_subset M i s hv)
    (hA (intrinsicInterior_subset hu)) he
  exact hvu ▸ hv

/-- Transport into any original cell incident to the image of a
relative interior point. No ambient inverse of the transition is needed. -/
theorem switch_parent (R : FixedRealization D) (i j : Fin R.mesh.n)
    {P : Set (E d)} {u : E d} (hu : u ∈ intrinsicInterior ℝ P)
    {A : E d →ᵃ[ℝ] E d} (hA : MapsTo A P (R.mesh.T i).refCell)
    (hj : (R.mesh.T i).forward (A u) ∈ (R.mesh.T j).cell) :
    ∃ B : E d →ᵃ[ℝ] E d, MapsTo B P (R.mesh.T j).refCell ∧
      EqOn ((R.mesh.T j).forward ∘ B) ((R.mesh.T i).forward ∘ A) P := by
  by_cases hij : i = j
  · subst j
    exact ⟨A,hA,fun _ _ => rfl⟩
  obtain ⟨s,t,hs,ht⟩ := R.faceToFace i j hij
  obtain ⟨U,hU,he⟩ := R.compatible i j hij s t hs.symm ht.symm
  have hp : (R.mesh.T i).forward (A u) ∈ R.mesh.physicalFace i s := by
    rw [← hs]
    exact ⟨(R.mesh.T i).mapsForward (hA (intrinsicInterior_subset hu)),hj⟩
  have hface := maps_to_reference R.mesh i s hu hA hp
  refine ⟨U.comp A,?_,?_⟩
  · intro x hx
    exact FixedChart.referenceFace_subset R.mesh j t (hU.mapsTo (hface hx))
  · intro x hx
    exact he (hface hx)

end RitzPk.Completion.Geometry.MacroFace

namespace RitzPk.Completion.Geometry.SurfaceP1Hierarchy
open RitzMain.Analysis.Sobolev Set

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

/-- The owner need not be the designated volume parent.
This also works for lower-dimensional nonempty fine faces. -/
theorem macro_owner (Q : SurfaceP1Hierarchy D) (m : ℕ)
    (i : Fin (Q.mesh m).n) (s : Finset (Fin (d+1)))
    (hf : (Q.mesh m).physicalFace i s ⊆ frontier (D : Set (E d)))
    (hne : ((Q.mesh m).referenceFace i s).Nonempty) :
    ∃ j t, Q.initial.mesh.physicalFace j t ⊆ frontier (D : Set (E d)) ∧
      ∃ A : E d →ᵃ[ℝ] E d, MapsTo A ((Q.mesh m).referenceFace i s)
        (Q.initial.mesh.referenceFace j t) ∧
        EqOn ((Q.initial.mesh.T j).forward ∘ A) ((Q.mesh m).T i).forward
          ((Q.mesh m).referenceFace i s) := by
  let R := Q.initial.toFixedRealization
  let S := Q.unchanged m
  let N := Q.mesh m
  let P := N.referenceFace i s
  have hcv : Convex ℝ P := convex_convexHull ℝ _
  obtain ⟨u,hu⟩ := (intrinsicInterior_nonempty hcv).mpr hne
  have huP : u ∈ P := intrinsicInterior_subset hu
  have hsub : P ⊆ (N.T i).refCell := FixedChart.referenceFace_subset N i s
  have hfront : (N.T i).forward u ∈ frontier (D : Set (E d)) := hf ⟨u,huP,rfl⟩
  obtain ⟨j,t,hjt,hfrontier⟩ := R.boundaryFitted _ hfront
  have hA : MapsTo (S.reference i) P (R.mesh.T (S.parent i)).refCell :=
    fun _ hx => S.referenceInto i (hsub hx)
  have hj : (R.mesh.T (S.parent i)).forward (S.reference i u) ∈ (R.mesh.T j).cell := by
    have he : (N.T i).forward u = (R.mesh.T (S.parent i)).forward (S.reference i u) :=
      S.forwardIdentity i (hsub huP)
    rw [← he]
    obtain ⟨v,hv,hvu⟩ := hjt
    rw [← hvu]
    exact (R.mesh.T j).mapsForward (FixedChart.referenceFace_subset R.mesh j t hv)
  obtain ⟨B,hB,he⟩ := MacroFace.switch_parent R (S.parent i) j hu hA hj
  have hid : EqOn ((R.mesh.T j).forward ∘ B) (N.T i).forward P := by
    intro x hx
    exact (he hx).trans (S.forwardIdentity i (hsub hx)).symm
  refine ⟨j,t,hfrontier,B,MacroFace.maps_to_reference R.mesh j t hu hB ?_,hid⟩
  have heq : (R.mesh.T j).forward (B u) = (N.T i).forward u := hid huP
  rw [heq]
  exact hjt

end RitzPk.Completion.Geometry.SurfaceP1Hierarchy
