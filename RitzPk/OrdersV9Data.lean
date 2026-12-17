import RitzPk.OrdersV9Faces
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace RitzPk.FitV9.Orders
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion Completion.Geometry Completion.Public Presentation
open RitzMain.Geometry.AffineInterpolation FixedChart
open scoped Classical Topology RealInnerProductSpace NNReal ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
variable (M : MappedMesh Ω)

variable (P : BoundaryPresentation Ω 1)
local notation "R" => P.realization.mesh

def Regular := ∀ (m : ℕ) i, Nonempty (RegularCellExtension (P.realization.mesh.T i) m)

variable {N₀ : ℕ}
def Smooth (B : Data Ω 1 N₀) :=
  ∀ s, ∀ h : s ∈ B.facets, ∀ (m : ℕ) t, t ∈ face s → ContDiffAt ℝ m (B.patch s h).map t

theorem smooth_holder {B : Data Ω 1 N₀} (h : Smooth B) : B.HolderBelowOne := by
  intro α ha hb s hs
  exact (Closed.extra (n := 1) ha hb.le (face_compact s) (h s hs 2)).2

theorem diff (h : Regular P) (i : Fin P.count) (m : ℕ) (t : U R) (ht : t ∈ face (tag P i)) :
    ContDiffAt ℝ m (chart P i) t := by
  let a := (h m (P.cell i)).some
  exact (a.regular.contDiffAt (a.neighborhood_open.mem_nhds (a.contains
    (inverse P i ht).1))).comp t (back R _).toContinuousLinearMap.contDiff.contDiffAt

theorem obtain_data (hd : 2 ≤ d) (hb : Bornology.IsBounded (Ω : Set (E d)))
    (hn : (Ω : Set (E d)).Nonempty) (h : Regular P)
    (hc : (∀ i, (P.realization.mesh.T i).forward = id) ∨ ∃ J : P.MixedJoins 1, J.selected = ∅) :
    ∃ n, ∃ B : Data Ω 1 n, Smooth B ∧ Nonempty (B.Joins 1) := by
  have get (s) (hs : s ∈ family P) : ∃ i, s = tag P i := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    exact ⟨i,rfl⟩
  have patches (s) (hs : s ∈ family P) :
      ∃ a : Patch (value P) 1 s, ∀ (m : ℕ) t, t ∈ face s → ContDiffAt ℝ m a.map t := by
    obtain ⟨i,rfl⟩ := get s hs
    let a := (h 1 (P.cell i)).some
    let L := (back R (P.cell i)).toContinuousLinearMap
    refine ⟨⟨chart P i,L ⁻¹' a.neighborhood,a.neighborhood_open.preimage L.continuous,
      fun _ ht => a.contains (inverse P i ht).1,a.regular.comp L.contDiff.contDiffOn
      (fun _ ht => ht),fun _ ht => (agrees P i ht).symm,lower P i⟩,diff P h i⟩
  choose p hp using patches
  let B : Data Ω 1 (N R) := ⟨hb,hn,P.oneSided,family P,by
    intro s hs
    obtain ⟨i,rfl⟩ := get s hs
    rw [tag,labels,Finset.card_image_of_injective _ (unique _ _),P.facet],
    value P,inj P,onto P,p⟩
  refine ⟨_,B,hp,?_⟩
  rcases hc with hi|⟨J,hJ⟩
  · suffices B.ExactSkeleton 1 from ⟨(B.skeleton_joins hd le_rfl this).choose⟩
    intro s hs j
    obtain ⟨u,hu,hs'⟩ := (B.mem_skeleton s).mp hs
    obtain ⟨i,rfl⟩ := get u hu
    let A := (EuclideanSpace.proj (𝕜:=ℝ) j).toLinearMap.comp (back R (P.cell i))
    refine ⟨A.toAffineMap,affineMap_mem_totalDegree_one _,?_⟩
    intro t ht
    change value P t j = _
    rw [agrees P i (face_mono hs'.1 ht),chart,hi]
    rfl
  have he : B.β '' carrier ∅ = J.selected := by simp [hJ,carrier]
  refine ⟨⟨∅,Finset.empty_subset _,by simp,J.normal,?_,?_⟩⟩
  · rw [he]; exact J.normalValid
  rw [he]; exact J.normalContinuous

end RitzPk.FitV9.Orders
end
