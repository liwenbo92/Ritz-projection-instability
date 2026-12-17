import RitzPk.FoldV9Chart
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace RitzPk.FitV9.Tube.Fold
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter MeasureTheory
open RitzMain.Geometry.AffineInterpolation
open Completion Completion.Geometry Completion.Public Completion.Geometry.Prism
open QualitativeFlow.OriginalTiles
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {O Ω : TopologicalSpace.Opens (E d)}

namespace Chart
variable {G : (E d × ℝ) → E d} {S U : Set (E d × ℝ)} (X : Chart G S) (Y : Chart G U)

theorem part {D : Set (E d × ℝ)} (hs : D ⊆ S) :
    ∃ s : Finset (Fin (d+1)), X.A '' (X.T.basis '' (s : Set (Fin (d+1)))) = D := by
  let s := Finset.univ.filter fun i => X.A (X.T.basis i) ∈ D
  refine ⟨s,?_⟩
  rw [image_image]
  ext z
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact (Finset.mem_filter.mp hi).2
  intro hz
  have hk := hs hz
  rw [← X.vertices] at hk
  obtain ⟨i,rfl⟩ := hk
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩,rfl⟩

theorem face_image (s : Finset (Fin (d+1))) :
    X.T.face s = G '' convexHull ℝ (X.A '' (X.T.basis '' (s : Set (Fin (d+1))))) := by
  rw [← AffineMap.image_convexHull,image_image]
  exact Set.image_congr (X.agrees.mono (X.T.ref_sub s))

theorem meet (h : X.T.T.cell ∩ Y.T.T.cell = G '' convexHull ℝ (S ∩ U)) :
    X.T.Meets Y.T := by
  obtain ⟨s,hs⟩ := X.part (inter_subset_left (s := S) (t := U))
  have ha : X.A '' X.T.ref s = convexHull ℝ (S ∩ U) := by
    rw [Tile.ref,AffineMap.image_convexHull,hs]
  have hy {x : (E d × ℝ)} (hx : x ∈ convexHull ℝ (S ∩ U)) : Y.B x ∈ Y.T.T.refCell ∧ Y.A (Y.B x) = x := by
    have h' := convexHull_mono (𝕜 := ℝ) inter_subset_right hx
    rw [← Y.full] at h'
    obtain ⟨z,hz,rfl⟩ := h'
    rw [Y.left z]
    exact ⟨hz,rfl⟩
  obtain ⟨t,ht⟩ := Tile.link_of_projection X.T Y.T s (Y.B.comp X.A) (by
    intro k hk
    have he : X.A (X.T.basis k) ∈ U := (show X.A (X.T.basis k) ∈ S ∩ U by
      rw [← hs]
      exact mem_image_of_mem _ (mem_image_of_mem _ hk)).2
    rw [← Y.vertices] at he
    obtain ⟨j,hj⟩ := he
    refine ⟨j,?_⟩
    change Y.B (X.A (X.T.basis k)) = _
    rw [← hj,Function.comp_apply,Y.left _]) (by
    intro z hz
    obtain ⟨a,b⟩ := hy (ha ▸ mem_image_of_mem X.A hz)
    change Y.T.T.forward (Y.B (X.A z)) = _
    rw [Y.agrees a,X.agrees (X.T.ref_sub s hz),Function.comp_apply,b]
    rfl)
  exact ⟨s,t,by rw [h,X.face_image,hs],ht⟩
end Chart

end RitzPk.FitV9.Tube.Fold
end
