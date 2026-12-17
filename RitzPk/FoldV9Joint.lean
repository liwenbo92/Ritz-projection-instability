import RitzPk.FoldV9Layer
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

namespace Layer
variable {M : BoundaryFittedMesh O} {m : ℕ} (L : Layer Ω O M m)

theorem bed_bed (s t : (simplicialTopCells M.complex)) :
    L.G '' convexHull ℝ (L.bed s) ∩ L.G '' convexHull ℝ (L.bed t) =
      L.G '' convexHull ℝ (L.bed s ∩ L.bed t) := by
  unfold bed
  rw [L.image,L.image,← image_inter L.inj_base,L.image]
  exact M.complex.convexHull_inter_convexHull s.property.1 t.property.1

theorem joint (U : Steps.Tile M m) (s : (simplicialTopCells M.complex)) :
    L.G '' convexHull ℝ (U.nodes L.r) ∩ L.G '' convexHull ℝ (L.bed s) =
      L.G '' convexHull ℝ (U.nodes L.r ∩ L.bed s) := by
  apply Subset.antisymm
  · rw [L.stair_cell,bed,L.image,L.meet U _ s.property.1]
    let a := if U.row.val = 0 then Steps.level U.pivot 0 else ∅
    rw [← L.image (a ∩ (s.val : Set (E d)))]
    apply image_mono
    apply convexHull_mono
    rintro _ ⟨x,⟨hx,ht⟩,rfl⟩
    refine ⟨?_,mem_image_of_mem L.base ht⟩
    unfold a at hx
    split at hx
    · rename_i hi
      refine ⟨(x,0),hx,?_⟩
      change (x,((U.row.val:ℝ)+0)*(L.r*dyadic m)-L.r) = (x,-L.r)
      simp [hi]
    contradiction
  exact subset_inter (image_mono (convexHull_mono inter_subset_left))
    (image_mono (convexHull_mono inter_subset_right))

theorem stair_stair (U V : Steps.Tile M m) :
    L.G '' convexHull ℝ (U.nodes L.r) ∩ L.G '' convexHull ℝ (V.nodes L.r) =
      L.G '' convexHull ℝ (U.nodes L.r ∩ V.nodes L.r) := by
  have hi : InjOn L.G L.band := L.inj.congr L.eq.symm
  rw [L.stair,L.stair,← hi.image_inter (L.sub U) (L.sub V)]
  exact congrArg (Set.image L.G)
    (Steps.glue (M := M) U.mem V.mem U.pivot V.pivot (mul_pos L.pos (dyadic_pos m)))

theorem boundary {x : (E d × ℝ)} (hx : x ∈ L.band) :
    L.G x ∈ frontier (Ω : Set (E d)) ↔ x.2 = 0 := by
  rw [L.eq hx,← L.ends]
  constructor
  · rintro ⟨y,hy,h⟩
    have e : y.2 = 0 := hy.2
    have hy' : y ∈ L.band := ⟨hy.1,by rw [e]; exact ⟨neg_nonpos.mpr L.pos.le,le_rfl⟩⟩
    exact (congrArg Prod.snd (L.inj hy' hx h)).symm.trans e
  exact fun e => ⟨x,⟨hx.1,e⟩,rfl⟩

include L in
theorem away : Disjoint (closure (O : Set (E d))) (frontier (Ω : Set (E d))) := by
  rw [← L.ends]
  apply disjoint_left.mpr
  rintro _ hc ⟨x,hx,rfl⟩
  have e : x.2 = 0 := hx.2
  have h := L.edge x ⟨hx.1,by rw [e]; exact ⟨neg_nonpos.mpr L.pos.le,le_rfl⟩⟩ hc
  linarith [L.pos]

end Layer
end RitzPk.FitV9.Tube.Fold
end
