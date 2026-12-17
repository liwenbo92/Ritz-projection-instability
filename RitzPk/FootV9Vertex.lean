import RitzPk.TrackV9Main
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace RitzPk.FitV9.Tube.Fold
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter MeasureTheory
open RitzMain.Geometry.AffineInterpolation
open Completion Completion.Geometry Completion.Public Completion.Geometry.Prism
open QualitativeFlow PersistentReference PersistentFixed
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
open scoped Classical Topology NNReal ContDiff
variable {n m : ℕ} {D O : TopologicalSpace.Opens (E (n+1))}
  {M : BoundaryFittedMesh O} {L : Layer D O M m} {A : Batch D L.G}
local instance ord : LinearOrder (E (n+1)) := Steps.ord
namespace Foot

def point (r : ℝ) (U : Steps.Tile M m) (e : (Fin (n+1)) ↪o U.face) (p : (Fin (n+1))) (k : (Fin (n+2))) : (E (n+1)) × ℝ :=
  ((e (p.predAbove k)).val,((U.row.val:ℝ)+(if p.val < k.val then 0 else 1))*(r*dyadic m)-r)

theorem corner {U : Steps.Tile M m} {e : (Fin (n+1)) ↪o U.face} {p : (Fin (n+1))} (he : e p = U.pivot)
    (r : ℝ) (k : (Fin (n+2))) : point r U e p k ∈ U.nodes r := by
  let j := p.predAbove k
  have hv := InitialStair.collapse_val p k
  by_cases h : p.val < k.val
  · have hn : ¬ e j < U.pivot := by
      rw [← he,e.lt_iff_lt]
      change ¬ (p.predAbove k).val < p.val
      rw [hv,if_pos h]
      omega
    refine ⟨_,⟨some (e j),rfl⟩,?_⟩
    change ((e j).val,((U.row.val:ℝ)+(if e j < U.pivot then 1 else 0))*(r*dyadic m)-r) = _
    rw [if_neg hn,point,if_pos h]
  by_cases h' : k.val = p.val
  · have hj : j = p := Fin.ext (by dsimp [j]; rw [hv,if_neg h,h'])
    refine ⟨_,⟨none,rfl⟩,?_⟩
    change (U.pivot.val,((U.row.val:ℝ)+1)*(r*dyadic m)-r) = _
    rw [point,if_neg h,show p.predAbove k = p from hj,he]
  have hl : e j < U.pivot := by
    rw [← he,e.lt_iff_lt]
    change (p.predAbove k).val < p.val
    rw [hv,if_neg h]; omega
  refine ⟨_,⟨some (e j),rfl⟩,?_⟩
  change ((e j).val,((U.row.val:ℝ)+(if e j < U.pivot then 1 else 0))*(r*dyadic m)-r) = _
  rw [if_pos hl,point,if_neg h]

theorem increasing {r : ℝ} (hr : 0 < r) (U : Steps.Tile M m) (e : (Fin (n+1)) ↪o U.face) (p : (Fin (n+1))) :
    StrictMono (fun k => toLex ((point r U e p k).1,-(point r U e p k).2)) := by
  intro k l h
  apply Prod.Lex.toLex_lt_toLex.mpr
  have hk := InitialStair.collapse_val p k
  have hl := InitialStair.collapse_val p l
  by_cases h₁ : p.predAbove k < p.predAbove l
  · exact Or.inl (e.strictMono h₁)
  have h₂ : p.predAbove k = p.predAbove l := Fin.ext (by split_ifs at hk hl <;> omega)
  have h₃ : ¬ p.val < k.val := by split_ifs at hk hl <;> omega
  have h₄ : p.val < l.val := by split_ifs at hk hl <;> omega
  exact Or.inr ⟨congrArg (fun x => (e x).val) h₂,by
    simp only [point,if_neg h₃,if_pos h₄]; linarith [mul_pos hr (dyadic_pos m)]⟩

end Foot
end RitzPk.FitV9.Tube.Fold
end
