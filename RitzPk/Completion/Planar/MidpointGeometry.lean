import RitzPk.Completion.Planar.MidpointStrip

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators Classical

def midpointVertices : Fin 4 → Fin 3 → E 2 :=
  ![![stripPoint 0 0,stripPoint 1 0,stripPoint 0 (1/2)],
    ![stripPoint 1 0,stripPoint 0 1,stripPoint 0 (1/2)],
    ![stripPoint 1 0,stripPoint 0 1,stripPoint 1 (1/2)],
    ![stripPoint 0 1,stripPoint 1 1,stripPoint 1 (1/2)]]

def midpointWeights (j : Fin 4) (x : E 2) : Fin 3 → ℝ :=
  ![![1-x 0-2*x 1,x 0,2*x 1],
    ![x 0,2*x 1+x 0-1,2-2*x 0-2*x 1],
    ![2-x 0-2*x 1,1-x 0,2*(x 0+x 1-1)],
    ![1-x 0,x 0+2*x 1-2,2-2*x 1]] j

theorem midpointVertices_mem (j : Fin 4) (v : Fin 3) :
    midpointVertices j v ∈ RitzPk.Strip.shortCell j := by
  rw [RitzPk.Strip.shortCell_mem]
  fin_cases j <;> fin_cases v <;>
    norm_num [midpointVertices,stripPoint,RitzPk.Strip.level,
      RitzPk.Strip.levelBase,RitzPk.Strip.levelSlope,Matrix.cons_val_two]

theorem midpointWeights_nonnegative (j : Fin 4) (x : E 2)
    (hx : x ∈ RitzPk.Strip.shortCell j) (v : Fin 3) : 0 ≤ midpointWeights j x v := by
  rcases (RitzPk.Strip.shortCell_mem j x).mp hx with ⟨⟨ht0,ht1⟩,hr0,hr1⟩
  fin_cases j <;> fin_cases v <;>
    norm_num [midpointWeights,RitzPk.Strip.level,RitzPk.Strip.levelBase,
      RitzPk.Strip.levelSlope,Matrix.cons_val_two] at * <;> linarith

theorem midpointWeights_sum (j : Fin 4) (x : E 2) :
    (∑ v : Fin 3, midpointWeights j x v)=1 := by
  fin_cases j <;> simp [midpointWeights,Fin.sum_univ_succ] <;> ring

theorem midpointWeights_reconstruct (j : Fin 4) (x : E 2) :
    (∑ v : Fin 3, midpointWeights j x v • midpointVertices j v)=x := by
  ext a
  fin_cases j <;> fin_cases a <;>
    simp [midpointWeights,midpointVertices,Fin.sum_univ_succ,stripPoint,
      PiLp.add_apply,PiLp.smul_apply] <;> ring

theorem midpointCell_convex (j : Fin 4) : Convex ℝ (RitzPk.Strip.shortCell j) := by
  intro x hx y hy a b ha hb hab
  rcases (RitzPk.Strip.shortCell_mem j x).mp hx with ⟨⟨hx0,hx1⟩,hxl,hxu⟩
  rcases (RitzPk.Strip.shortCell_mem j y).mp hy with ⟨⟨hy0,hy1⟩,hyl,hyu⟩
  apply (RitzPk.Strip.shortCell_mem j _).mpr
  change (0 ≤ a*x 0+b*y 0 ∧ a*x 0+b*y 0 ≤ 1) ∧
    RitzPk.Strip.level j.castSucc (a*x 0+b*y 0) ≤ a*x 1+b*y 1 ∧
      a*x 1+b*y 1 ≤ RitzPk.Strip.level j.succ (a*x 0+b*y 0)
  have hlevel (q : Fin 5) : RitzPk.Strip.level q (a*x 0+b*y 0)=
      a*RitzPk.Strip.level q (x 0)+b*RitzPk.Strip.level q (y 0) := by
    unfold RitzPk.Strip.level
    have hbase := congrArg (fun c : ℝ => c*RitzPk.Strip.levelBase q) hab
    nlinarith
  refine ⟨⟨add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0),?_⟩,?_,?_⟩
  · have h := add_le_add (mul_le_mul_of_nonneg_left hx1 ha)
      (mul_le_mul_of_nonneg_left hy1 hb)
    simpa only [mul_one,hab] using h
  · rw [hlevel]
    exact add_le_add (mul_le_mul_of_nonneg_left hxl ha)
      (mul_le_mul_of_nonneg_left hyl hb)
  · rw [hlevel]
    exact add_le_add (mul_le_mul_of_nonneg_left hxu ha)
      (mul_le_mul_of_nonneg_left hyu hb)

theorem midpointCell_eq_convexHull (j : Fin 4) :
    RitzPk.Strip.shortCell j=convexHull ℝ (range (midpointVertices j)) := by
  apply Subset.antisymm
  · intro x hx
    rw [← midpointWeights_reconstruct j x]
    exact (convex_convexHull ℝ _).sum_mem
      (fun v _ => midpointWeights_nonnegative j x hx v)
      (midpointWeights_sum j x)
      (fun v _ => subset_convexHull ℝ _ (mem_range_self v))
  · exact convexHull_min
      (by rintro x ⟨v,rfl⟩; exact midpointVertices_mem j v) (midpointCell_convex j)

theorem midpointJoint_mem_left (j : Fin 3) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    stripPoint t (RitzPk.Strip.level j.succ.castSucc t) ∈ RitzPk.Strip.shortCell j.castSucc :=
  (RitzPk.Strip.shortCell_mem _ _).mpr
    ⟨ht,(RitzPk.Strip.level_order t ht j.castSucc).2.1,le_rfl⟩

theorem midpointJoint_mem_right (j : Fin 3) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    stripPoint t (RitzPk.Strip.level j.succ.castSucc t) ∈ RitzPk.Strip.shortCell j.succ :=
  (RitzPk.Strip.shortCell_mem _ _).mpr
    ⟨ht,le_rfl,(RitzPk.Strip.level_order t ht j.succ).2.1⟩

end RitzPk.Completion.Planar
