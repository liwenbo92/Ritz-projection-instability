import RitzPk.HarmonicV9Main

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RitzPk.AffineInterior.Harmonic
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open Set MeasureTheory Filter Metric Completion Completion.Public Completion.AvailableScales
open Completion.IntrinsicApproximation Balls
open scoped Classical ENNReal Distributions Topology
variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- A single cover for both the doubled balls and the current exclusion zones. -/
def enlarged (p : ℕ → E d) (h : ℕ → ℝ) (j : ℕ) :=
  ⋃ i ∈ Finset.range j, closedBall (p i) (3 * max (h i) (h j))

def volumeFactor (d : ℕ) : ℝ :=
  3^d * volume.real (closedBall (0 : E d) 1)

theorem enlarged_bound (p : ℕ → E d) (h : ℕ → ℝ) (hh : ∀ i, 0 < h i) (j : ℕ) :
    volume.real (enlarged p h j) ≤
      volumeFactor d * ((∑ i ∈ Finset.range j, h i ^ d) + j * h j ^ d) := by
  have aux (i : ℕ) :
      volume.real (closedBall (p i) (3 * max (h i) (h j))) ≤
      volumeFactor d * (h i ^ d + h j ^ d) := by
    have hi := hh i
    have hj := hh j
    have hm : max (h i) (h j) ^ d ≤ h i ^ d + h j ^ d := by
      rcases le_total (h i) (h j) with h'|h'
      · rw [max_eq_right h']
        exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h']
        exact le_add_of_nonneg_right (by positivity)
    unfold volumeFactor
    rw [Measure.addHaar_real_closedBall' volume (p i) (by positivity : 0 ≤ 3 * max (h i) (h j))]
    simp only [E,finrank_euclideanSpace_fin,mul_pow]
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left hm (mul_nonneg (by positivity) measureReal_nonneg)
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  apply (Finset.sum_le_sum (fun i _ => aux i)).trans
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

def VolumeControl (B : Sequence Ω) (idx : ℕ → ℕ)
    (R : ∀ j, IntrinsicOneHostReplacement (B.realization (idx j)).mesh) : Prop :=
  let M := fun j => (B.realization (idx j)).mesh
  let h := fun j => (M j).maxDiameter
  let T := fun j => ((M j).T (R j).host).cell
  ∃ (c : E d) (r : ℝ) (p : ℕ → E d), 0 < r ∧ closedBall c r ⊆ (Ω : Set (E d)) ∧
    ∀ j, p j ∈ T j ∧ T j ⊆ closedBall c r ∧
      (∀ i < j, closedBall (p i) (2*h i) ⊆ enlarged p h j ∧
        ∀ x ∈ T i, closedBall x (2*h j) ⊆ enlarged p h j) ∧
      volume.real (enlarged p h j) ≤ volumeFactor d *
        ((∑ i ∈ Finset.range j, h i ^ d) + j * h j ^ d) ∧
      volume.real (enlarged p h j) ≤ volume.real (closedBall c (r/2))/4 ∧
      Disjoint (T j) (enlarged p h j)

theorem quantitative (hd : 2 ≤ d) {B : Sequence Ω} {idx : ℕ → ℕ}
    {R : ∀ j, IntrinsicOneHostReplacement (B.realization (idx j)).mesh}
    (hx : Excluded B idx R) : VolumeControl B idx R := by
  unfold VolumeControl
  intro M h T
  obtain ⟨c,r,p,hr,hc,hp,hs⟩ := hx
  have hh (i) : 0 < h i := (Geometry.FixedChart.diameters_pos (by omega) (M i)).2
  have hd' (i) (x : E d) (ht : x ∈ T i) : dist x (p i) ≤ h i :=
    (dist_le_diam_of_mem ((M i).T (R i).host).compactCell.isBounded ht (hp i).2.1).trans
      (cell_diameter_le_actual_maximum (M i) _)
  refine ⟨c,r,p,hr,hc,?_⟩
  intro j
  have hb (i : ℕ) (hij : i < j) : 8 * max (h i) (h j) ≤ rad r i := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 8)]
    exact max_le (hp i).2.2.1 ((hp j).2.2.1.trans (Balls.mono hr hij.le))
  refine ⟨(hp j).2.1,(hp j).1.1,?_,enlarged_bound p h hh j,?_,?_⟩
  · intro i hij
    have hm : 0 < max (h i) (h j) := (hh i).trans_le (le_max_left _ _)
    constructor
    · intro y hy
      exact mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hij,mem_closedBall.mpr
        ((mem_closedBall.mp hy).trans (by linarith [le_max_left (h i) (h j)]))⟩
    intro x ht y hy
    refine mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hij,mem_closedBall.mpr ?_⟩
    exact (dist_triangle y x _).trans (by
      linarith [hd' i x ht,mem_closedBall.mp hy,le_max_left (h i) (h j),le_max_right (h i) (h j)])
  · have compact : IsCompact (blocked r p j) :=
      (Finset.range j).finite_toSet.isCompact_biUnion fun _ _ => isCompact_closedBall _ _
    refine le_trans (measureReal_mono ?_ compact.measure_ne_top) (hp j).2.2.2
    intro y hy
    obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp hy
    exact mem_iUnion₂.mpr ⟨i,hi,mem_closedBall.mpr ((mem_closedBall.mp hy).trans
      (by linarith [hb i (Finset.mem_range.mp hi),le_max_left (h i) (h j),hh i]))⟩
  · apply Set.disjoint_left.mpr
    intro y hy hz
    obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp hz
    have hij := Finset.mem_range.mp hi
    have hl := hd' j y hy
    rw [dist_comm] at hl
    linarith [(hs i j hij).1,hb i hij,hh j,le_max_right (h i) (h j),
      dist_triangle (p j) y (p i),mem_closedBall.mp hz]

end RitzPk.AffineInterior.Harmonic
end
