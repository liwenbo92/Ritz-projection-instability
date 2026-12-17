import RitzPk.Completion.Geometry.P18ChartCones
import RitzMain.Suspension.SuspensionPhysicalVolumes
import Mathlib.Tactic

/-!
# A linear volume bound for a strip in one graph chart

The scalar defect changes by exactly the displacement along the
chart axis. Translations through a bounded axial interval therefore
produce many pairwise disjoint copies of the strip. No derivatives
of the height function or surface measure estimates enter.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.P18
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric MeasureTheory
open scoped NNReal ENNReal BigOperators

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)} {z : E d}

/-- The coefficient is the volume of one enlarged ball. The estimate
uses the globally defined Lipschitz height, also outside the chart. -/
theorem chart_strip_le (G : BoundaryGraph (D : Set (E d)) z) {M : ℝ≥0}
    (hG : LipschitzWith M G.height) (A R : ℝ) (hA : 0 < A) (H : ℝ) (hH : 0 < H) :
    (volume {x | dist x z ≤ R ∧ |chartDefect G x| ≤ A*H}).toReal ≤
      (volume (closedBall z (R + 3*A))).toReal * H := by
  let S : Set (E d) := {x | dist x z ≤ R ∧ |chartDefect G x| ≤ A*H}
  let n := ⌊1/H⌋₊
  let b (i : Fin (n+1)) := (i.val : ℝ) * (3 * (A*H))
  let T (i : Fin (n+1)) := (fun x : E d => x + b i • G.axis) ⁻¹' S
  have hAH := mul_pos hA hH
  have hS : IsClosed S := by
    change IsClosed (closedBall z R ∩ {x | |chartDefect G x| ≤ A*H})
    exact isClosed_closedBall.inter
      (isClosed_le (chartDefect_lipschitz G hG).continuous.abs continuous_const)
  have hspan (i : Fin (n+1)) : b i ≤ 3*A := by
    have hn : (n : ℝ) ≤ 1/H := Nat.floor_le (by positivity)
    have hi : (i.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hw : (i.val : ℝ) * H ≤ 1 := (le_div_iff₀ hH).mp (hi.trans hn)
    calc
      b i = 3*A*((i.val : ℝ) * H) := by unfold b; ring
      _ ≤ 3*A := mul_le_of_le_one_right (by positivity) hw
  have hsub (i : Fin (n+1)) : T i ⊆ closedBall z (R + 3*A) := by
    intro x hx
    have hr : dist (x + b i • G.axis) z ≤ R := hx.1
    have hn : 0 ≤ b i := by unfold b; positivity
    have hd : dist x (x + b i • G.axis) = b i := by
      rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg hn,G.axis_unit,mul_one]
    apply mem_closedBall.mpr
    exact (dist_triangle x (x + b i • G.axis) z).trans (by linarith only [hd,hr,hspan i])
  have hc (i : Fin (n+1)) : IsCompact (T i) := by
    have hcont : Continuous (fun x : E d => x + b i • G.axis) :=
      continuous_id.add continuous_const
    exact (isCompact_closedBall z (R + 3*A)).of_isClosed_subset
      (hS.preimage hcont) (hsub i)
  have hdef (i : Fin (n+1)) (x : E d) (hx : x ∈ T i) :
      |chartDefect G x + b i| ≤ A*H := by
    rw [← chartDefect_shift]
    exact hx.2
  have hgap (i j : Fin (n+1)) (hij : i.val < j.val) :
      b i + 3 * (A*H) ≤ b j := by
    have h : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    unfold b
    simpa only [add_mul,one_mul] using
      mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 3 * (A*H))
  have hd : Pairwise (fun i j => AEDisjoint volume (T i) (T j)) := by
    intro i j hij
    have hsep : Disjoint (T i) (T j) := by
      apply Set.disjoint_left.mpr
      intro x hi hj
      obtain ⟨hi₁,hi₂⟩ := abs_le.mp (hdef i x hi)
      obtain ⟨hj₁,hj₂⟩ := abs_le.mp (hdef j x hj)
      rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun he => hij (Fin.ext he)) with h | h
      · linarith only [hgap i j h,hi₁,hj₂,hAH]
      · linarith only [hgap j i h,hj₁,hi₂,hAH]
    change volume (T i ∩ T j) = 0
    rw [Set.disjoint_iff_inter_eq_empty.mp hsep,measure_empty]
  have htranslate (i : Fin (n+1)) : volume.real (T i) = volume.real S := by
    have hm : volume (T i) = volume S :=
      measure_preimage_add_right volume (b i • G.axis) S
    exact congrArg ENNReal.toReal hm
  have hsum : volume.real (⋃ i, T i) ≤ volume.real (closedBall z (R + 3*A)) :=
    measureReal_mono (iUnion_subset hsub) (isCompact_closedBall z (R + 3*A)).measure_ne_top
  rw [volumeReal_iUnion_of_compact_euclidean T hc hd] at hsum
  simp only [htranslate,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hcount : 1/H ≤ ((n+1 : ℕ) : ℝ) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one (1/H)).le
  change volume.real S ≤ volume.real (closedBall z (R + 3*A)) * H
  apply (div_le_iff₀ hH).mp
  rw [show volume.real S / H = (1/H) * volume.real S by ring]
  have hnonneg : 0 ≤ volume.real S := ENNReal.toReal_nonneg
  exact (mul_le_mul_of_nonneg_right hcount hnonneg).trans hsum

theorem chart_strip_volume (G : BoundaryGraph (D : Set (E d)) z) {M : ℝ≥0}
    (hG : LipschitzWith M G.height) (A R : ℝ) (hA : 0 < A) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 0 < H → H ≤ 1 →
      (volume {x | dist x z ≤ R ∧ |chartDefect G x| ≤ A*H}).toReal ≤ C*H := by
  have hr : 0 < R + 3*A := by positivity
  have hpos : 0 < volume (closedBall z (R + 3*A)) :=
    (isOpen_ball.measure_pos volume ⟨z,mem_ball_self hr⟩).trans_le
      (measure_mono ball_subset_closedBall)
  exact ⟨(volume (closedBall z (R + 3*A))).toReal,
    ENNReal.toReal_pos hpos.ne' (isCompact_closedBall z (R + 3*A)).measure_ne_top,
    fun H hH _ => chart_strip_le G hG A R hA H hH⟩

end RitzPk.Completion.Geometry.P18
