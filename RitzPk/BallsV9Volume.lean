import RitzPk.ClusterV9Window
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace RitzPk.AffineInterior.Balls
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open Set MeasureTheory Filter Metric Completion Completion.Public Completion.AvailableScales
open Completion.IntrinsicApproximation
open scoped Classical ENNReal Distributions Topology
variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {r ell : ℝ}

def rad (r : ℝ) (j : ℕ) := r/16 * dyadic j
def blocked (r : ℝ) (p : ℕ → E d) (j : ℕ) :=
  ⋃ i ∈ Finset.range j, closedBall (p i) (rad r i)

theorem mono (hr : 0 < r) : Antitone (rad r) := by
  intro a b h
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ r/16)
  unfold dyadic
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem half (hd : 0 < d) (hr : 0 < r) (c : E d) (p : ℕ → E d) (j : ℕ) :
    volume.real (blocked r p j) ≤ volume.real (closedBall c (r/2)) / 4 := by
  let V := volume.real (closedBall c (r/2))
  have hv : 0 ≤ V := measureReal_nonneg
  have hd1 (i : ℕ) : dyadic i ≤ 1 := by
    unfold dyadic
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have h (i : ℕ) : volume.real (closedBall (p i) (rad r i)) ≤ V/8 * dyadic i := by
    let a := dyadic i / 8
    have ha : 0 < a := div_pos (dyadic_pos _) (by norm_num)
    have ha' : a ≤ 1 := by unfold a; linarith [hd1 i]
    have he : rad r i = a*(r/2) := by unfold rad a; ring
    have hp : a^d ≤ a := by
      simpa using pow_le_pow_of_le_one ha.le ha' (show 1 ≤ d from hd)
    calc
      _ = a^d*V := by
        unfold V
        rw [he,Measure.addHaar_real_closedBall' volume (p i) (by positivity : 0 ≤ a*(r/2)),
          Measure.addHaar_real_closedBall' volume c (by positivity : 0 ≤ r/2)]
        simp only [E,finrank_euclideanSpace_fin,mul_pow,mul_assoc]
      _ ≤ a*V := mul_le_mul_of_nonneg_right hp hv
      _ = _ := by unfold a; ring
  have hh (m : ℕ) : (∑ i ∈ Finset.range m,dyadic i) = 2-2*dyadic m := by
    induction m with
    | zero => norm_num [dyadic]
    | succ m ih => rw [Finset.sum_range_succ,ih]; unfold dyadic; rw [pow_succ]; ring
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  apply (Finset.sum_le_sum (fun i _ => h i)).trans
  rw [← Finset.mul_sum,hh]
  change _ ≤ V/4
  nlinarith [mul_nonneg hv (dyadic_pos j).le]

theorem free (hd : 0 < d) (hr : 0 < r) (c : E d) (p : ℕ → E d) (j : ℕ)
    {S : Set (E d)} (hs : volume S < volume (closedBall c (r/2)) / 2) :
    ∃ x ∈ closedBall c (r/2), x ∉ S ∧ ∀ i < j, rad r i < dist x (p i) := by
  let U := closedBall c (r/2)
  have hu : volume U ≠ ⊤ := (isCompact_closedBall _ _).measure_ne_top
  have hz : 0 < volume.real U := ENNReal.toReal_pos (by
    exact ne_of_gt ((isOpen_ball.measure_pos volume
      ⟨c,mem_ball_self (half_pos hr)⟩).trans_le (measure_mono ball_subset_closedBall))) hu
  have hs' : volume S ≠ ⊤ := ne_of_lt (hs.trans_le le_top)
  have hsb : volume.real S ≤ volume.real U / 2 := by
    have hh := ENNReal.toReal_mono (show volume U / 2 ≠ ⊤ by finiteness) hs.le
    simpa only [measureReal_def,ENNReal.toReal_div,ENNReal.toReal_ofNat] using hh
  have hc : IsCompact (blocked r p j) :=
    (Finset.range j).finite_toSet.isCompact_biUnion fun _ _ => isCompact_closedBall _ _
  have hn : ¬ U ⊆ S ∪ blocked r p j := by
    intro h
    have ht := (measureReal_mono h (measure_union_ne_top hs' hc.measure_ne_top)).trans
      (measureReal_union_le _ _)
    have he : volume.real (blocked r p j) ≤ volume.real U/4 := half hd hr c p j
    linarith
  obtain ⟨x,hx,hn⟩ := Set.not_subset.mp hn
  refine ⟨x,hx,fun h => hn (.inl h),?_⟩
  intro i hi
  exact lt_of_not_ge fun hh => hn (.inr (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hi,mem_closedBall.mpr hh⟩))

end RitzPk.AffineInterior.Balls
end
