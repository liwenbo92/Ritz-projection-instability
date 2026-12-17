import RitzPk.Completion.Geometry.HolderJet
import RitzPk.Completion.Geometry.MacroModulus

/-!
# A single constant on a compact set from neighborhood estimates

For each point choose a ball with a pairwise estimate on twice the radius.
Use boundedness for a pair leaving the larger ball. A finite subcover of
the smaller balls suffices, without any connectedness or interior hypothesis.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev Set Filter Metric
open scoped Topology BigOperators

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {α : ℝ} {f : X → Y} {s : Set X}

theorem HolderGerm.on_compact (hα : 0 < α) (hs : IsCompact s)
    (hc : ContinuousOn f s) (h : ∀ x ∈ s, HolderGerm α f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ s, ∀ z ∈ s, ‖f y - f z‖ ≤ C * dist y z ^ α := by
  classical
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn hc
  have hlocal (i : s) : ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
      ∀ y ∈ ball i.val r, y ∈ s → ∀ z ∈ s, ‖f y - f z‖ ≤ C * dist y z ^ α := by
    obtain ⟨A,hA,U,hU,hu⟩ := h i.val i.property
    obtain ⟨R,hR,hr⟩ := Metric.mem_nhds_iff.mp hU
    let r := R/2
    have hp : 0 < r := half_pos hR
    let C := max A ((M+M)/r^α)
    have hC : 0 ≤ C := hA.trans (le_max_left _ _)
    refine ⟨r,C,hp,hC,?_⟩
    intro y hy hys z hzs
    have hnear := mem_ball.mp hy
    by_cases hd : dist y z < r
    · have hy' : y ∈ U := hr (mem_ball.mpr (hnear.trans (half_lt_self hR)))
      have hz' : z ∈ U := by
        apply hr
        rw [mem_ball]
        calc
          dist z i.val ≤ dist z y + dist y i.val := dist_triangle _ _ _
          _ < r+r := add_lt_add ((dist_comm _ _).trans_lt hd) hnear
          _ = R := add_halves R
      exact (hu y hy' z hz').trans (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))
    · have hsep := Real.rpow_le_rpow hp.le (le_of_not_gt hd) hα.le
      calc
        ‖f y - f z‖ ≤ ‖f y‖ + ‖f z‖ := norm_sub_le _ _
        _ ≤ M+M := add_le_add (hM y hys) (hM z hzs)
        _ ≤ C * r^α := (div_le_iff₀ (Real.rpow_pos_of_pos hp α)).mp (le_max_right _ _)
        _ ≤ C * dist y z ^ α := mul_le_mul_of_nonneg_left hsep hC
  choose r C hr hC hb using hlocal
  let V := fun i : s => ball i.val (r i)
  have hcover : s ⊆ ⋃ i, V i :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr ⟨x,hx⟩)⟩
  obtain ⟨t,ht⟩ := hs.elim_finite_subcover V (fun _ => isOpen_ball) hcover
  refine ⟨∑ i ∈ t, C i,Finset.sum_nonneg (fun i _ => hC i),?_⟩
  intro y hy z hz
  obtain ⟨i,hi,hiy⟩ := mem_iUnion₂.mp (ht hy)
  exact (hb i y hiy hy z hz).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := C) (fun j _ => hC j) hi) (Real.rpow_nonneg dist_nonneg _))

theorem HolderJet.on_compact {d : ℕ} {K : Set (E d)} {g : E d → ℝ}
    (hα : 0 < α) (hc : IsCompact K) (h : ∀ x ∈ K, HolderJet α g x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ z ∈ K,
      ‖fderiv ℝ g y - fderiv ℝ g z‖ ≤ C * dist y z ^ α :=
  HolderGerm.on_compact hα hc (MacroModulus.derivative_continuous (fun x hx => (h x hx).1))
    (fun x hx => (h x hx).2)

end RitzPk.Completion.Geometry
