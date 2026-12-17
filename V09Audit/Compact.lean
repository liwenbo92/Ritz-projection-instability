import V09Audit.Germ
noncomputable section
set_option autoImplicit false
namespace RitzPk.V09Audit
open Set Filter Metric
open scoped Topology BigOperators
variable {X Y : Type} [NormedAddCommGroup X]
  [NormedAddCommGroup Y]  {α : Gauge} {f : X → Y} {s : Set X}

theorem ModGerm.on_compact (hs : IsCompact s)
    (hc : ContinuousOn f s) (h : ∀ x ∈ s, ModGerm α f x) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ y ∈ s, ∀ z ∈ s, ‖f y - f z‖ ≤ C * α.ω (D * dist y z) := by
  classical
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn hc
  have hlocal (i : s) : ∃ r C D : ℝ, 0 < r ∧ 0 ≤ C ∧ 0 ≤ D ∧
      ∀ y ∈ ball i.val r, y ∈ s → ∀ z ∈ s, ‖f y - f z‖ ≤ C * α.ω (D * dist y z) := by
    obtain ⟨A,B,hA,hB,U,hU,hu⟩ := h i.val i.property
    obtain ⟨R,hR,hr⟩ := Metric.mem_nhds_iff.mp hU
    let r := R/2
    have hp : 0 < r := half_pos hR
    let C := max A ((M+M)/r)
    have hC : 0 ≤ C := hA.trans (le_max_left _ _)
    let D := max B 1
    have hD : 0 ≤ D := hB.trans (le_max_left _ _)
    refine ⟨r,C,D,hp,hC,hD,?_⟩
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
      exact (hu y hy' z hz').trans (inc α hA hB dist_nonneg (le_max_left _ _) (le_max_left _ _))
    · have hsep : dist y z ≤ D * dist y z :=
        le_mul_of_one_le_left dist_nonneg (le_max_right _ _)
      calc
        ‖f y - f z‖ ≤ ‖f y‖ + ‖f z‖ := norm_sub_le _ _
        _ ≤ M+M := add_le_add (hM y hys) (hM z hzs)
        _ ≤ C * r := (div_le_iff₀ hp).mp (le_max_right _ _)
        _ ≤ C * α.ω (D * dist y z) := mul_le_mul_of_nonneg_left
          (((le_of_not_gt hd).trans hsep).trans (α.lower _ (dist_nonneg.trans hsep))) hC
  choose r C D hr hC hD hb using hlocal
  let V := fun i : s => ball i.val (r i)
  have hcover : s ⊆ ⋃ i, V i :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr ⟨x,hx⟩)⟩
  obtain ⟨t,ht⟩ := hs.elim_finite_subcover V (fun _ => isOpen_ball) hcover
  refine ⟨∑ i ∈ t, C i,∑ i ∈ t, D i,Finset.sum_nonneg (fun i _ => hC i),
    Finset.sum_nonneg (fun i _ => hD i),?_⟩
  intro y hy z hz
  obtain ⟨i,hi,hiy⟩ := mem_iUnion₂.mp (ht hy)
  exact (hb i y hiy hy z hz).trans (inc α (hC i) (hD i) dist_nonneg
    (Finset.single_le_sum (f := C) (fun j _ => hC j) hi)
    (Finset.single_le_sum (f := D) (fun j _ => hD j) hi))

end RitzPk.V09Audit
end
