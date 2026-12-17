import RitzPk.Completion.Geometry.HostContractedChart
import Mathlib.Topology.Connected.Basic

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set Metric
open scoped Topology

variable {d : ℕ}

/-- The physical ball is genuinely contained in the ordinary interior
of the nonlinear image. Its radius is proved, not declared. -/
theorem image_closedBall_subset_interior (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L)
    (hF : MapsTo T.forward (interior T.refCell) (interior T.cell))
    {S : Set (E d)} (hS : S ⊆ T.refCell) (hc : IsCompact S)
    {c : E d} {r : ℝ} (hr : 0 < r) (hball : closedBall c r ⊆ S) :
    closedBall (T.forward c) (r/(2*L)) ⊆ interior (T.forward '' S) := by
  let P := T.forward '' S
  have hcS : c ∈ S := hball (mem_closedBall_self hr.le)
  have hcInt : c ∈ interior S :=
    interior_maximal (ball_subset_closedBall.trans hball) isOpen_ball (mem_ball_self hr)
  have hcenter : T.forward c ∈ interior P :=
    image_interior_subset T hF hS (mem_image_of_mem T.forward hcInt)
  have hPc : IsCompact P := hc.image_of_continuousOn (T.forwardCont.mono hS)
  have hfront : ∀ y ∈ frontier P, r/L ≤ dist y (T.forward c) := by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := image_frontier_subset T hF hS hc hy
    have hxS : x ∈ S := by
      have hh := frontier_subset_closure hx
      rwa [hc.isClosed.closure_eq] at hh
    have hxr : r ≤ dist x c := by
      apply le_of_not_gt
      intro hlt
      exact hx.2 (interior_maximal (ball_subset_closedBall.trans hball) isOpen_ball hlt)
    calc
      r/L ≤ dist x c/L := div_le_div_of_nonneg_right hxr hL.1.le
      _ ≤ dist (T.forward x) (T.forward c) := (hL.2 x (hS hxS) c (hS hcS)).1
      _ = dist y (T.forward c) := by rw [hxy]
  have hcover : ball (T.forward c) (r/L) ⊆ interior P ∪ Pᶜ := by
    intro y hy
    by_cases hyP : y ∈ P
    · left
      by_contra hyInt
      have hyFront : y ∈ frontier P := by
        rw [frontier,hPc.isClosed.closure_eq]
        exact ⟨hyP,hyInt⟩
      exact (not_lt_of_ge (hfront y hyFront)) hy
    · exact Or.inr hyP
  have hmiss : Disjoint (interior P) Pᶜ :=
    Set.disjoint_left.mpr (fun _ hy hyc => hyc (interior_subset hy))
  have hsmall : ball (T.forward c) (r/L) ⊆ interior P :=
    IsPreconnected.subset_left_of_subset_union isOpen_interior hPc.isClosed.isOpen_compl
      hmiss hcover ⟨T.forward c,mem_ball_self (div_pos hr hL.1),hcenter⟩
      (convex_ball _ _).isPreconnected
  have hhalf : r/(2*L)<r/L := by
    have hp := div_pos hr hL.1
    have he : r/(2*L)=(r/L)/2 := by field_simp [hL.1.ne']
    rw [he]
    linarith
  exact fun _ hy => hsmall (hy.trans_lt hhalf)

theorem normalized_closedBall_subset (H : NormalizedHost d)
    (hU : (H.U : Set (E d))=interior H.chart.cell)
    (hF : MapsTo H.chart.forward (interior H.chart.refCell) (interior H.chart.cell))
    {p : E d} {r L : ℝ} (hr : 0 < r) (hL : 0 < L) (hHL : H.L≤L)
    (hball : closedBall p r ⊆ H.chart.refCell) :
    closedBall (H.chart.forward p) (r/(2*L)) ⊆ (H.U : Set (E d)) := by
  rw [hU,← chart_forward_image H.chart]
  apply Set.Subset.trans _
    (image_closedBall_subset_interior H.chart ⟨H.Lpos,H.biLip⟩ hF
      (Set.Subset.refl _) (chart_ref_compact H.chart) hr hball)
  apply closedBall_subset_closedBall
  exact div_le_div_of_nonneg_left hr.le (mul_pos (by norm_num) H.Lpos)
    (mul_le_mul_of_nonneg_left hHL (by norm_num : (0:ℝ)≤2))

/-- This contraction is chosen from fixed reference diameter and
clearance data before the particular host or canonical input. -/
def paddingContraction (r L D : ℝ) : ℝ := min (1/2) (r/(16*L^2*(D+1)))

theorem paddingContraction_bounds {r L D : ℝ} (hr : 0<r) (hL : 0<L) (hD : 0≤D) :
    0<paddingContraction r L D ∧ paddingContraction r L D<1 ∧
      paddingContraction r L D*D ≤ r/(16*L^2) := by
  have hden : 0<16*L^2*(D+1) := by positivity
  have hδ : 0<paddingContraction r L D := lt_min (by norm_num) (div_pos hr hden)
  have hδhalf : paddingContraction r L D≤1/2 := min_le_left _ _
  have hproduct : paddingContraction r L D*(16*L^2*(D+1))≤r :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  refine ⟨hδ,by linarith,?_⟩
  apply (le_div_iff₀ (by positivity : 0<16*L^2)).mpr
  have hfirst : (paddingContraction r L D*D)*(16*L^2) ≤
      paddingContraction r L D*(16*L^2*(D+1)) := by
    nlinarith [mul_nonneg hδ.le (sq_nonneg L)]
  exact hfirst.trans hproduct

/-- The entire closed physical core lies in the inner quarter of the
later cutoff ball. The class bound is paid twice: once for physical
clearance and once for the forward image size. -/
theorem contracted_core_ball (H : NormalizedHost d)
    (p : E d) (hp : p ∈ interior H.chart.refCell)
    {r L D δ : ℝ} (hr : 0<r) (hL : 0<L) (hHL : H.L≤L)
    (hD : diam H.chart.refCell≤D)
    (hδ : 0<δ) (hδ1 : δ<1) (hsmall : δ*D≤r/(16*L^2)) :
    (affineCoreCell H (innerHomothety p δ hδ)
      (innerHomothety_inside H hp hδ hδ1)).cell ⊆
      closedBall (H.chart.forward p) (r/(16*L)) := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  have hAx := interior_subset (innerHomothety_inside H hp hδ hδ1 ⟨x,hx,rfl⟩)
  have hdist : dist x p ≤ D :=
    (dist_le_diam_of_mem (chart_ref_compact H.chart).isBounded hx (interior_subset hp)).trans hD
  have hdA : dist (innerHomothety p δ hδ x) p=δ*dist x p := by
    have hfix : innerHomothety p δ hδ p=p := by simp only [innerHomothety_apply,sub_self,smul_zero,add_zero]
    simpa only [hfix] using innerHomothety_dist p δ hδ x p
  change dist (H.chart.forward (innerHomothety p δ hδ x)) (H.chart.forward p)≤_
  calc
    _ ≤ H.L*dist (innerHomothety p δ hδ x) p :=
      (H.biLip _ hAx p (interior_subset hp)).2
    _ = H.L*(δ*dist x p) := by rw [hdA]
    _ ≤ L*(δ*D) := mul_le_mul hHL
      (mul_le_mul_of_nonneg_left hdist hδ.le) (by positivity) hL.le
    _ ≤ L*(r/(16*L^2)) := mul_le_mul_of_nonneg_left hsmall hL.le
    _ = r/(16*L) := by field_simp [hL.ne']

end RitzPk.Completion.Geometry.Host
