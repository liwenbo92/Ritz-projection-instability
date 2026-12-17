import RitzPk.RadialHostV5Select

noncomputable section
set_option autoImplicit false
namespace RitzPk.RawSupply
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Completion Completion.Public Completion.Inputs Completion.AvailableScales
open Completion.Public.SuppliedLocalized Completion.Public.SuppliedPolynomial
open Set Filter Metric MeasureTheory
open scoped Topology Distributions ENNReal

variable {d k : ℕ} {O : TopologicalSpace.Opens (E d)}

theorem radialSeparation {B : TopologicalSpace.Opens (E d)} {M : SuppliedMappedFamily B}
    {H : HostSelection O M} {N : ℕ} {x : E d} {b : ℝ}
    (h : RadialHosts H N x b) (hx : x ∈ (O : Set (E d))) (hb : 0 < b)
    {l : ℕ → ℕ} (hl : StrictMono l) (hn : ∀ j, N ≤ l j)
    (hi : ∀ j, ((M.mesh (l j)).T (H.host (l j))).cell ⊆ H.compact) :
    Nonempty (SeparatedHosts O H.compact (fun j => ((M.mesh (l j)).T (H.host (l j))).cell)) := by
  let A (j : ℕ) := ((M.mesh (l j)).T (H.host (l j))).cell
  have sep (i j : ℕ) (hij : i < j) : Disjoint (A i) (A j) := by
    refine Set.disjoint_left.mpr ?_
    intro y hy hz
    have hi' := (h _ (hn i) y hy).1
    have hj' := (h _ (hn j) y hz).2
    have hh : dyadic (l j) ≤ dyadic (l i)*(1/2) := by
      simpa only [dyadic,pow_succ] using dyadic_le_of_le (show l i+1 ≤ l j from hl hij)
    linarith [mul_le_mul_of_nonneg_left hh hb.le,mul_pos hb (dyadic_pos (l i))]
  refine ⟨⟨fun j => ((M.mesh (l j)).T (H.host (l j))).compactCell,hi,
    fun i j hij => (lt_or_gt_of_ne hij).elim (sep i j) (fun hji => (sep j i hji).symm),
    x,hx,?_,?_⟩⟩
  · intro j hj
    have hh := (h _ (hn j) x hj).1
    rw [dist_self] at hh
    linarith [mul_pos hb (dyadic_pos (l j))]
  · intro y hy
    have hpos := dist_pos.mpr hy
    have ht : Tendsto (fun j => 5*(b*dyadic (l j))) atTop (𝓝 0) := by
      simpa using ((dyadic_tendsto_zero.comp hl.tendsto_atTop).const_mul b).const_mul (5:ℝ)
    obtain ⟨n,hn'⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (half_pos hpos)))
    refine ⟨ball y (dist y x/2),isOpen_ball,mem_ball_self (half_pos hpos),(Set.finite_Iio n).subset ?_⟩
    rintro j ⟨z,hz,hj⟩
    change j < n
    apply lt_of_not_ge
    intro hnj
    have hh := (h _ (hn j) z hj).2
    have hyz := mem_ball.mp hz
    rw [dist_comm] at hyz
    linarith [hn' j hnj,dist_triangle y z x]

end RitzPk.RawSupply
