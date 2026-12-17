import RitzPk.DomainV5Common
import RitzPk.DomainV5Data
import RitzPk.DomainV5Position
import RitzPk.MovingFixed
import RitzPk.LocalDefect
import RitzPk.RawSupplyOnReference

noncomputable section
set_option autoImplicit false
namespace RitzPk.RawSupply
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Completion Completion.Public Completion.Inputs Completion.AvailableScales
open Completion.Public.SuppliedLocalized Completion.Public.SuppliedPolynomial
open Set Filter Metric MeasureTheory
open scoped Topology Distributions ENNReal

variable {d k : ℕ} {O : TopologicalSpace.Opens (E d)}

def RadialHosts {B : TopologicalSpace.Opens (E d)} {M : SuppliedMappedFamily B}
    (H : HostSelection O M) (N : ℕ) (x : E d) (b : ℝ) : Prop :=
  ∀ m ≥ N, ∀ y ∈ ((M.mesh m).T (H.host m)).cell,
    3*(b*dyadic m) ≤ dist y x ∧ dist y x ≤ 5*(b*dyadic m)

theorem radialSelection (hd : 0 < d) (hne : (O : Set (E d)).Nonempty) (S : Data O) :
    ∃ (H : HostSelection O (S.family hd)) (N : ℕ) (x : E d) (b : ℝ),
      x ∈ (O : Set (E d)) ∧ 0 < b ∧ RadialHosts H N x b := by
  classical
  let B := S.family hd
  let P := S.control hd
  let D := S.clock hd
  let b := D.upper*S.ell
  have hb : 0 < b := mul_pos D.upper_pos S.ell_pos
  obtain ⟨x,hx⟩ := hne
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (O.isOpen.mem_nhds hx)
  let K := closedBall x r
  have hc := isCompact_closedBall x r
  have ha := P.exhaustive K hc hball
  let e : E d := EuclideanSpace.single ⟨0,hd⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  let z (m : ℕ) := x + (4*(b*dyadic m)) • e
  have hz (m : ℕ) : dist (z m) x = 4*(b*dyadic m) := by
    have h := dyadic_pos m
    simp [z,dist_eq_norm,norm_smul,he,Real.norm_eq_abs,abs_of_pos hb,abs_of_pos h]
  have hcell (m : ℕ) (hm : z m ∈ (B.domain m : Set (E d))) :
      ∃ i, z m ∈ ((B.mesh m).T i).cell := by
    have hy := subset_closure hm
    rw [(B.mesh m).cover] at hy
    exact mem_iUnion.mp hy
  let f : ∀ m, Fin (B.mesh m).n := fun m =>
    if h : z m ∈ (B.domain m : Set (E d)) then Classical.choose (hcell m h)
    else ⟨0,(B.mesh m).nPos⟩
  have ht : Tendsto (fun m => 5*(b*dyadic m)) atTop (𝓝 0) := by
    simpa using (dyadic_tendsto_zero.const_mul b).const_mul (5:ℝ)
  have hall : ∀ᶠ m in atTop, ∀ y ∈ ((B.mesh m).T (f m)).cell,
      y ∈ K ∧ 3*(b*dyadic m) ≤ dist y x ∧ dist y x ≤ 5*(b*dyadic m) := by
    filter_upwards [ha,ht.eventually (gt_mem_nhds hr),eventually_ge_atTop D.start] with m hk hm hm'
    have hpos := mul_pos hb (dyadic_pos m)
    have hzm : z m ∈ (B.domain m : Set (E d)) := hk (mem_closedBall.mpr (by rw [hz]; linarith))
    have hzf : z m ∈ ((B.mesh m).T (f m)).cell := by
      dsimp only [f]
      rw [dif_pos hzm]
      exact Classical.choose_spec (hcell m hzm)
    intro y hy
    have hdist : dist y (z m) ≤ b*dyadic m :=
      (dist_le_diam_of_mem ((B.mesh m).T (f m)).compactCell.isBounded hy hzf).trans
        ((Geometry.FixedChart.cell_diameter_bounds (B.mesh m) (f m)).2.trans (D.sizes m hm').2)
    have hhi := dist_triangle y (z m) x
    have hlo := dist_triangle (z m) y x
    rw [dist_comm (z m) y] at hlo
    rw [hz] at hlo hhi
    exact ⟨mem_closedBall.mpr (by linarith),by linarith,by linarith⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 hall
  exact ⟨⟨f,K,hc,hball,ha,hall.mono fun _ hm _ hy => (hm _ hy).1⟩,N,x,b,hx,hb,
    fun m hm y hy => (hN m hm y hy).2⟩

end RitzPk.RawSupply
