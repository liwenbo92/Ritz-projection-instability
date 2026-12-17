import RitzPk.CuspPowerGauge
import RitzPk.Completion.Public.DomainRefinements

noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter Metric Completion Completion.Public
open scoped Topology

namespace Cusp

theorem radial_no_coarse (n : ℕ) {p : ℝ} (hp : 1 < p) :
    ¬ Nonempty (CoarseBoundaryInnerMeshes (radial n p hp)) :=
  fun h => radial_no_corkscrews n hp
    ((G13_corkscrew_iff_coarse_meshes (by omega) (radial_bounded n hp)
      (radial_nonempty n hp)).mpr h)

/-- Two constants chosen before the degree and grading. The error is
measured between the actual two frontiers in the ambient Euclidean metric. -/
def SharpInnerInstability {d : ℕ} (Ω : TopologicalSpace.Opens (E d))
    (hd : 2 ≤ d) (α : ℝ) : Prop :=
  ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ k : ℕ, 1 ≤ k → ∀ ell : ℝ, 0 < ell →
    ∃ A : ℝ, 0 < A ∧ StrongTheorem Ω k hd .nonnegative ell (fun C Λ ν F =>
      ∃ _X : ClearanceClockExtras k hd C ell Λ ν A F, ∀ᶠ J in atTop,
        b * (F.stage J).maximum^α ≤ hausdorffDist
          (frontier ((F.stage J).trial.D : Set (E d))) (frontier (Ω : Set (E d))) ∧
        hausdorffDist (frontier ((F.stage J).trial.D : Set (E d))) (frontier (Ω : Set (E d))) ≤
          B * (F.stage J).maximum^α)

theorem sharp_inner {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} (hd : 2 ≤ d)
    (hb : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    {α Cg δ : ℝ} (hC : 0 < Cg) (hδ : 0 < δ)
    (hg : ∀ t : ℝ, 0 < t → t < δ →
      t^α ≤ thicknessGauge Ω t ∧ thicknessGauge Ω t ≤ Cg*t^α) :
    SharpInnerInstability Ω hd α := by
  let D := Real.sqrt (d:ℝ)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hD : 0 < D := Real.sqrt_pos.mpr hd'
  refine ⟨(1/D)^α,Cg*((1+D)/D)^α,by positivity,by positivity,?_⟩
  intro k hk ell hell
  obtain ⟨A,hA,C,hfamily⟩ := G13 hd k hk Ω hb hne ell hell
  refine ⟨A,hA,C,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,⟨X⟩⟩ := hfamily Λ ν hΛ hν
  refine ⟨F,X,?_⟩
  have hsmall : ∀ᶠ J in atTop, X.cubeSide J < δ :=
    X.cubeSide_tends.eventually (gt_mem_nhds hδ)
  have hupper := clearance_rate_from_gauge X (fun t => t^α) Cg δ hδ
    (fun t ht ht' => (hg t ht ht').2)
  filter_upwards [hsmall,hupper,eventually_ge_atTop 1] with J hJ hU hj
  have hH : 0 < (F.stage J).maximum := by
    rw [X.actualMaximum]
    exact mul_pos hD (X.cubeSide_pos J)
  constructor
  · apply le_trans _ (X.gauge J hj).1
    rw [← Real.mul_rpow (by positivity : 0 ≤ 1/D) hH.le,
      show 1/D*(F.stage J).maximum = X.cubeSide J from by
        rw [clearance_cubeSide_eq]; unfold D; ring]
    exact (hg _ (X.cubeSide_pos J) hJ).1
  · rw [mul_assoc,← Real.mul_rpow (by positivity : 0 ≤ (1+D)/D) hH.le,
      show (1+D)/D*(F.stage J).maximum = (1+D)*X.cubeSide J from by
        rw [clearance_cubeSide_eq]; unfold D; ring]
    exact hU

end Cusp

theorem strongInstabilityPowerCusp (n : ℕ) (p : ℝ) (hp : 1 < p) :
    Cusp.SharpInnerInstability (Cusp.radial n p hp) (by omega) (1/p) := by
  obtain ⟨C,δ,hC,hδ,hg⟩ := Cusp.radial_gauge n hp
  exact Cusp.sharp_inner _ (Cusp.radial_bounded n hp) (Cusp.radial_nonempty n hp)
    hC hδ (fun t ht ht' => (hg t ht ht').2)

end RitzPk
