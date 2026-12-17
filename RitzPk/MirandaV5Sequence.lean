import RitzPk.MirandaV5Weak
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace RitzPk.PlanarV5.Regular
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory Metric InnerProductSpace
open scoped Classical Topology Distributions ContDiff ENNReal
local notation "V" => E 2
local notation "B" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => RitzPk.directional
local notation "lap" => RitzPk.polynomialLaplacian
variable {Ω : TopologicalSpace.Opens V} {f g : V → ℝ} {x : V}

namespace Polygon
variable {ι : Type} (P : Polygon Ω ι) {h : ℝ}
local notation "K" => closure (Ω : Set V)

variable {F : V → V}
local notation "e₀" => B (0 : Fin 2)
local notation "e₁" => B (1 : Fin 2)
local notation "μ" => volume.restrict (Ω : Set V)

structure SmoothData (Ω : TopologicalSpace.Opens V) where
  f : V → ℝ
  smooth : ContDiff ℝ ∞ f
  trace : ZeroTrace Ω f
  u : H01 Ω
  value : H01_value Ω u =ᵐ[volume.restrict (Ω : Set V)] f
  grad : H01_gradient Ω u =ᵐ[volume.restrict (Ω : Set V)] gradient f
  rhs : Lp ℝ 2 (volume.restrict (Ω : Set V))
  rhs_eq : rhs =ᵐ[volume.restrict (Ω : Set V)] lap f

variable [Fintype ι] [Nonempty ι]
include P in
theorem sequence {u : H01 Ω} {g : Lp ℝ 2 μ} (hu : Solves u g) :
    ∃ s : ℕ → SmoothData Ω, Tendsto (fun n => (s n).rhs) atTop (𝓝 (-g)) ∧
      Tendsto (fun n => H01_gradient Ω (s n).u) atTop (𝓝 (H01_gradient Ω u)) ∧
      Tendsto (fun n => H01_value Ω (s n).u) atTop (𝓝 (H01_value Ω u)) := by
  have he : -g ∈ closure (imageSpace Ω : Set (Lp ℝ 2 μ)) := by
    rw [← Submodule.topologicalClosure_coe,P.dense]
    exact Submodule.mem_top
  obtain ⟨q,hq,hlim⟩ := mem_closure_iff_seq_limit.mp he
  have hex (n : ℕ) : ∃ s : SmoothData Ω, s.rhs = q n := by
    obtain ⟨f,hf,ht,hv⟩ := hq n
    obtain ⟨v,ha,hb⟩ := P.lift hf ht
    exact ⟨⟨f,hf,ht,v,ha,hb,q n,hv⟩,rfl⟩
  choose s hs using hex
  have hr : Tendsto (fun n => (s n).rhs) atTop (𝓝 (-g)) := by
    simp_rw [hs]; exact hlim
  obtain ⟨C,_,hC⟩ := P.continuous_solve
  have hd : Tendsto (fun n => -(s n).rhs) atTop (𝓝 g) := by simpa using hr.neg
  have hg : Tendsto (fun n => H01_gradient Ω (s n).u) atTop (𝓝 (H01_gradient Ω u)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => hC _ _ _ _
      (smooth_solves (s n).smooth _ (s n).rhs_eq (s n).grad) hu) ?_
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hd).const_mul C
  obtain ⟨A,_,hA⟩ := exists_H01_poincare (by decide) Ω (P.compact.isBounded.subset subset_closure)
  refine ⟨s,hr,hg,?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hle (n : ℕ) : ‖H01_value Ω (s n).u - H01_value Ω u‖ ≤
      A * ‖H01_gradient Ω (s n).u - H01_gradient Ω u‖ := by
    simpa only [map_sub] using hA ((s n).u-u)
  exact squeeze_zero (fun n => norm_nonneg _) hle
    (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hg).const_mul A)

end Polygon

end RitzPk.PlanarV5.Regular
