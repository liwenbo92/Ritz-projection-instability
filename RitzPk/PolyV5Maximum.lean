import RitzPk.PolyV5Trace
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic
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
theorem second_nonpos {p : V → ℝ}
    (hp : ContDiff ℝ ∞ p) (x v : V) (hm : IsLocalMax p x) :
    directional v (directional v p) x ≤ 0 := by
  let L : ℝ → V := fun t => x+t • v
  have hL (t : ℝ) : HasDerivAt L v t := by
    simpa [L] using ((hasDerivAt_id' t).smul_const v).const_add x
  have hp₁ := smoothD hp v
  have hp₂ := smoothD hp₁ v
  have hd (t : ℝ) : HasDerivAt (p ∘ L) (directional v p (L t)) t :=
    ((hp).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hL t)
  have hd₂ (t : ℝ) : HasDerivAt (directional v p ∘ L)
      (directional v (directional v p) (L t)) t :=
    ((hp₁).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hL t)
  have hc := (hp₂).continuous.comp
    (continuous_const.add (continuous_id.smul continuous_const) : Continuous L)
  have hm' : IsLocalMax (p ∘ L) 0 := by
    have ht : Tendsto L (𝓝 0) (𝓝 x) := by
      simpa [L] using (hL 0).continuousAt.tendsto
    filter_upwards [ht.eventually hm] with t ht'
    simpa [L,Function.comp_def] using ht'
  have h := second_nonpos_at_local_max (p ∘ L) (directional v p ∘ L)
    (directional v (directional v p) ∘ L) 0 hd hd₂ hc hm'
  simpa [L,Function.comp_def] using h

theorem maximum {K : Set V} (hc : IsCompact K) (hf : ContDiff ℝ ∞ f)
    (h : ∀ y ∈ K, 0 < f y → y ∈ interior K ∧ 0 < lap f y) :
    ∀ y ∈ K, f y ≤ 0 := by
  intro y hy
  by_contra! hpos
  obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn ⟨y,hy⟩ hf.continuous.continuousOn
  obtain ⟨hi,hp⟩ := h x hx (hpos.trans_le (hm hy))
  have hl : IsLocalMax f x := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hi] with t ht
    exact hm ht
  unfold polynomialLaplacian basisLaplacian at hp
  rw [Finset.sum_apply] at hp
  exact hp.not_ge (Finset.sum_nonpos fun i _ => second_nonpos hf x _ hl)

end RitzPk.PlanarV5.Regular
