import RitzPk.PolyV5Orthogonal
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

namespace Polygon
variable {ι : Type} (P : Polygon Ω ι) {h : ℝ}
local notation "K" => closure (Ω : Set V)

local notation "μ" => volume.restrict (Ω : Set V)

/-- The actual Dirichlet Laplacian image, with equality in the restricted L² space. -/
def imageSpace (Ω : TopologicalSpace.Opens V) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set V))) where
  carrier := {u | ∃ f, ContDiff ℝ ∞ f ∧ ZeroTrace Ω f ∧ u =ᵐ[volume.restrict (Ω : Set V)] lap f}
  zero_mem' := by
    refine ⟨0,contDiff_const,fun _ _ _ => rfl,?_⟩
    simpa using Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set V))
  add_mem' := by
    rintro u v ⟨f,hf,ht,hu⟩ ⟨g,hg,hs,hv⟩
    refine ⟨f+g,hf.add hg,fun y hy hn => by simp [ht y hy hn,hs y hy hn],?_⟩
    rw [lap_add hf hg]
    exact (Lp.coeFn_add u v).trans (hu.add hv)
  smul_mem' := by
    rintro a u ⟨f,hf,ht,hu⟩
    refine ⟨a • f,contDiff_const.smul hf,fun y hy hn => by simp [ht y hy hn],?_⟩
    rw [lap_scale hf]
    exact (Lp.coeFn_smul a u).trans (hu.const_smul a)

theorem lap_cont (hf : ContDiff ℝ ∞ f) : Continuous (lap f) := by
  rw [show lap f = fun y => ∑ i, D (B i) (D (B i) f) y by
    ext; simp [polynomialLaplacian,basisLaplacian]]
  exact continuous_finsetSum _ (fun _ _ => (smoothD (smoothD hf _) _).continuous)

include P in
theorem lap_mem (hf : ContDiff ℝ ∞ f) : MemLp (lap f) 2 μ := by
  rw [memLp_two_iff_integrable_sq (lap_cont hf).aestronglyMeasurable]
  exact (((lap_cont hf).pow 2).continuousOn.integrableOn_compact P.compact).mono_set subset_closure

variable [Fintype ι] [Nonempty ι]
include P in
theorem dense : (imageSpace Ω).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff,eq_bot_iff]
  intro u hu
  rw [Submodule.mem_orthogonal] at hu
  let w := (Ω : Set V).indicator (u : V → ℝ)
  have hm := Ω.isOpen.measurableSet
  have hw : MemLp w 2 volume := (memLp_indicator_iff_restrict hm).mpr (Lp.memLp u)
  have hnull : w =ᵐ[volume] 0 := by
    apply P.orthogonal_zero (hw.locallyIntegrable (by norm_num)) hw.integrable_sq
    · exact Eventually.of_forall fun x hx => indicator_of_notMem hx _
    intro f hf ht
    have hL := P.lap_mem hf
    have ho := hu (hL.toLp _) ⟨f,hf,ht,hL.coeFn_toLp⟩
    rw [L2.inner_def] at ho
    have he : (fun y => w y * lap f y) =
        (Ω : Set V).indicator (fun y => u y * lap f y) := by
      ext y
      by_cases hy : y ∈ Ω <;> simp [w,hy]
    rw [he,integral_indicator hm,← ho]
    apply integral_congr_ae
    filter_upwards [hL.coeFn_toLp] with y hy
    rw [hy,Real.inner_apply,mul_comm]
  apply (Submodule.mem_bot ℝ).mpr
  apply Lp.ext
  filter_upwards [ae_restrict_of_ae hnull,ae_restrict_mem hm,Lp.coeFn_zero ℝ 2 μ] with y hy ho hz
  exact (show u y = 0 by simpa [w,ho] using hy).trans hz.symm

include P in
theorem approximate (u : Lp ℝ 2 μ) {ε : ℝ} (he : 0 < ε) :
    ∃ (f : V → ℝ) (v : Lp ℝ 2 μ), ContDiff ℝ ∞ f ∧ ZeroTrace Ω f ∧
      v =ᵐ[μ] lap f ∧ ‖u-v‖ < ε := by
  have hu : u ∈ closure (imageSpace Ω : Set (Lp ℝ 2 μ)) := by
    rw [← Submodule.topologicalClosure_coe,P.dense]
    exact Submodule.mem_top
  obtain ⟨v,⟨f,hf,ht,hv⟩,hd⟩ := Metric.mem_closure_iff.mp hu ε he
  exact ⟨f,v,hf,ht,hv,by rwa [← dist_eq_norm]⟩

end Polygon

end RitzPk.PlanarV5.Regular
