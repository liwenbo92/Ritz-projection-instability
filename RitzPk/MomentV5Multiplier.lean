import RitzPk.RadialV5Green
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace RitzPk.PlanarV5
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open scoped Classical ENNReal Topology
local notation "V" => E 2
local notation "P" => V →ᵃ[ℝ] ℝ
variable {Ω : TopologicalSpace.Opens V}
open LocalEnergy Completion

variable {U W Y : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (hΩ : Bornology.IsBounded (Ω : Set V)) {f : V → U} (hf : Continuous f)

omit [NormedSpace ℝ U] in
include hΩ hf in
theorem coeff_mem : MemLp ((Ω : Set V).indicator f) ∞ volume := by
  obtain ⟨b,hb⟩ := (hΩ.isCompact_closure.image hf).isBounded.exists_norm_le
  apply memLp_top_of_bound (hf.aestronglyMeasurable.indicator Ω.isOpen.measurableSet) (max b 0)
  apply Eventually.of_forall
  intro x
  by_cases h : x ∈ Ω
  · rw [indicator_of_mem h]
    exact le_max_of_le_left (hb _ ⟨x,subset_closure h,rfl⟩)
  simp [indicator_of_notMem h]

def mult (B : U →L[ℝ] W →L[ℝ] Y) :
    Lp W 2 (volume : Measure V) →L[ℝ] Lp Y 2 (volume : Measure V) :=
  B.holderL volume ∞ 2 2 ((coeff_mem hΩ hf).toLp _)

theorem mult_ae (B : U →L[ℝ] W →L[ℝ] Y) (v : Lp W 2 (volume : Measure V))
    (hv : ∀ᵐ x ∂volume, x ∉ (Ω : Set V) → v x = 0) :
    mult hΩ hf B v =ᵐ[volume] fun x => B (f x) (v x) := by
  apply (B.coeFn_holder (r:=2) ((coeff_mem hΩ hf).toLp _) v).trans
  filter_upwards [(coeff_mem hΩ hf).coeFn_toLp,hv] with x hx hy
  rw [hx]
  by_cases h : x ∈ Ω
  · rw [indicator_of_mem h]
  simp [hy h]

end RitzPk.PlanarV5
