import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

/-!
Uniform inward steps from actual scalar calculus on a compact set.

The compact tube argument supplies one time interval on which all physical rays
remain in the open differentiability region and have strictly negative scalar
derivative. The final theorem applies the real mean-value theorem. No tubular
neighborhood, geometric normal field, or meshing conclusion is an input.
-/

set_option autoImplicit false
open Set Metric Filter Topology

namespace RitzMain.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuity of the actual derivative and direction field makes strict
directional negativity uniform on a compact set, for a two-sided small time
interval. Only the direction field restricted to the compact set must be continuous. -/
theorem exists_uniform_negative_ray_derivative
    {F : E → ℝ} {V : E → E} {U S : Set E}
    (hU : IsOpen U) (hS : IsCompact S) (hSU : S ⊆ U)
    (hDF : ContinuousOn (fderiv ℝ F) U) (hV : ContinuousOn V S)
    (hneg : ∀ x ∈ S, (fderiv ℝ F x) (V x) < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, ∀ t : ℝ, |t| ≤ δ →
      x + t • V x ∈ U ∧ (fderiv ℝ F (x + t • V x)) (V x) < 0 := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hVres : Continuous (fun x : S => V (x : E)) :=
    continuousOn_iff_continuous_restrict.mp hV
  let P : S × ℝ → E × E := fun p => ((p.1 : E) + p.2 • V p.1, V p.1)
  have hP : Continuous P := by
    exact ((continuous_subtype_val.comp continuous_fst).add
      (continuous_snd.smul (hVres.comp continuous_fst))).prodMk
        (hVres.comp continuous_fst)
  let good : Set (E × E) := (U ×ˢ univ) ∩
    (fun p : E × E => (fderiv ℝ F p.1) p.2) ⁻¹' Iio 0
  have heval : ContinuousOn (fun p : E × E => (fderiv ℝ F p.1) p.2) (U ×ˢ univ) :=
    (hDF.comp continuous_fst.continuousOn (fun _ hp => hp.1)).clm_apply
      continuous_snd.continuousOn
  have hgood : IsOpen good :=
    heval.isOpen_inter_preimage (hU.prod isOpen_univ) isOpen_Iio
  have hbase : (univ : Set S) ×ˢ ({0} : Set ℝ) ⊆ P ⁻¹' good := by
    rintro ⟨x, t⟩ ⟨_, ht⟩
    have ht0 : t = 0 := mem_singleton_iff.mp ht
    subst t
    change (((x : E) + 0 • V x ∈ U) ∧ V x ∈ univ) ∧
      (fderiv ℝ F ((x : E) + 0 • V x)) (V x) < 0
    simpa only [zero_smul, add_zero, mem_univ, and_true] using
      And.intro (hSU x.property) (hneg x x.property)
  obtain ⟨A, B, _hA, hB, hSA, h0B, hAB⟩ :=
    generalized_tube_lemma (isCompact_univ : IsCompact (univ : Set S))
      (isCompact_singleton : IsCompact ({0} : Set ℝ)) (hgood.preimage hP) hbase
  have hB0 : B ∈ 𝓝 (0 : ℝ) := hB.mem_nhds (h0B (mem_singleton 0))
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.mp hB0
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro x hx t ht
  let xs : S := ⟨x, hx⟩
  have htB : t ∈ B := hεB (by
    rw [mem_ball, Real.dist_eq, sub_zero]
    exact ht.trans_lt (half_lt_self hε))
  have hpair : (xs, t) ∈ P ⁻¹' good := hAB ⟨hSA (mem_univ xs), htB⟩
  change ((x + t • V x ∈ U) ∧ V x ∈ univ) ∧
    (fderiv ℝ F (x + t • V x)) (V x) < 0 at hpair
  exact ⟨hpair.1.1, hpair.2⟩

/-- A C1 scalar defining function strictly decreases along one common positive
time interval at every point of a compact zero set. The derivatives and signs
are those of the actual scalar function. No finite-dimensional assumption is
needed after compactness is supplied. -/
theorem exists_uniform_descent_time
    {F : E → ℝ} {V : E → E} {U S : Set E}
    (hU : IsOpen U) (hS : IsCompact S) (hSU : S ⊆ U)
    (hF : ContDiffOn ℝ 1 F U) (hV : ContinuousOn V S)
    (hzero : ∀ x ∈ S, F x = 0)
    (hneg : ∀ x ∈ S, (fderiv ℝ F x) (V x) < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, ∀ t : ℝ, 0 < t → t ≤ δ →
      x + t • V x ∈ U ∧ F (x + t • V x) < 0 := by
  have hDF : ContinuousOn (fderiv ℝ F) U :=
    hF.continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨δ, hδ, hstep⟩ := exists_uniform_negative_ray_derivative hU hS hSU hDF hV hneg
  refine ⟨δ, hδ, ?_⟩
  intro x hx t ht htδ
  have hsmall (r : ℝ) (hr : r ∈ Icc (0 : ℝ) δ) :
      x + r • V x ∈ U ∧ (fderiv ℝ F (x + r • V x)) (V x) < 0 :=
    hstep x hx r (by simpa only [abs_of_nonneg hr.1] using hr.2)
  have hray (r : ℝ) (hr : r ∈ Icc (0 : ℝ) δ) :
      HasDerivAt (fun q : ℝ => F (x + q • V x))
        ((fderiv ℝ F (x + r • V x)) (V x)) r := by
    have hdiff : DifferentiableAt ℝ F (x + r • V x) :=
      (hF.contDiffAt (hU.mem_nhds (hsmall r hr).1)).differentiableAt one_ne_zero
    have haffine : HasDerivAt (fun q : ℝ => x + q • V x) (V x) r := by
      simpa only [one_smul, id_eq] using!
        ((hasDerivAt_id r).smul_const (V x)).const_add x
    simpa only [Function.comp_def] using! hdiff.hasFDerivAt.comp_hasDerivAt r haffine
  have hcont : ContinuousOn (fun q : ℝ => F (x + q • V x)) (Icc (0 : ℝ) δ) :=
    fun r hr => (hray r hr).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn (fun q : ℝ => F (x + q • V x)) (Icc (0 : ℝ) δ) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont
    intro r hr
    rw [(hray r (interior_subset hr)).deriv]
    exact (hsmall r (interior_subset hr)).2
  have hlt : F (x + t • V x) < F x := by
    simpa only [zero_smul, add_zero] using
      hanti (show (0 : ℝ) ∈ Icc (0 : ℝ) δ from ⟨le_rfl, hδ.le⟩) ⟨ht.le, htδ⟩ ht
  exact ⟨(hsmall t ⟨ht.le, htδ⟩).1, hlt.trans_eq (hzero x hx)⟩

end RitzMain.Geometry
