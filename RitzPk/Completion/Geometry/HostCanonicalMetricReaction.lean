import RitzPk.Completion.Geometry.HostCanonicalFreeBounds
import RitzPk.Completion.Geometry.HostPairingPerturbation

/-!
# Low-branch reaction for every actual matched canonical polynomial field

The original CanonicalHostInput.fullReaction is consumed on its exact
mesh and full tuple. The coefficient error is genuinely L2. The inverse
constant is derived from actual shape and attained minimum diameter;
the h inverse factor cancels the h in the metric error. The dual remains
the original I.z, and no zero boundary condition is imposed on the probe.

Cell indicators are used only for integration and L2 representatives.
No derivative of an indicator or false global H01 realization is used.
The remaining low-branch tasks are geometric transport and completion
on the physical host, including the actual collar and smooth source.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped Classical BigOperators ENNReal

variable {d k : ℕ} {Q : TopologicalSpace.Opens (E d)}

section CellPairing
variable (Msh : BoundaryFittedMesh Q)

local instance canonicalReactionTopFintype : Fintype (simplicialTopCells Msh.complex) :=
  (simplicialTopCells_finite _ Msh.finite_faces).fintype

/-- Actual compact-cell gradients have an L2 indicator representative.
The compact bound is only an integrability proof, not the uniform
inverse estimate subsequently used for the reaction constant. -/
theorem polynomial_cell_gradient_memLp (i : simplicialTopCells Msh.complex)
    (p : totalDegreeSpace d k) :
    MemLp ((simplicialTopCellHull Msh.complex i).indicator (gradient p.val))
      2 (volume : Measure (E d)) := by
  let S := simplicialTopCellHull Msh.complex i
  have hS := simplicialTopCellHull_isCompact Msh.complex i
  apply (memLp_indicator_iff_restrict hS.measurableSet).mpr
  letI : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
  obtain ⟨A,hA⟩ := hS.exists_bound_of_continuousOn
    (polynomialGradient_continuous p.property).continuousOn
  apply MemLp.of_bound (polynomialGradient_continuous p.property).aestronglyMeasurable A
  filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
  exact hA x hx

/-- This identity is the literal original fullReaction cell sum. The
outside-Q equality follows from the dual's existing zero extension. -/
theorem canonical_cell_pairing_eq_sum
    (p : matchedLocalPk (fun _ : simplicialTopCells Msh.complex => k)
      (simplicialTopCellHull Msh.complex)) (z : H01 Q) :
    (∫ x in (Q : Set (E d)), inner ℝ (canonicalCellGradient Msh p x)
      (H01_gradient Q z x)) =
      ∑ i, ∫ x in simplicialTopCellHull Msh.complex i,
        inner ℝ (gradient (p.val i).val x) (H01_gradient Q z x) := by
  have hi (i : simplicialTopCells Msh.complex) : Integrable
      (fun x => inner ℝ ((simplicialTopCellHull Msh.complex i).indicator
        (gradient (p.val i).val) x) (H01_gradient Q z x)) volume := by
    let hmem := polynomial_cell_gradient_memLp Msh i (p.val i)
    apply (L2.integrable_inner (𝕜 := ℝ) (hmem.toLp _) (H01_gradient Q z)).congr
    filter_upwards [MemLp.coeFn_toLp hmem] with x hx
    rw [hx]
  have hQ : (∫ x in (Q : Set (E d)), inner ℝ (canonicalCellGradient Msh p x)
      (H01_gradient Q z x)) =
      ∫ x, inner ℝ (canonicalCellGradient Msh p x) (H01_gradient Q z x) := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [(H01_zero_outside Q z.property).2] with x hx hxQ
    rw [show H01_gradient Q z x = 0 from hx hxQ,inner_zero_right]
  rw [hQ]
  simp_rw [canonicalCellGradient,sum_inner]
  rw [integral_finset_sum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _=∫ x, (simplicialTopCellHull Msh.complex i).indicator
        (fun x => inner ℝ (gradient (p.val i).val x) (H01_gradient Q z x)) x := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => by
        by_cases hx : x∈simplicialTopCellHull Msh.complex i
        · simp only [indicator_of_mem hx]
        · simp only [indicator_of_notMem hx,inner_zero_left])
    _=_ := integral_indicator (simplicialTopCellHull_measurableSet Msh.complex i)

end CellPairing

private theorem canonical_metric_bound_of_gradient {d : ℕ}
    (Q : TopologicalSpace.Opens (E d)) (z : H01 Q)
    {h Cinv M Cr Cz δ : ℝ} (hh : 0 < h) (hCinv : 0 < Cinv) (hM : 0 ≤ M)
    (hδ : 0 ≤ δ) (henergy : ‖H01_gradient Q z‖ ≤ Cz)
    (B : E d → E d →L[ℝ] E d)
    (hB : MemLp (fun x => B x-ContinuousLinearMap.id ℝ (E d)) 2
        (volume.restrict (Q : Set (E d))))
    (herror : ‖hB.toLp (fun x => B x-ContinuousLinearMap.id ℝ (E d))‖≤δ*h)
    (f : E d → E d) (hm : MemLp f 2 (volume.restrict (Q : Set (E d))))
    (hfg : ∀ᵐ x ∂volume.restrict (Q : Set (E d)), ‖f x‖≤(Cinv/h)*M)
    (hbase : |∫ x in (Q : Set (E d)), inner ℝ (f x) (H01_gradient Q z x)| ≤ Cr*M) :
    IntegrableOn (fun x => inner ℝ (B x (f x)) (H01_gradient Q z x)) (Q : Set (E d)) volume ∧
      |∫ x in (Q : Set (E d)), inner ℝ (B x (f x)) (H01_gradient Q z x)|≤(Cr+Cinv*δ*Cz)*M := by
  let g : Lp (E d) 2 (volume.restrict (Q : Set (E d))) :=
    hm.toLp (f)
  let gz := restrictL2 (Q : Set (E d)) (H01_gradient Q z)
  have hg : g =ᵐ[volume.restrict (Q : Set (E d))] f :=
    MemLp.coeFn_toLp hm
  have hgz : gz =ᵐ[volume.restrict (Q : Set (E d))] H01_gradient Q z :=
    restrictL2_coeFn _ _
  have hgBound : ∀ᵐ x ∂volume.restrict (Q : Set (E d)), ‖g x‖≤(Cinv/h)*M := by
    filter_upwards [hg,hfg] with x hx hb
    simpa only [hx] using hb
  have hA : 0≤(Cinv/h)*M := mul_nonneg (div_nonneg hCinv.le hh.le) hM
  obtain ⟨hi,hpert⟩ := weighted_pair_error_le B hB g gz hA hgBound
  have hw : (fun x => inner ℝ (B x (g x)) (gz x)) =ᵐ[
      volume.restrict (Q : Set (E d))]
      (fun x => inner ℝ (B x (f x)) (H01_gradient Q z x)) := by
    filter_upwards [hg,hgz] with x hx hy
    rw [hx,hy]
  have hb : (fun x => inner ℝ (g x) (gz x)) =ᵐ[
      volume.restrict (Q : Set (E d))]
      (fun x => inner ℝ (f x) (H01_gradient Q z x)) := by
    filter_upwards [hg,hgz] with x hx hy
    rw [hx,hy]
  rw [integral_congr_ae hw,integral_congr_ae hb] at hpert
  have hn : ‖gz‖=‖H01_gradient Q z‖ := h01_restricted_gradient_norm z
  rw [hn] at hpert
  have herrorBound : ((Cinv/h)*M)*‖hB.toLp
      (fun x => B x-ContinuousLinearMap.id ℝ (E d))‖*‖H01_gradient Q z‖≤
      (Cinv*δ*Cz)*M := by
    calc
      _≤((Cinv/h)*M)*(δ*h)*‖H01_gradient Q z‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left herror hA) (norm_nonneg _)
      _≤((Cinv/h)*M)*(δ*h)*Cz := mul_le_mul_of_nonneg_left henergy
        (mul_nonneg hA (mul_nonneg hδ hh.le))
      _=(Cinv*δ*Cz)*M := by field_simp [hh.ne'] <;> ring
  refine ⟨hi.congr hw,?_⟩
  have ht := abs_add_le ( (∫ x in (Q : Set (E d)),
      inner ℝ (B x (f x)) (H01_gradient Q z x))-
      (∫ x in (Q : Set (E d)),
        inner ℝ (f x) (H01_gradient Q z x)))
    (∫ x in (Q : Set (E d)),
      inner ℝ (f x) (H01_gradient Q z x))
  rw [sub_add_cancel] at ht
  exact ht.trans ((add_le_add (hpert.trans herrorBound) hbase).trans_eq (by ring))

/-- Actual complete free polynomial reaction under an L2 metric error.
The constant and all geometric input parameters precede the actual mesh
and the arbitrarily small input scale. No boundary trace restriction is
added to the matched tuple. -/
theorem exists_canonical_metric_reaction_bound (d k : ℕ) (hk : 1≤k)
    (Cm κ : ℝ) (hCm : 0<Cm) (hκ : 0<κ) :
    ∃ Cinv : ℝ, 0<Cinv ∧ ∀ (Q : TopologicalSpace.Opens (E d))
      (h s s₀ Cz Cw Cr : ℝ) (I : CanonicalHostInput Q k h s s₀ Cm Cz Cw Cr κ)
      (B : E d → E d →L[ℝ] E d)
      (hB : MemLp (fun x => B x-ContinuousLinearMap.id ℝ (E d)) 2
        (volume.restrict (Q : Set (E d)))) (δ : ℝ), 0≤δ →
      ‖hB.toLp (fun x => B x-ContinuousLinearMap.id ℝ (E d))‖≤δ*h →
      ∀ (p : matchedLocalPk (fun _ : simplicialTopCells I.mesh.complex => k)
        (simplicialTopCellHull I.mesh.complex)) (M : ℝ), 0≤M →
      (∀ i x, x∈simplicialTopCellHull I.mesh.complex i → |(p.val i).val x|≤M) →
      IntegrableOn (fun x => inner ℝ (B x (canonicalCellGradient I.mesh p x))
        (H01_gradient Q I.z x)) (Q : Set (E d)) volume ∧
      |∫ x in (Q : Set (E d)), inner ℝ (B x (canonicalCellGradient I.mesh p x))
        (H01_gradient Q I.z x)|≤(Cr+Cinv*δ*Cz)*M := by
  obtain ⟨Cinv,hCinv,hbound⟩ :=
    exists_canonical_polynomial_gradient_constant d k hk Cm κ hCm hκ
  refine ⟨Cinv,hCinv,?_⟩
  intro Q h s s₀ Cz Cw Cr I B hB δ hδ herror p M hM hp
  letI : Fintype (simplicialTopCells I.mesh.complex) :=
    (simplicialTopCells_finite _ I.mesh.finite_faces).fintype
  have hpg : ∀ i x, x∈simplicialTopCellHull I.mesh.complex i →
      ‖gradient (p.val i).val x‖≤(Cinv/h)*M :=
    fun i => hbound Q h s s₀ Cz Cw Cr I i (p.val i) M hM (hp i)
  let hm := canonicalCellGradient_memLp I.mesh I.bounded p hpg
  have hbase : |∫ x in (Q : Set (E d)),
      inner ℝ (canonicalCellGradient I.mesh p x) (H01_gradient Q I.z x)|≤Cr*M := by
    rw [canonical_cell_pairing_eq_sum I.mesh p I.z]
    exact I.fullReaction p M hM hp
  exact canonical_metric_bound_of_gradient Q I.z I.hPos hCinv hM hδ I.dualEnergy B hB
    herror (canonicalCellGradient I.mesh p) hm (canonicalCellGradient_ae_bound I.mesh p hpg) hbase

end RitzPk.Completion.Geometry.Host
