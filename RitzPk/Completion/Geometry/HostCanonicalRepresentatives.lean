import RitzPk.Completion.Geometry.HostAffineCompactTransport
import RitzPk.Completion.Core.AffineInsertionSubmesh

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open scoped Classical NNReal ENNReal Topology

variable {d k : ℕ} {Q : TopologicalSpace.Opens (E d)}

/-- A genuine compact Lipschitz representative has the same weak
gradient as the original H01 value class. Both graphs are placed in
H01 of the whole space solely to use its established value injectivity. -/
theorem H01_gradient_eq_compactRepresentative (u : H01 Q)
    {f : E d → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f)
    (hs : HasCompactSupport f)
    (hvalue : (H01_value Q u : E d → ℝ) =ᵐ[volume] f) :
    (H01_gradient Q u : E d → E d) =ᵐ[volume] gradient f := by
  let V : TopologicalSpace.Opens (E d) := ⊤
  have hQV : Q≤V := le_top
  have hin : tsupport f⊆(V : Set (E d)) := subset_univ _
  let v : H01 V := compactSourceH01 hf hs V hin
  have hv : (H01_value V v : E d → ℝ) =ᵐ[volume] f :=
    MemLp.coeFn_toLp (hf.continuous.memLp_of_hasCompactSupport hs)
  have he : H01_inclusion hQV u=v := by
    apply H01_value_injective V
    apply Lp.ext
    exact hvalue.trans hv.symm
  have heGradient := congrArg (H01_gradient V) he
  rw [H01_inclusion_gradient] at heGradient
  rw [heGradient]
  exact compactSourceH01_gradient_ae hf hs V hin

/-- The actual complete dual, including every cell coefficient, has a
global compact Lipschitz representative. Whole-cell matching follows
from the original weak gradient and actual polynomial mesh welding. -/
theorem exists_fullPk_compactRepresentative (M : BoundaryFittedMesh Q)
    (hQ : Bornology.IsBounded (Q : Set (E d))) (z : simplicialFullPk Q k M.complex) :
    ∃ (C : ℝ≥0) (g : E d → ℝ)
      (p : matchedLocalPk (fun _ : simplicialTopCells M.complex => k)
        (simplicialTopCellHull M.complex)),
      LipschitzWith C g ∧ HasCompactSupport g ∧ tsupport g⊆closure (Q : Set (E d)) ∧
      (H01_value Q (z : H01 Q) : E d → ℝ) =ᵐ[volume] g ∧
      (H01_gradient Q (z : H01 Q) : E d → E d) =ᵐ[volume] gradient g ∧
      ∀ i, EqOn g (p.val i).val (simplicialTopCellHull M.complex i) := by
  letI : Fintype (simplicialTopCells M.complex) :=
    (simplicialTopCells_finite M.complex M.finite_faces).fintype
  obtain ⟨p,hp⟩ := affineFullPk_matchedProbe M z
  obtain ⟨C,g,hg,hvalue,hmatch,hzero⟩ := H01_polynomial_mesh_weld Q (z : H01 Q)
    (fun _ : simplicialTopCells M.complex => k) (simplicialTopCellHull M.complex)
    (simplicialTopCellHull_isCompact M.complex) (fun _ => convex_convexHull ℝ _)
    (affineTopCell_subset_closure_interior M.complex)
    (simplicialTopCellHull_ae_cover Q M.complex M.finite_faces M.carrier_eq) p.val hp
  have hsupport : tsupport g⊆closure (Q : Set (E d)) := by
    apply closure_minimal _ isClosed_closure
    intro x hx
    by_contra hn
    exact hx (hzero hn)
  have hs : HasCompactSupport g :=
    hQ.isCompact_closure.of_isClosed_subset (isClosed_tsupport _) hsupport
  exact ⟨C,g,p,hg,hs,hsupport,hvalue,
    H01_gradient_eq_compactRepresentative (z : H01 Q) hg hs hvalue,hmatch⟩

variable {h s s₀ Cm Cz Cw Cr κ : ℝ}

/-- The given essential unit source has a genuine pointwise unit cap
on the whole ambient space. No arbitrary H01 representative is evaluated. -/
theorem canonical_source_abs_le (I : CanonicalHostInput Q k h s s₀ Cm Cz Cw Cr κ)
    (x : E d) : |I.w x|≤1 := by
  have hsup := enorm_ae_le_eLpNormEssSup (I.w : E d → ℝ)
    (volume.restrict (Q : Set (E d)))
  rw [← eLpNorm_exponent_top,I.unit] at hsup
  have hbound : ∀ᵐ y ∂volume.restrict (Q : Set (E d)), ‖I.w y‖≤1 := by
    filter_upwards [hsup] with y hy
    simpa only [toReal_enorm,ENNReal.toReal_one] using
      (ENNReal.toReal_le_toReal enorm_ne_top ENNReal.one_ne_top).mpr hy
  by_cases hx : x∈(Q : Set (E d))
  · simpa only [Real.norm_eq_abs] using
      continuous_norm_le_on_closure_of_ae_le_on_open (I.w : E d → ℝ)
        I.w.continuous Q.isOpen 1
        ((ae_restrict_iff' Q.isOpen.measurableSet).mp hbound) (subset_closure hx)
  · have hz : I.w x=0 := image_eq_zero_of_notMem_tsupport
      (fun h => hx (I.w.tsupport_subset h))
    rw [hz,abs_zero]
    norm_num

theorem exists_inserted_canonical_fields
    (I : CanonicalHostInput Q k h s s₀ Cm Cz Cw Cr κ)
    (T : MappedCell d) {L : ℝ} (hT : ClosedCellBiLipschitz T L)
    (hF : MapsTo T.forward (interior T.refCell) (interior T.cell))
    (a : E d) (A : E d ≃L[ℝ] E d) (σ : ℝ) (hσ : 0<σ)
    (hpatch : lowAffineInsertion a A σ hσ '' closure (Q : Set (E d))⊆interior T.refCell)
    (Ω : TopologicalSpace.Opens (E d)) (hΩ : interior T.cell⊆(Ω : Set (E d))) :
    ∃ (CzLip : ℝ≥0) (g : E d → ℝ)
      (p : matchedLocalPk (fun _ : simplicialTopCells I.mesh.complex => k)
        (simplicialTopCellHull I.mesh.complex)),
      LipschitzWith CzLip g ∧ HasCompactSupport g ∧ tsupport g⊆closure (Q : Set (E d)) ∧
      (H01_value Q (I.z : H01 Q) : E d → ℝ) =ᵐ[volume] g ∧
      (H01_gradient Q (I.z : H01 Q) : E d → E d) =ᵐ[volume] gradient g ∧
      (∀ i, EqOn g (p.val i).val (simplicialTopCellHull I.mesh.complex i)) ∧
      ∃ W Z : H01 Ω,
        (H01_value Ω W : E d → ℝ) =ᵐ[volume]
          compactChartPush T (affineCompactPull a A σ hσ I.w) ∧
        (H01_value Ω Z : E d → ℝ) =ᵐ[volume]
          compactChartPush T (affineCompactPull a A σ hσ g) ∧
        (H01_gradient Ω W : E d → E d) =ᵐ[volume.restrict (interior T.cell)]
          (fun x => σ⁻¹ • (fderiv ℝ T.inverse x).adjoint
            (A.toContinuousLinearMap.adjoint
              (gradient I.w ((lowAffineInsertion a A σ hσ).symm (T.inverse x))))) ∧
        (H01_gradient Ω Z : E d → E d) =ᵐ[volume.restrict (interior T.cell)]
          (fun x => σ⁻¹ • (fderiv ℝ T.inverse x).adjoint
            (A.toContinuousLinearMap.adjoint
              (gradient g ((lowAffineInsertion a A σ hσ).symm (T.inverse x))))) ∧
        ∀ x, |compactChartPush T (affineCompactPull a A σ hσ I.w) x|≤1 := by
  obtain ⟨CzLip,g,p,hg,hgs,hgin,hvalue,hgradient,hmatch⟩ :=
    exists_fullPk_compactRepresentative I.mesh I.bounded I.z
  obtain ⟨CwLip,hw⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    I.w.hasCompactSupport I.w.contDiff (by simp)
  have hwin : tsupport (I.w : E d → ℝ)⊆closure (Q : Set (E d)) :=
    I.w.tsupport_subset.trans subset_closure
  let W := insertedChartH01 T hT hF a A σ hσ hpatch hw I.w.hasCompactSupport hwin Ω hΩ
  let Z := insertedChartH01 T hT hF a A σ hσ hpatch hg hgs hgin Ω hΩ
  refine ⟨CzLip,g,p,hg,hgs,hgin,hvalue,hgradient,hmatch,W,Z,?_,?_,?_,?_,?_⟩
  · exact insertedChartH01_value_ae T hT hF a A σ hσ hpatch hw I.w.hasCompactSupport hwin Ω hΩ
  · exact insertedChartH01_value_ae T hT hF a A σ hσ hpatch hg hgs hgin Ω hΩ
  · exact insertedChartH01_gradient_ae T hT hF a A σ hσ hpatch hw I.w.hasCompactSupport hwin Ω hΩ
  · exact insertedChartH01_gradient_ae T hT hF a A σ hσ hpatch hg hgs hgin Ω hΩ
  · intro x
    exact compactChartPush_abs_le T _ zero_le_one
      (fun y => canonical_source_abs_le I ((lowAffineInsertion a A σ hσ).symm y)) x

end RitzPk.Completion.Geometry.Host
