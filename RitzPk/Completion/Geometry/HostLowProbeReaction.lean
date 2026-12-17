import RitzPk.Completion.Geometry.HostLowProbePairing

/-!
# Physical low-H10 reaction for the actual full free mapped space

The constant is chosen from the canonical all-mode inverse estimate
BEFORE the input scale, signal, chart, completion mesh, or probe. Actual
outer free probes are localized, pulled back to complete matched
polynomial tuples, and paired with the SAME entire physical scaled dual.
The L2 metric error is still `delta*h`; the actual canonical inverse
factor is `Cinv/h`. The physical reaction constant is therefore exactly
`Cr + Cinv*delta*Cz`, independent of all auxiliary representative bounds.

The remaining inputs are literal inserted-core geometry and the actual
physical dual value formula produced by HostLowPhysicalConstruction.
There is no physical reaction or completion hypothesis.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open scoped Classical NNReal ENNReal BigOperators

/-- Complete actual free-reaction producer. The displayed L2 coefficient
norm is the genuine error on the actual selected inserted patch. -/
theorem exists_lowProbe_physical_reaction_constant (d k : ℕ) (hd : 2≤d) (hk : 1≤k)
    (Cm κ : ℝ) (hCm : 0<Cm) (hκ : 0<κ) :
    ∃ Cinv : ℝ, 0<Cinv ∧ ∀ (Q D : TopologicalSpace.Opens (E d))
      (h s s₀ Cz Cw Cr : ℝ) (I : CanonicalHostInput Q k h s s₀ Cm Cz Cw Cr κ)
      (R : FixedRealization D) (T : MappedCell d) (L : ℝ)
      (hT : ClosedCellBiLipschitz T L) (hConvex : Convex ℝ T.refCell)
      (hF : MapsTo T.forward (interior T.refCell) (interior T.cell))
      (hD : interior T.cell⊆(D : Set (E d)))
      (a : E d) (A : E d ≃L[ℝ] E d) (σ : ℝ) (hσ : 0<σ)
      (parent : simplicialTopCells I.mesh.complex → Fin R.mesh.n),
      (∀ j, BijOn (lowAffineInsertion a A σ hσ)
        (simplicialTopCellHull I.mesh.complex j) (R.mesh.T (parent j)).refCell) →
      (∀ j, EqOn ((R.mesh.T (parent j)).forward ∘ lowAffineInsertion a A σ hσ)
        (T.forward ∘ lowAffineInsertion a A σ hσ) (simplicialTopCellHull I.mesh.complex j)) →
      (lowAffineInsertion a A σ hσ '' closure (Q : Set (E d))⊆interior T.refCell) →
      ∀ (center : E d) (radius : ℝ), 0<radius →
      (closedBall center (4*radius)⊆(D : Set (E d))) →
      ((T.forward ∘ lowAffineInsertion a A σ hσ) '' closure (Q : Set (E d))⊆ball center radius) →
      ∀ (δ : ℝ), 0≤δ →
      ∀ (hB : MemLp (fun ξ => lowMetricField T a A σ hσ ξ-ContinuousLinearMap.id ℝ (E d))
        2 (volume.restrict (Q : Set (E d)))),
      ‖hB.toLp (fun ξ => lowMetricField T a A σ hσ ξ-ContinuousLinearMap.id ℝ (E d))‖≤δ*h →
      ∀ (CzLip : ℝ≥0) (zrep : E d → ℝ), LipschitzWith CzLip zrep →
      HasCompactSupport zrep → tsupport zrep⊆closure (Q : Set (E d)) →
      ((H01_value Q (I.z : H01 Q) : E d → ℝ) =ᵐ[volume] zrep) →
      ∀ (Z : H01 D),
      ((H01_value D Z : E d → ℝ) =ᵐ[volume]
        (fun x => (σ^(d-2))⁻¹*compactChartPush T (affineCompactPull a A σ hσ zrep) x)) →
      ∀ v : FreeMappedProbe R.mesh (fun _ => k), freeMappedSup v≠⊤ →
        |freeMappedPair v Z|≤(Cr+Cinv*δ*Cz)*(freeMappedSup v).toReal := by
  obtain ⟨Cinv,hCinv,hcanonical⟩ := exists_canonical_metric_reaction_bound d k hk Cm κ hCm hκ
  refine ⟨Cinv,hCinv,?_⟩
  intro Q D h s s₀ Cz Cw Cr I R T L hT hConvex hF hD a A σ hσ parent
    hcoordinate hmap hpatch center radius hradius hball hphysical δ hδ hB herror
    CzLip zrep hz hzs hzin hzvalue Z hZ v hv
  obtain ⟨Cg,Cf,g,f,p,hg,hf,hvg,hgrad,hpush,hmatch,hbound,hgradf,coeff,hcoeff,hformula⟩ :=
    exists_lowProbe_matched_pullback I.mesh R v hv T hT a A σ hσ parent hcoordinate hmap
      (hpatch.trans interior_subset) center radius hradius hball hphysical
  have hpair := freeProbe_pair_inserted_normalized hd v T hT hConvex hF hD a A σ hσ
    I.bounded.isCompact_closure hpatch isOpen_ball hphysical (I.z : H01 Q)
    hf hg hz hzs hzin hzvalue hpush hgrad Z hZ
  have hreplace : (∫ ξ in (Q : Set (E d)),
      inner ℝ (lowMetricField T a A σ hσ ξ (gradient f ξ)) (H01_gradient Q I.z ξ))=
      ∫ ξ in (Q : Set (E d)),
        inner ℝ (lowMetricField T a A σ hσ ξ (canonicalCellGradient I.mesh p ξ))
          (H01_gradient Q I.z ξ) := by
    apply integral_congr_ae
    filter_upwards [hgradf] with ξ hξ
    rw [hξ]
  rw [hpair,hreplace]
  exact (hcanonical Q h s s₀ Cz Cw Cr I (lowMetricField T a A σ hσ) hB δ hδ herror
    p (freeMappedSup v).toReal ENNReal.toReal_nonneg hbound).2

end RitzPk.Completion.Geometry.Host
