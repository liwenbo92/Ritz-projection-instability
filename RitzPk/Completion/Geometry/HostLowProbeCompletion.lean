import RitzPk.Completion.Geometry.HostLowProbeDual
import RitzPk.Completion.Geometry.HostLowPhysicalConstruction

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open scoped Classical NNReal ENNReal BigOperators Distributions

variable {d : ℕ}
local instance (priority := high) decEqLowProbeComplete : DecidableEq (E d) := fun a b => Classical.propDecidable (a=b)

/-- All analytic completion fields from a genuinely constructed inserted
reference mesh. The final physical mesh, indices, coefficients and full
reaction are constructed here; only concrete shell geometry is supplied. -/
theorem exists_lowPhysical_completion_on_inserted_mesh (hd : 2≤d) (k : ℕ) (hk : 1≤k)
    (Q : TopologicalSpace.Opens (E d)) (hQcompact : IsCompact (closure (Q : Set (E d))))
    (L R RQ C₀ s₀ Cm Cz Cw Cr κ : ℝ)
    (hL : 1≤L) (hR : 0<R) (hRQ : 0<RQ) (hC₀ : 0<C₀)
    (hs₀ : 0<s₀) (hCm : 0<Cm) (hCz : 0≤Cz) (hCw : 0≤Cw)
    (hCr : 0<Cr) (hκ : 0<κ)
    (hQball : closure (Q : Set (E d))⊆ball (0:E d) RQ)
    (hlarge : L^2*RQ≤C₀) (hC₀R : R≤C₀) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧
      ∀ (H : NormalizedHost d), H.L≤L →
      (H.refDomain : Set (E d))=interior H.chart.refCell →
      (H.U : Set (E d))=interior H.chart.cell →
      MapsTo H.chart.forward (interior H.chart.refCell) (interior H.chart.cell) →
      MapsTo H.chart.inverse (interior H.chart.cell) (interior H.chart.refCell) →
      ∀ center : E d, ball center (4*R)⊆interior H.chart.cell →
      ∀ (r : ℝ) (hr : 0<r), r≤R/4 →
      ∀ (h s : ℝ) (I : CanonicalHostInput Q k h s s₀ Cm Cz Cw Cr κ),
      rawInverseOscillation H.chart center R r≤(ε*h)^2 →
      ∃ x∈ball center R, ∃ A : E d ≃L[ℝ] E d,
        H.chart.inverse x∈interior H.chart.refCell ∧ H.chart.forward (H.chart.inverse x)=x ∧
        HasFDerivAt H.chart.forward A.toContinuousLinearMap (H.chart.inverse x) ∧
        HasFDerivAt H.chart.inverse A.symm.toContinuousLinearMap x ∧
        ‖A.toContinuousLinearMap‖≤L ∧ ‖A.symm.toContinuousLinearMap‖≤L ∧
        closedBall (H.chart.inverse x) (R/L)⊆interior H.chart.refCell ∧
        lowAffineInsertion (H.chart.inverse x) A (r/C₀) (div_pos hr hC₀) ''
          closure (Q : Set (E d))⊆interior H.chart.refCell ∧
        H.chart.forward '' (lowAffineInsertion (H.chart.inverse x) A (r/C₀)
          (div_pos hr hC₀) '' closure (Q : Set (E d)))⊆ball x r ∧
        ∀ (F : BoundaryFittedMesh H.refDomain),
        (∀ t∈I.mesh.complex.faces,
          t.image (lowAffineInsertion (H.chart.inverse x) A (r/C₀) (div_pos hr hC₀)).toAffineMap
            ∈F.complex.faces) →
        (∀ t∈F.complex.faces,
          (∃ u∈I.mesh.complex.faces,
            t=u.image (lowAffineInsertion (H.chart.inverse x) A (r/C₀) (div_pos hr hC₀)).toAffineMap) ∨
          Disjoint (convexHull ℝ (t : Set (E d)))
            (lowAffineInsertion (H.chart.inverse x) A (r/C₀) (div_pos hr hC₀) '' (Q : Set (E d)))) →
        traceFaceSets F (frontier (H.refDomain : Set (E d)))=
          traceFaceSets H.referenceMesh (frontier (H.refDomain : Set (E d))) →
        ∀ c κref : ℝ, 0≤κref → F.ShapeBound κref → c*h^3/s≤F.minDiameter →
          Nonempty (HostCompletion H k h s c C κref (2*L^2*κref)) := by
  obtain ⟨ε,δ,Ccanonical,Csource,hε,hδ,hCcanonical,hCsource,hanalytic⟩ :=
    exists_lowPhysical_analytic hd k hk Q hQcompact L R RQ C₀ s₀ Cm Cz Cw Cr κ
      hL hR hRQ hC₀ hs₀ hCm hCz hCw hCr hκ hQball hlarge hC₀R
  obtain ⟨Cinv,hCinv,hphysicalReaction⟩ :=
    exists_lowProbe_physical_reaction_constant d k hd hk Cm κ hCm hκ
  let C : ℝ := max Csource (Cr+Cinv*δ*Cz)
  have hC : 0<C := hCsource.trans_le (le_max_left _ _)
  refine ⟨ε,C,hε,hC,?_⟩
  intro H hHL hQ hU hF hG center hball r hr hrR h s I hosc
  have hLpos : 0<L := zero_lt_one.trans_le hL
  have hT : ClosedCellBiLipschitz H.chart L := by
    refine ⟨hLpos,?_⟩
    intro y hy z hz
    have hm := H.biLip y hy z hz
    exact ⟨(div_le_div_of_nonneg_left dist_nonneg H.Lpos hHL).trans hm.1,
      hm.2.trans (mul_le_mul_of_nonneg_right hHL dist_nonneg)⟩
  have hConvex : Convex ℝ H.chart.refCell := by
    rw [H.refSimplex]
    exact convex_convexHull ℝ _
  have hΩ : interior H.chart.cell⊆(H.U : Set (E d)) := by
    simpa only [hU] using (Set.Subset.refl (interior H.chart.cell))
  obtain ⟨x,hx,A,hxref,hFx,hDF,hDG,hA,hAi,hclear,hpatch,hphysical,
      CzLip,g,p,hg,hgs,hgin,hvalue,hgradient,hmatch,Z,w,hZvalue,hZgradient,hZsupport,
      hwsupport,hwcap,hwunit,hwsignal,hwenergy,hB,herror,hcanonical⟩ :=
    hanalytic H.chart hT hConvex hF hG center hball r hr hrR h s I hosc H.U hΩ
  refine ⟨x,hx,A,hxref,hFx,hDF,hDG,hA,hAi,hclear,hpatch,hphysical,?_⟩
  intro F hcore hexterior htrace c κref hκref hshape hmin
  let σ : ℝ := r/C₀
  have hσ : 0<σ := div_pos hr hC₀
  let S := unchangedSubdivision H F hQ hU hF hG htrace
  let M := subdivisionFixedRealization H F hQ hU hF hG
  let parent := lowMeshCoreIndex H I.mesh F (H.chart.inverse x) A σ hσ hcore
  have hcoordinate : ∀ j, BijOn (lowAffineInsertion (H.chart.inverse x) A σ hσ)
      (simplicialTopCellHull I.mesh.complex j) (M.mesh.T (parent j)).refCell :=
    lowMeshCore_bijOn H I.mesh F (H.chart.inverse x) A σ hσ hcore hQ hU hF
  have hmap : ∀ j, EqOn ((M.mesh.T (parent j)).forward ∘
      lowAffineInsertion (H.chart.inverse x) A σ hσ)
      (H.chart.forward ∘ lowAffineInsertion (H.chart.inverse x) A σ hσ)
      (simplicialTopCellHull I.mesh.complex j) :=
    lowMeshCore_forward H I.mesh F (H.chart.inverse x) A σ hσ hcore hQ hU hF
  have houtside : ∀ i, (∃ j,parent j=i) ∨
      Disjoint (M.mesh.T i).cell
        ((H.chart.forward ∘ lowAffineInsertion (H.chart.inverse x) A σ hσ) '' (Q : Set (E d))) :=
    lowMeshCore_dichotomy H I.mesh F (H.chart.inverse x) A σ hσ hcore hQ hU hF
      hexterior (hpatch.trans interior_subset)
  have hZmem : Z∈(S.mapped.pkStage k).V :=
    lowProbe_dual_mem_fullPk I.mesh M.mesh H.chart hT (H.chart.inverse x) A σ hσ
      parent hcoordinate hmap (hpatch.trans interior_subset) houtside
      (I.z : H01 Q) g hvalue p hmatch (σ^(d-2))⁻¹ Z hZvalue
  have hsmallball : closedBall x (4*r)⊆(H.U : Set (E d)) :=
    (lowProbe_selected_ball_clearance hR hx hrR hball).trans hΩ
  have hphysical' : (H.chart.forward ∘ lowAffineInsertion (H.chart.inverse x) A σ hσ) ''
      closure (Q : Set (E d))⊆ball x r := by
    simpa only [Set.image_image] using! hphysical
  have hreact : ∀ v : FreeMappedProbe S.mapped (fun _ => k), freeMappedSup v≠⊤ →
      |freeMappedPair v Z|≤C*(freeMappedSup v).toReal := by
    intro v hv
    have hb := hphysicalReaction Q H.U h s s₀ Cz Cw Cr I M H.chart L hT hConvex hF hΩ
      (H.chart.inverse x) A σ hσ parent hcoordinate hmap hpatch x r hr hsmallball hphysical'
      δ hδ.le hB herror CzLip g hg hgs hgin hvalue Z hZvalue v hv
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg)
  have hphysShape : S.mapped.ShapeBound (2*L^2*κref) := by
    have hs := subdivision_shape H F hQ hU hF hG (show 0<d by omega) hshape
    intro i
    refine ⟨(hs i).1,(hs i).2.trans ?_⟩
    have hsq := (sq_le_sq₀ H.Lpos.le hLpos.le).mpr hHL
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq (by norm_num : (0:ℝ)≤2)) hκref
  refine ⟨{
    sub := S
    shapeRef := hshape
    shapePhys := hphysShape
    w := w
    z := ⟨Z,hZmem⟩
    unit := hwunit
    signal := hwsignal
    sourceEnergy := ?_
    minReference := hmin
    reaction := hreact
  }⟩
  have hspos : 0<s := I.signalPos.trans_le I.signalLower
  exact hwenergy.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hspos.le) I.hPos.le)

end RitzPk.Completion.Geometry.Host
