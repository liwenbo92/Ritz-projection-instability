import RitzPk.Completion.Geometry.HostLowProbeRegularity
import RitzPk.Completion.Geometry.HostCanonicalFreeBounds
import RitzPk.Completion.Geometry.HostAffineCompactTransport
import RitzPk.Completion.Core.AffineInsertionSubmesh

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open scoped Classical NNReal ENNReal BigOperators Topology

variable {d k : ℕ} {D Q : TopologicalSpace.Opens (E d)}

/-- Extend the scalar pullback from the true whole reference cell. The
extension is only an auxiliary representative: the original nonlinear
map and its actual inverse are retained on every asserted point. -/
theorem exists_lowProbe_referenceExtension (T : MappedCell d) {L : ℝ}
    (hT : ClosedCellBiLipschitz T L) (a : E d) (A : E d ≃L[ℝ] E d)
    (σ : ℝ) (hσ : 0<σ) {g : E d → ℝ} {C : ℝ≥0} (hg : LipschitzWith C g) :
    ∃ (B : ℝ≥0) (f : E d → ℝ), LipschitzWith B f ∧
      EqOn f (fun ξ => g (T.forward (lowAffineInsertion a A σ hσ ξ)))
        ((lowAffineInsertion a A σ hσ).symm '' T.refCell) ∧
      EqOn (compactChartPush T (affineCompactPull a A σ hσ f)) g T.cell := by
  let I := lowAffineInsertion a A σ hσ
  let LI : ℝ≥0 := ‖σ‖₊*‖A.symm.toContinuousLinearMap‖₊
  let B : ℝ≥0 := C*⟨L,hT.1.le⟩*LI
  have hI (x : E d) (hx : x∈I.symm '' T.refCell) : I x∈T.refCell := by
    obtain ⟨y,hy,rfl⟩ := hx
    simpa only [AffineEquiv.apply_symm_apply] using hy
  have hLip : LipschitzOnWith B (fun ξ => g (T.forward (I ξ))) (I.symm '' T.refCell) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    calc
      dist (g (T.forward (I x))) (g (T.forward (I y)))≤
          (C : ℝ)*dist (T.forward (I x)) (T.forward (I y)) := hg.dist_le_mul _ _
      _≤(C : ℝ)*(L*dist (I x) (I y)) := mul_le_mul_of_nonneg_left
        ((closedCell_forward_lipschitz T hT).dist_le_mul _ (hI x hx) _ (hI y hy)) C.2
      _≤(C : ℝ)*(L*((LI : ℝ)*dist x y)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ((lowAffineInsertion_lipschitz a A σ hσ).dist_le_mul x y)
          hT.1.le) C.2
      _=(B : ℝ)*dist x y := by
        change _ = ((C : ℝ)*L*(LI : ℝ))*dist x y
        simp only [mul_assoc]
  obtain ⟨f,hf,he⟩ := hLip.extend_real
  refine ⟨B,f,hf,(fun x hx => (he hx).symm),?_⟩
  intro x hx
  rw [compactChartPush_on_cell T _ hx]
  change f (I.symm (T.inverse x))=g x
  rw [(he ⟨T.inverse x,T.mapsInverse hx,rfl⟩).symm]
  dsimp only
  rw [I.apply_symm_apply,T.rightInverse hx]

/-- A local representative and one actual polynomial determine every
point of the corresponding full reference cell, including its faces. -/
theorem freeProbe_reference_eqOn_of_representative (R : FixedRealization D)
    (degree : Fin R.mesh.n → ℕ) (v : FreeMappedProbe R.mesh degree)
    (i : Fin R.mesh.n) (c : Coefficients d (degree i))
    (hc : v.value =ᵐ[volume.restrict ((R.mesh.T i).cell∩(D : Set (E d)))]
      (R.mesh.T i).physicalPolynomial c)
    {U : Set (E d)} (hU : IsOpen U) (hUD : U⊆(D : Set (E d)))
    (hcell : (R.mesh.T i).cell⊆U)
    {g : E d → ℝ} {C : ℝ≥0} (hg : LipschitzWith C g)
    (hvg : v.value =ᵐ[volume.restrict U] g) :
    EqOn (g ∘ (R.mesh.T i).forward) (evalPolynomial c) (R.mesh.T i).refCell := by
  have hvc : v.value =ᵐ[volume.restrict (R.mesh.T i).cell] (R.mesh.T i).physicalPolynomial c :=
    hc.filter_mono (ae_mono (Measure.restrict_mono_set volume
      (fun x hx => ⟨hx,hUD (hcell hx)⟩)))
  have hgc : (g : E d → ℝ) =ᵐ[volume.restrict (R.mesh.T i).cell]
      (R.mesh.T i).physicalPolynomial c :=
    (hvg.filter_mono (ae_mono (Measure.restrict_mono_set volume hcell))).symm.trans hvc
  have hforward := closedCell_ae_forward (R.mesh.T i) (R.chartBiLipschitz i) hgc
  have href : (g ∘ (R.mesh.T i).forward) =ᵐ[volume.restrict (R.mesh.T i).refCell]
      evalPolynomial c := by
    filter_upwards [hforward,ae_restrict_mem (chart_ref_compact (R.mesh.T i)).measurableSet]
      with ξ hξ hξref
    exact hξ.trans ((R.mesh.T i).physicalPolynomial_forward c hξref)
  apply Measure.eqOn_of_ae_eq href
    (hg.continuous.continuousOn.comp (R.mesh.T i).forwardCont (mapsTo_univ _ _))
    (evalPolynomial_contDiff c).continuous.continuousOn
  have hb := affineBasisHull_subset_closure_interior (CompatibleNodal.referenceBasis R.mesh i)
  simpa only [affineBasisHull,CompatibleNodal.referenceBasis_hull] using hb

section Canonical
variable (Msh : BoundaryFittedMesh Q)

local instance lowProbeTopFintype : Fintype (simplicialTopCells Msh.complex) :=
  (simplicialTopCells_finite Msh.complex Msh.finite_faces).fintype

/-- Classical gradients of the actual continuous extension agree with
all complete polynomial pieces almost everywhere. Indicators are not
differentiated, and no free tuple is incorrectly realized in H01. -/
theorem gradient_eq_canonicalCellGradient_of_eqOn
    {f : E d → ℝ}
    (p : matchedLocalPk (fun _ : simplicialTopCells Msh.complex => k)
      (simplicialTopCellHull Msh.complex))
    (hp : ∀ j, EqOn f (p.val j).val (simplicialTopCellHull Msh.complex j)) :
    gradient f =ᵐ[volume.restrict (Q : Set (E d))] canonicalCellGradient Msh p := by
  have hcell (j : simplicialTopCells Msh.complex) :
      ∀ᵐ x ∂(volume : Measure (E d)), x∈simplicialTopCellHull Msh.complex j →
        gradient f x=gradient (p.val j).val x := by
    have hint : interior (simplicialTopCellHull Msh.complex j) =ᵐ[volume]
        simplicialTopCellHull Msh.complex j :=
      interior_ae_eq_of_null_frontier ((convex_convexHull ℝ _).addHaar_frontier volume)
    filter_upwards [hint] with x hx hxcell
    have hxi : x∈interior (simplicialTopCellHull Msh.complex j) := hx.mpr hxcell
    have he : f =ᶠ[𝓝 x] (p.val j).val := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hxi] with y hy
      exact hp j hy
    simp only [gradient,he.fderiv_eq]
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hcell),
    ae_restrict_of_ae (canonicalCellGradient_ae_cell Msh p),
    ae_restrict_mem Q.isOpen.measurableSet] with x hx hgrad hxQ
  obtain ⟨j,hj⟩ := mem_iUnion.mp
    (simplicialTopCellHull_cover Q Msh.complex Msh.finite_faces Msh.carrier_eq hxQ)
  exact (hx j hj).trans (hgrad j hj).symm

/-- Complete producer for the matched canonical probe and both actual
representatives. The only mesh inputs are literal whole-cell affine
coordinates and the original nonlinear forward identity. -/
theorem exists_lowProbe_matched_pullback (R : FixedRealization D)
    (v : FreeMappedProbe R.mesh (fun _ => k)) (hv : freeMappedSup v≠⊤)
    (T : MappedCell d) {L : ℝ} (hT : ClosedCellBiLipschitz T L)
    (a : E d) (A : E d ≃L[ℝ] E d) (σ : ℝ) (hσ : 0<σ)
    (parent : simplicialTopCells Msh.complex → Fin R.mesh.n)
    (hcoordinate : ∀ j, BijOn (lowAffineInsertion a A σ hσ)
      (simplicialTopCellHull Msh.complex j) (R.mesh.T (parent j)).refCell)
    (hmap : ∀ j, EqOn ((R.mesh.T (parent j)).forward ∘ lowAffineInsertion a A σ hσ)
      (T.forward ∘ lowAffineInsertion a A σ hσ) (simplicialTopCellHull Msh.complex j))
    (hpatch : lowAffineInsertion a A σ hσ '' closure (Q : Set (E d))⊆T.refCell)
    (center : E d) (radius : ℝ) (hradius : 0<radius)
    (hball : closedBall center (4*radius)⊆(D : Set (E d)))
    (hphysical : (T.forward ∘ lowAffineInsertion a A σ hσ) '' closure (Q : Set (E d))⊆
      ball center radius) :
    ∃ (Cg Cf : ℝ≥0) (g f : E d → ℝ)
      (p : matchedLocalPk (fun _ : simplicialTopCells Msh.complex => k)
        (simplicialTopCellHull Msh.complex)),
      LipschitzWith Cg g ∧ LipschitzWith Cf f ∧
      (v.value : E d → ℝ) =ᵐ[volume.restrict (ball center radius)] g ∧
      (v.gradient : E d → E d) =ᵐ[volume.restrict (ball center radius)] gradient g ∧
      EqOn (compactChartPush T (affineCompactPull a A σ hσ f)) g T.cell ∧
      (∀ j, EqOn f (p.val j).val (simplicialTopCellHull Msh.complex j)) ∧
      (∀ j ξ, ξ∈simplicialTopCellHull Msh.complex j →
        |(p.val j).val ξ|≤(freeMappedSup v).toReal) ∧
      (gradient f =ᵐ[volume.restrict (Q : Set (E d))] canonicalCellGradient Msh p) ∧
      ∃ coeff : simplicialTopCells Msh.complex → Coefficients d k,
        (∀ j, v.value =ᵐ[volume.restrict ((R.mesh.T (parent j)).cell∩(D : Set (E d)))]
          (R.mesh.T (parent j)).physicalPolynomial (coeff j)) ∧
        ∀ j ξ, (p.val j).val ξ=evalPolynomial (coeff j) (lowAffineInsertion a A σ hσ ξ) := by
  classical
  obtain ⟨Cg,g,hg,hvg,hgradg⟩ := freeProbe_exists_lipschitz_on_interior_ball
    R (fun _ => k) v center hradius hball
  obtain ⟨Cf,f,hf,hfref,hpush⟩ := exists_lowProbe_referenceExtension T hT a A σ hσ hg
  have hcoeff (j : simplicialTopCells Msh.complex) := v.polynomial (parent j)
  choose coeff hcoeff using hcoeff
  let pieces (j : simplicialTopCells Msh.complex) : totalDegreeSpace d k :=
    ⟨fun ξ => evalPolynomial (coeff j) (lowAffineInsertion a A σ hσ ξ),
      totalDegree_comp_affine ⟨coeff j,rfl⟩ (lowAffineInsertion a A σ hσ).toAffineMap⟩
  have hcellQ (j : simplicialTopCells Msh.complex) :
      simplicialTopCellHull Msh.complex j⊆closure (Q : Set (E d)) := by
    intro ξ hξ
    rw [← Msh.carrier_eq]
    exact _root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨j.val,j.property.1,hξ⟩
  have hUD : ball center radius⊆(D : Set (E d)) := by
    intro x hx
    exact hball ((mem_ball.mp hx).le.trans (by linarith : radius ≤ 4*radius))
  have hcell (j : simplicialTopCells Msh.complex) :
      (R.mesh.T (parent j)).cell⊆ball center radius := by
    intro x hx
    obtain ⟨ξ,hξ,he⟩ := (hcoordinate j).2.2 ((R.mesh.T (parent j)).mapsInverse hx)
    have hxrepr : (T.forward ∘ lowAffineInsertion a A σ hσ) ξ=x := by
      rw [← hmap j hξ]
      change (R.mesh.T (parent j)).forward (lowAffineInsertion a A σ hσ ξ)=x
      rw [he,(R.mesh.T (parent j)).rightInverse hx]
    exact hphysical ⟨ξ,hcellQ j hξ,hxrepr⟩
  have hwhole (j : simplicialTopCells Msh.complex) :
      EqOn f (pieces j).val (simplicialTopCellHull Msh.complex j) := by
    have href := freeProbe_reference_eqOn_of_representative R (fun _ => k) v
      (parent j) (coeff j) (hcoeff j) isOpen_ball hUD (hcell j) hg hvg
    intro ξ hξ
    have hξref := hpatch ⟨ξ,hcellQ j hξ,rfl⟩
    have hfξ := hfref ⟨lowAffineInsertion a A σ hσ ξ,hξref,
      (lowAffineInsertion a A σ hσ).symm_apply_apply ξ⟩
    calc
      f ξ=g (T.forward (lowAffineInsertion a A σ hσ ξ)) := hfξ
      _=g ((R.mesh.T (parent j)).forward (lowAffineInsertion a A σ hσ ξ)) :=
        congrArg g (hmap j hξ).symm
      _=(pieces j).val ξ := href ((hcoordinate j).1 hξ)
  let p : matchedLocalPk (fun _ : simplicialTopCells Msh.complex => k)
      (simplicialTopCellHull Msh.complex) := ⟨pieces,by
        intro i j ξ hi hj
        exact (hwhole i hi).symm.trans (hwhole j hj)⟩
  have hbound : ∀ j ξ, ξ∈simplicialTopCellHull Msh.complex j →
      |(p.val j).val ξ|≤(freeMappedSup v).toReal := by
    intro j ξ hξ
    exact freeProbe_reference_polynomial_bound R (fun _ => k) v hv
      (parent j) (coeff j) (hcoeff j) _ ((hcoordinate j).1 hξ)
  exact ⟨Cg,Cf,g,f,p,hg,hf,hvg,hgradg,hpush,hwhole,hbound,
    gradient_eq_canonicalCellGradient_of_eqOn Msh p hwhole,coeff,hcoeff,fun _ _ => rfl⟩

end Canonical
end RitzPk.Completion.Geometry.Host
