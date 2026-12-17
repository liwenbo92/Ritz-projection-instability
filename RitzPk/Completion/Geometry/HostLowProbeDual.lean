import RitzPk.Completion.Geometry.HostLowProbeReaction
import RitzPk.Completion.Geometry.HostLowMeshCore

/-!
# The same entire physical low dual lies in the full completed Pk space

On a retained core cell, compose the complete original canonical
polynomial with the actual inverse affine insertion and multiply every
coefficient by the same whole-dual scalar. The original nonlinear chart
is retained. On a genuine exterior cell, transported almost-everywhere
zero extension supplies the zero polynomial. This argument does not
assume pointwise zero trace, regular openness, or nullity of an arbitrary
domain frontier.

The output is membership of the actual H01 element already constructed
by the analytic low branch; no newly selected dual replaces it.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open scoped Classical NNReal ENNReal BigOperators

variable {d k : ℕ} {D Q : TopologicalSpace.Opens (E d)}

theorem lowProbe_selected_ball_clearance {center x : E d} {R r : ℝ}
    (hR : 0<R) (hx : x∈ball center R) (hr : r≤R/4)
    {Ω : Set (E d)} (hball : ball center (4*R)⊆Ω) :
    closedBall x (4*r)⊆Ω := by
  intro y hy
  apply hball
  change dist y center<4*R
  have hdist := dist_triangle y x center
  have hxy : dist x center<R := hx
  have hyx : dist y x≤4*r := hy
  linarith

/-- AE zero outside the original canonical OPEN domain transports
through the actual affine and nonlinear inverse maps. This includes
boundary points in the AE statement without assuming regular openness. -/
theorem insertedChartPush_zero_outside_open (T : MappedCell d) {L : ℝ}
    (hT : ClosedCellBiLipschitz T L) (a : E d) (A : E d ≃L[ℝ] E d)
    (σ : ℝ) (hσ : 0<σ) {g : E d → ℝ}
    (hzero : ∀ᵐ ξ ∂(volume : Measure (E d)), ξ∉(Q : Set (E d)) → g ξ=0) :
    ∀ᵐ x ∂(volume : Measure (E d)),
      x∉(T.forward ∘ lowAffineInsertion a A σ hσ) '' (Q : Set (E d)) →
        compactChartPush T (affineCompactPull a A σ hσ g) x=0 := by
  have href := lowAffineInsertion_ae_inverse a A σ hσ hzero
  have hphys := closedCell_ae_inverse T hT (ae_restrict_of_ae href)
  have hphys' := (ae_restrict_iff' T.compactCell.measurableSet).mp hphys
  filter_upwards [hphys'] with x hx hxout
  by_cases hxT : x∈T.cell
  · rw [compactChartPush_on_cell T _ hxT]
    apply hx hxT
    intro hξQ
    apply hxout
    refine ⟨(lowAffineInsertion a A σ hσ).symm (T.inverse x),hξQ,?_⟩
    simp only [Function.comp_apply,AffineEquiv.apply_symm_apply,T.rightInverse hxT]
  · exact compactChartPush_outside T _ hxT

/-- The actual globally constructed dual has a complete degree-k
polynomial on EVERY physical cell, with exact inverse affine
coefficients on the core and the zero coefficient on the exterior. -/
theorem lowProbe_dual_mem_fullPk
    (Msh : BoundaryFittedMesh Q) (M : MappedMesh D)
    (T : MappedCell d) {L : ℝ} (hT : ClosedCellBiLipschitz T L)
    (a : E d) (A : E d ≃L[ℝ] E d) (σ : ℝ) (hσ : 0<σ)
    (parent : simplicialTopCells Msh.complex → Fin M.n)
    (hcoordinate : ∀ j, BijOn (lowAffineInsertion a A σ hσ)
      (simplicialTopCellHull Msh.complex j) (M.T (parent j)).refCell)
    (hmap : ∀ j, EqOn ((M.T (parent j)).forward ∘ lowAffineInsertion a A σ hσ)
      (T.forward ∘ lowAffineInsertion a A σ hσ) (simplicialTopCellHull Msh.complex j))
    (hpatch : lowAffineInsertion a A σ hσ '' closure (Q : Set (E d))⊆T.refCell)
    (hexterior : ∀ i, (∃ j,parent j=i) ∨
      Disjoint (M.T i).cell ((T.forward ∘ lowAffineInsertion a A σ hσ) '' (Q : Set (E d))))
    (z : H01 Q) (g : E d → ℝ)
    (hvalue : (H01_value Q z : E d → ℝ) =ᵐ[volume] g)
    (p : matchedLocalPk (fun _ : simplicialTopCells Msh.complex => k)
      (simplicialTopCellHull Msh.complex))
    (hmatch : ∀ j,EqOn g (p.val j).val (simplicialTopCellHull Msh.complex j))
    (c : ℝ) (Z : H01 D)
    (hZ : (H01_value D Z : E d → ℝ) =ᵐ[volume]
      (fun x => c*compactChartPush T (affineCompactPull a A σ hσ g) x)) :
    Z∈(M.pkStage k).V := by
  classical
  have hz : ∀ᵐ ξ ∂(volume : Measure (E d)), ξ∉(Q : Set (E d)) → g ξ=0 := by
    filter_upwards [hvalue,(H01_zero_outside Q z.property).1] with ξ hξ hzξ hξQ
    exact hξ.symm.trans (hzξ hξQ)
  have hzphys := insertedChartPush_zero_outside_open T hT a A σ hσ hz
  apply (mem_fullMappedP_iff D (fun _=>k) M.T Z).mpr
  intro i
  rcases hexterior i with ⟨j,rfl⟩ | hmiss
  · have hpoly : (fun y => c*(p.val j).val ((lowAffineInsertion a A σ hσ).symm y))
        ∈totalDegreeSpace d k := by
      exact
        (totalDegreeSpace d k).smul_mem c
          (totalDegree_comp_affine (p.val j).property (lowAffineInsertion a A σ hσ).symm.toAffineMap)
    obtain ⟨coeff,hcoeff⟩ := (mem_totalDegreeSpace_iff _).mp hpoly
    refine ⟨coeff,?_⟩
    filter_upwards [ae_restrict_of_ae hZ,ae_restrict_mem (M.T (parent j)).compactCell.measurableSet]
      with x hx hxcell
    obtain ⟨ξ,hξ,hcoord⟩ := (hcoordinate j).2.2 ((M.T (parent j)).mapsInverse hxcell)
    have hξQ : ξ∈closure (Q : Set (E d)) := by
      rw [← Msh.carrier_eq]
      exact _root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨j.val,j.property.1,hξ⟩
    have hξref := hpatch ⟨ξ,hξQ,rfl⟩
    have hphys : T.forward (lowAffineInsertion a A σ hσ ξ)=x := by
      calc
        _=(M.T (parent j)).forward (lowAffineInsertion a A σ hσ ξ) := (hmap j hξ).symm
        _=x := by rw [hcoord,(M.T (parent j)).rightInverse hxcell]
    have hxT : x∈T.cell := hphys ▸ T.mapsForward hξref
    rw [hx,compactChartPush_on_cell T _ hxT]
    change c*g ((lowAffineInsertion a A σ hσ).symm (T.inverse x))=
      evalPolynomial coeff ((M.T (parent j)).inverse x)
    rw [← hphys,T.leftInverse hξref,AffineEquiv.symm_apply_apply,hmatch j hξ]
    rw [hphys,← hcoord,congrFun hcoeff (lowAffineInsertion a A σ hσ ξ),
      AffineEquiv.symm_apply_apply]
  · refine ⟨0,?_⟩
    filter_upwards [ae_restrict_of_ae hZ,ae_restrict_of_ae hzphys,
      ae_restrict_mem (M.T i).compactCell.measurableSet] with x hx hz hxcell
    have hout : x∉(T.forward ∘ lowAffineInsertion a A σ hσ) '' (Q : Set (E d)) :=
      fun h => Set.disjoint_left.mp hmiss hxcell h
    rw [hx,hz hout,mul_zero]
    simp only [MappedCell.physicalPolynomial,evalPolynomial,Function.comp_apply]
    simp

end RitzPk.Completion.Geometry.Host
