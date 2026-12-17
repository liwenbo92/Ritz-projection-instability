import RitzPk.Completion.Geometry.PieceNormalClosedFields
import RitzMain.Analysis.BarycentricGradients
import Mathlib.Analysis.Convex.Topology

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.PieceNormal
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter
open scoped Topology BigOperators

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Values on all actual affine-basis chords determine a linear form.
The proof reuses the protected actual barycentric interpolation identity. -/
theorem continuousLinearMap_eq_of_affineBasis_chords
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) (x : E d)
    {L M : E d →L[ℝ] ℝ}
    (he : ∀ j, L (b j-x)=M (b j-x)) : L=M := by
  let D : E d →L[ℝ] ℝ := L-M
  have hvertex (j : Fin (d+1)) : D (b j)=D x := by
    have h := he j
    simp only [map_sub] at h
    change L (b j)-M (b j)=L x-M x
    linarith
  have hconstant (z : E d) : D z=D x := by
    calc
      D z = ∑ j, D (b j)*b.coord j z :=
        affine_apply_eq_sum_barycentric b D.toLinearMap.toAffineMap z
      _ = ∑ j, D x*b.coord j z := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hvertex j]
      _ = D x := by
        rw [← Finset.mul_sum,b.sum_coord_apply_eq_one,mul_one]
  ext z
  have hz : D z=0 := (hconstant z).trans (by simpa only [map_zero] using
    (hconstant 0).symm)
  exact sub_eq_zero.mp hz

/-- A local actual-domain defining function vanishes on the entire
frontier in that neighborhood; the argument only needs continuity. -/
theorem localDefiningFunction_zero_on_frontier
    {U : Set (E d)} (hU : IsOpen U) {f : E d → ℝ}
    (hf : ContinuousOn f U)
    (hside : ∀ y ∈ U, y ∈ (Ω : Set (E d)) ↔ f y<0)
    {x : E d} (hx : x ∈ frontier (Ω : Set (E d))) (hxU : x ∈ U) : f x=0 := by
  have hnot : x ∉ (Ω : Set (E d)) := by
    rw [Ω.isOpen.frontier_eq] at hx
    exact hx.2
  have hnonneg : 0≤f x :=
    le_of_not_gt (fun hneg => hnot ((hside x hxU).mpr hneg))
  apply le_antisymm _ hnonneg
  by_contra h
  have hpos : 0<f x := lt_of_not_ge h
  have hc : ContinuousAt f x := hf.continuousAt (hU.mem_nhds hxU)
  have he : ∀ᶠ y in 𝓝 x, 0<f y := hc.eventually (Ioi_mem_nhds hpos)
  have hfreq : ∃ᶠ y in 𝓝 x, y ∈ (Ω : Set (E d)) :=
    mem_closure_iff_frequently.mp (frontier_subset_closure hx)
  obtain ⟨y,hyΩ,hypos,hyU⟩ := (hfreq.and_eventually
    (he.and (hU.mem_nhds hxU))).exists
  exact (not_lt_of_gt hypos) ((hside y hyU).mp hyΩ)

/-- A form vanishing on all chords from one point of the closed original
facet is a multiple of its actual omitted-coordinate covector. -/
theorem facet_form_eq_multiple (P : BoundaryPresentation Ω q) (i : Fin P.count)
    {ξ : E d} (hξ : ξ ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i))
    (L : E d →L[ℝ] ℝ)
    (hzero : ∀ η ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i),
      L (η-ξ)=0) :
    L=L (P.realization.mesh.vertices (P.cell i) (facetOmittedIndex P i)-ξ) •
      facetInwardCovector P i := by
  classical
  apply continuousLinearMap_eq_of_affineBasis_chords
    (FixedChart.referenceBasis P.realization.mesh (P.cell i)) ξ
  intro j
  by_cases hj : j ∈ P.face i
  · have hv : P.realization.mesh.vertices (P.cell i) j ∈
        P.realization.mesh.referenceFace (P.cell i) (P.face i) :=
      subset_convexHull ℝ _ (mem_image_of_mem _ hj)
    change L (P.realization.mesh.vertices (P.cell i) j-ξ)=
      L (P.realization.mesh.vertices (P.cell i) (facetOmittedIndex P i)-ξ)*
        facetInwardCovector P i (P.realization.mesh.vertices (P.cell i) j-ξ)
    rw [hzero _ hv,facetInwardCovector_sub,
      facet_omitted_coordinate_zero P i hv,facet_omitted_coordinate_zero P i hξ,
      sub_self,mul_zero]
  · have he := facet_omitted_index_unique P i hj
    subst j
    let v := P.realization.mesh.vertices (P.cell i) (facetOmittedIndex P i)-ξ
    change L v=L v*facetInwardCovector P i v
    have hcov : facetInwardCovector P i v=1 :=
      facetInwardCovector_opposite P i hξ (facetOmittedIndex_not_mem P i)
    rw [hcov,mul_one]

/-- A local actual outward normal is exactly the field constructed from
the actual volume derivative on the complete closed original facet. -/
theorem closedPieceNormal_eq_of_isOutwardNormal
    (P : BoundaryPresentation Ω q) (i : Fin P.count)
    {x n : E d} (hx : x ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i))
    (hn : IsOutwardNormal Ω x n) : closedPieceNormal P i x=n := by
  obtain ⟨ξ,hξ,rfl⟩ := hx
  obtain ⟨hnunit,U,f,a,hU,hxU,hf,hfzero,ha,hside,hgradient⟩ := hn
  let T := P.realization.mesh.T (P.cell i)
  let b := FixedChart.referenceBasis P.realization.mesh (P.cell i)
  have hξ' : ξ ∈ T.refCell :=
    FixedChart.referenceFace_subset P.realization.mesh (P.cell i) (P.face i) hξ
  have hF : DifferentiableAt ℝ T.forward ξ :=
    ((P.realization.regularCell (P.cell i)).regular.contDiffAt
      ((P.realization.regularCell (P.cell i)).neighborhood_open.mem_nhds
        ((P.realization.regularCell (P.cell i)).contains hξ'))).differentiableAt
          (by norm_num)
  have hfat : DifferentiableAt ℝ f (T.forward ξ) :=
    (hf.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by norm_num)
  obtain ⟨A,hA⟩ := (P.realization.regularCell (P.cell i)).nonsingular ξ hξ'
  let M : E d →L[ℝ] ℝ := (fderiv ℝ f (T.forward ξ)).comp A.toContinuousLinearMap
  have hM : HasFDerivAt (fun η => f (T.forward η)) M ξ := by
    have hAT : fderiv ℝ T.forward ξ=A.toContinuousLinearMap := hA
    simpa only [M,hAT,Function.comp_def] using hfat.hasFDerivAt.comp ξ hF.hasFDerivAt
  have hMne : M≠0 := by
    have hv : M (A.symm n)=a := by
      change fderiv ℝ f (T.forward ξ) (A (A.symm n))=a
      rw [A.apply_symm_apply,← inner_gradient_left,hgradient,real_inner_smul_left,
        real_inner_self_eq_norm_sq,hnunit]
      ring
    intro hzero
    rw [hzero,ContinuousLinearMap.zero_apply] at hv
    exact ha.ne' hv.symm
  have hlocal : ∀ᶠ η in 𝓝 ξ,
      η ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i) →
        f (T.forward η)=0 := by
    filter_upwards [hF.continuousAt.eventually (hU.mem_nhds hxU)] with η hηU hη
    apply localDefiningFunction_zero_on_frontier hU hf.continuousOn hside _ hηU
    rw [← P.cover]
    exact mem_iUnion.mpr ⟨i,⟨η,hη,rfl⟩⟩
  have hchord : ∀ η ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i),
      M (η-ξ)=0 := by
    intro η hη
    simpa only [ContinuousLinearMap.zero_apply] using
      derivative_eq_on_convex_chord_of_eventually (convex_convexHull ℝ _) hξ
        hlocal hfzero hM (hasFDerivAt_const (0 : ℝ) ξ) hη
  let c : ℝ := M (P.realization.mesh.vertices (P.cell i) (facetOmittedIndex P i)-ξ)
  have hmultiple : M=c • facetInwardCovector P i :=
    facet_form_eq_multiple P i hξ M hchord
  have hcne : c≠0 := by
    intro hc
    apply hMne
    simpa only [hc,zero_smul] using hmultiple
  let z : E d := Finset.univ.centroid ℝ b
  have hz : z ∈ interior T.refCell := by
    rw [← FixedChart.referenceBasis_hull P.realization.mesh (P.cell i)]
    exact b.centroid_mem_interior_convexHull
  have hqz : 0<facetInwardCovector P i (z-ξ) := by
    rw [facetInwardCovector_sub,facet_omitted_coordinate_zero P i hξ,sub_zero]
    have hz' := b.centroid_mem_interior_convexHull
    rw [b.interior_convexHull] at hz'
    exact hz' (facetOmittedIndex P i)
  have hray : Tendsto (fun t : ℝ => ξ+t • (z-ξ)) (𝓝[>] 0) (𝓝 ξ) := by
    have hc : ContinuousAt (fun t : ℝ => ξ+t • (z-ξ)) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    simpa only [zero_smul,add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hnegative : ∀ᶠ t : ℝ in 𝓝[>] 0, f (T.forward (ξ+t • (z-ξ)))<0 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ)<1)),
      (hF.continuousAt.tendsto.comp hray).eventually (hU.mem_nhds hxU)]
      with t ht ht1 htU
    have hc : Convex ℝ T.refCell := by
      rw [P.realization.mesh.refSimplex (P.cell i)]
      exact convex_convexHull ℝ _
    have hinside : ξ+t • (z-ξ) ∈ interior T.refCell :=
      hc.add_smul_sub_mem_interior hξ' hz ⟨ht,ht1.le⟩
    have hΩ := P.realization.mesh.interiorsFit (P.cell i)
      (FixedChart.maps_referenceInterior P.realization.mesh P.realization.faceToFace
        P.realization.boundaryFitted (P.cell i) hinside)
    exact (hside _ htU).mp hΩ
  have hnonpos : M (z-ξ)≤0 := by
    apply le_of_tendsto_of_tendsto (directional_slope_tendsto hM (z-ξ))
      tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin,hnegative] with t ht hneg
    have hzeroT : f (T.forward ξ)=0 := hfzero
    simp only [hzeroT,sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr ht).le hneg.le
  have hcnonpos : c≤0 := by
    have hv : c*facetInwardCovector P i (z-ξ)≤0 := by
      simpa only [hmultiple,ContinuousLinearMap.smul_apply,smul_eq_mul] using hnonpos
    exact le_of_not_gt fun hc => (not_lt_of_ge hv) (mul_pos hc hqz)
  have hcnegative : c<0 := lt_of_le_of_ne hcnonpos hcne
  rw [closedPieceNormal_forward P i hξ',hA]
  apply orientedCofactorNormal_eq_of_unit_pairing (facetInwardCovector P i) A
    hnunit (div_pos (neg_pos.mpr hcnegative) ha)
  intro v
  have hv : a*inner ℝ n (A v)=c*facetInwardCovector P i v := by
    calc
      a*inner ℝ n (A v) = inner ℝ (a • n) (A v) := (real_inner_smul_left _ _ _).symm
      _ = M v := by rw [← hgradient,inner_gradient_left]; rfl
      _ = c*facetInwardCovector P i v := by
        rw [hmultiple,ContinuousLinearMap.smul_apply,smul_eq_mul]
  calc
    inner ℝ n (A v) = (c*facetInwardCovector P i v)/a :=
      (eq_div_iff (ne_of_gt ha)).mpr (by nlinarith)
    _ = -(-c/a)*facetInwardCovector P i v := by ring

/-- The agreement field needed by FinitePieceNormalData is derived from
the original MixedJoins.normalValid witness, with no additional premise. -/
theorem closedPieceNormal_agrees {geometryDegree : ℕ}
    (P : BoundaryPresentation Ω q) (J : P.MixedJoins geometryDegree)
    (i : Fin P.count) {x : E d}
    (hx : x ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i))
    (hxS : x ∉ J.selected) : closedPieceNormal P i x=J.normal x := by
  apply closedPieceNormal_eq_of_isOutwardNormal P i hx
  apply J.normalValid x
  refine ⟨?_,hxS⟩
  rw [← P.cover]
  exact mem_iUnion.mpr ⟨i,hx⟩

end RitzPk.Completion.Geometry.PieceNormal
