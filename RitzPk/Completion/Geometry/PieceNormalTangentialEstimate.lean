import RitzPk.Completion.Geometry.PieceNormalTangentComparison
import RitzPk.Completion.Geometry.PieceNormalBoundaryOscillation
import Mathlib.Topology.UniformSpace.HeineCantor

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.PieceNormal
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open scoped Topology BigOperators

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem reference_face_isCompact (P : BoundaryPresentation Ω q) (i : Fin P.count) :
    IsCompact (P.realization.mesh.referenceFace (P.cell i) (P.face i)) := by
  unfold MappedMesh.referenceFace
  exact ((P.face i).finite_toSet.image
    (P.realization.mesh.vertices (P.cell i))).isCompact_convexHull ℝ

theorem volume_inverse_derivative_bounded (P : BoundaryPresentation Ω q)
    (i : Fin P.count) : ∃ K : ℝ, 0<K ∧
      ∀ ξ ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i),
        ‖determinantInverse (fderiv ℝ (P.realization.mesh.T (P.cell i)).forward ξ)‖≤K := by
  have hD : ContinuousOn (fderiv ℝ (P.realization.mesh.T (P.cell i)).forward)
      (P.realization.mesh.referenceFace (P.cell i) (P.face i)) :=
    ((P.realization.regularCell (P.cell i)).regular.continuousOn_fderiv_of_isOpen
      (P.realization.regularCell (P.cell i)).neighborhood_open le_rfl).mono
      (fun ξ hξ => (P.realization.regularCell (P.cell i)).contains
        (FixedChart.referenceFace_subset _ _ _ hξ))
  have hI : ContinuousOn
      (fun ξ => determinantInverse (fderiv ℝ (P.realization.mesh.T (P.cell i)).forward ξ))
      (P.realization.mesh.referenceFace (P.cell i) (P.face i)) :=
    determinantInverse_continuousOn.comp hD (fun ξ hξ =>
      actual_volume_derivative_det_ne_zero P i (FixedChart.referenceFace_subset _ _ _ hξ))
  obtain ⟨K,hK⟩ := (reference_face_isCompact P i).exists_bound_of_continuousOn hI
  exact ⟨max 1 K,zero_lt_one.trans_le (le_max_left _ _),
    fun ξ hξ => (hK ξ hξ).trans (le_max_right _ _)⟩

theorem closedPieceNormal_acute_radius (hd : 1≤d)
    (P : BoundaryPresentation Ω q) (i : Fin P.count) :
    ∃ r : ℝ, 0<r ∧
      ∀ x ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i),
      ∀ y ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i), dist x y<r →
        0≤ inner ℝ (closedPieceNormal P i x) (closedPieceNormal P i y) := by
  have huc := (presentation_face_isCompact P i).uniformContinuousOn_of_continuous
    (closedPieceNormal_continuous hd P i)
  obtain ⟨r,hr,hsmall⟩ := Metric.uniformContinuousOn_iff.mp huc 1 zero_lt_one
  refine ⟨r,hr,?_⟩
  intro x hx y hy hxy
  have hn := closedPieceNormal_unit hd P i x hx
  have hdist : ‖closedPieceNormal P i x-closedPieceNormal P i y‖<1 := by
    simpa only [dist_eq_norm] using hsmall x hx y hy hxy
  have hi : inner ℝ (closedPieceNormal P i x)
      (closedPieceNormal P i x-closedPieceNormal P i y) ≤
        ‖closedPieceNormal P i x-closedPieceNormal P i y‖ := by
    simpa only [hn,one_mul] using real_inner_le_norm
      (closedPieceNormal P i x) (closedPieceNormal P i x-closedPieceNormal P i y)
  rw [inner_sub_right,real_inner_self_eq_norm_sq,hn] at hi
  nlinarith

/-- The small-angle estimate sees the supplied regular face extension,
even when its full ambient derivative is singular. -/
theorem closedPieceNormal_acute_bound (hd : 1≤d) (hq : 1≤q)
    (P : BoundaryPresentation Ω q) (i : Fin P.count)
    {ξ η : E d}
    (hξ : ξ ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i))
    (hη : η ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i))
    (hangle : 0≤ inner ℝ
      (closedPieceNormal P i ((P.realization.mesh.T (P.cell i)).forward ξ))
      (closedPieceNormal P i ((P.realization.mesh.T (P.cell i)).forward η))) :
    dist (closedPieceNormal P i ((P.realization.mesh.T (P.cell i)).forward ξ))
      (closedPieceNormal P i ((P.realization.mesh.T (P.cell i)).forward η)) ≤
      2*‖determinantInverse (fderiv ℝ (P.realization.mesh.T (P.cell i)).forward ξ)‖*
        ‖fderiv ℝ (P.extension i).map ξ-fderiv ℝ (P.extension i).map η‖ := by
  let A := fderiv ℝ (P.realization.mesh.T (P.cell i)).forward ξ
  let B := determinantInverse A
  have hξ' := FixedChart.referenceFace_subset P.realization.mesh (P.cell i) (P.face i) hξ
  have hη' := FixedChart.referenceFace_subset P.realization.mesh (P.cell i) (P.face i) hη
  have hdet : A.det≠0 := actual_volume_derivative_det_ne_zero P i hξ'
  have hAB : A.comp B=ContinuousLinearMap.id ℝ (E d) :=
    operator_comp_determinantInverse hdet
  apply unit_normal_comparison_of_tangent_maps (originalFacetDirections P i) A B
    (fderiv ℝ (P.extension i).map ξ) (fderiv ℝ (P.extension i).map η)
    (closedPieceNormal_unit hd P i _ ⟨ξ,hξ,rfl⟩)
    (closedPieceNormal_unit hd P i _ ⟨η,hη,rfl⟩) hangle hAB
  · intro w hw
    rw [facet_directions_eq_ker P i hξ]
    change facetInwardCovector P i (B w)=0
    apply (orientedCofactorNormal_inner_eq_zero_iff
      (facetInwardCovector_ne_zero hd P i) hdet (B w)).mp
    have hright : A (B w)=w := by
      simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] using
        congrArg (fun L : E d →L[ℝ] E d => L w) hAB
    rw [hright]
    simpa only [closedPieceNormal_forward P i hξ'] using hw
  · exact face_extension_derivative_eq hq P i hξ
  · intro v hv
    rw [face_extension_derivative_eq hq P i hη v hv,closedPieceNormal_forward P i hη']
    exact orientedCofactorNormal_tangent _ _ (facetInwardCovector_tangent P i v hv)

/-- Each complete original facet has one global estimate; large point
separations are paid by the physical-distance term, not by a new modulus. -/
theorem closedPieceNormal_piece_derivative_bound (hd : 1≤d) (hq : 1≤q)
    (P : BoundaryPresentation Ω q) (i : Fin P.count) :
    ∃ C : ℝ, 0<C ∧
      ∀ ξ ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i),
      ∀ η ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i),
        dist (closedPieceNormal P i ((P.realization.mesh.T (P.cell i)).forward ξ))
          (closedPieceNormal P i ((P.realization.mesh.T (P.cell i)).forward η)) ≤
        C*(dist ((P.realization.mesh.T (P.cell i)).forward ξ)
              ((P.realization.mesh.T (P.cell i)).forward η)+
          ‖fderiv ℝ (P.extension i).map ξ-fderiv ℝ (P.extension i).map η‖) := by
  obtain ⟨K,hK,hbound⟩ := volume_inverse_derivative_bounded P i
  obtain ⟨r,hr,hacute⟩ := closedPieceNormal_acute_radius hd P i
  let C : ℝ := max (2*K) (2/r)
  have hC : 0<C := (mul_pos (by norm_num) hK).trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro ξ hξ η hη
  let x := (P.realization.mesh.T (P.cell i)).forward ξ
  let y := (P.realization.mesh.T (P.cell i)).forward η
  have hx : x ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i) := ⟨ξ,hξ,rfl⟩
  have hy : y ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i) := ⟨η,hη,rfl⟩
  by_cases hxy : dist x y<r
  · have hlocal := closedPieceNormal_acute_bound hd hq P i hξ hη (hacute x hx y hy hxy)
    have hcoef : 2*‖determinantInverse
        (fderiv ℝ (P.realization.mesh.T (P.cell i)).forward ξ)‖≤C :=
      (mul_le_mul_of_nonneg_left (hbound ξ hξ) (by norm_num)).trans (le_max_left _ _)
    calc
      dist (closedPieceNormal P i x) (closedPieceNormal P i y) ≤
          C*‖fderiv ℝ (P.extension i).map ξ-fderiv ℝ (P.extension i).map η‖ :=
        hlocal.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))
      _ ≤ C*(dist x y+‖fderiv ℝ (P.extension i).map ξ-
          fderiv ℝ (P.extension i).map η‖) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left dist_nonneg) hC.le
  · have hunit : dist (closedPieceNormal P i x) (closedPieceNormal P i y)≤2 := by
      rw [dist_eq_norm]
      calc
        ‖closedPieceNormal P i x-closedPieceNormal P i y‖ ≤
            ‖closedPieceNormal P i x‖+‖closedPieceNormal P i y‖ := norm_sub_le _ _
        _ = 2 := by
          rw [closedPieceNormal_unit hd P i x hx,closedPieceNormal_unit hd P i y hy]
          norm_num
    have hlarge : 2≤(2/r)*dist x y := by
      calc
        2 = (2/r)*r := by field_simp [ne_of_gt hr]
        _ ≤ (2/r)*dist x y := mul_le_mul_of_nonneg_left
          (le_of_not_gt hxy) (div_nonneg (by norm_num) hr.le)
    calc
      dist (closedPieceNormal P i x) (closedPieceNormal P i y) ≤ 2 := hunit
      _ ≤ (2/r)*dist x y := hlarge
      _ ≤ C*dist x y := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
      _ ≤ C*(dist x y+‖fderiv ℝ (P.extension i).map ξ-
          fderiv ℝ (P.extension i).map η‖) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hC.le

theorem closedPieceNormal_uniform_derivative_bound (hd : 1≤d) (hq : 1≤q)
    (P : BoundaryPresentation Ω q) : ∃ C : ℝ, 0<C ∧
      ∀ i, ∀ ξ ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i),
      ∀ η ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i),
        dist (closedPieceNormal P i ((P.realization.mesh.T (P.cell i)).forward ξ))
          (closedPieceNormal P i ((P.realization.mesh.T (P.cell i)).forward η)) ≤
        C*(dist ((P.realization.mesh.T (P.cell i)).forward ξ)
              ((P.realization.mesh.T (P.cell i)).forward η)+
          ‖fderiv ℝ (P.extension i).map ξ-fderiv ℝ (P.extension i).map η‖) := by
  choose C hC hbound using closedPieceNormal_piece_derivative_bound hd hq P
  let K : ℝ := 1+∑ i, C i
  have hsum : 0≤∑ i, C i := Finset.sum_nonneg (fun i _ => (hC i).le)
  have hK : 0<K := by dsimp only [K]; linarith
  have hle (i : Fin P.count) : C i≤K :=
    (Finset.single_le_sum (fun j _ => (hC j).le) (Finset.mem_univ i)).trans
      (by dsimp only [K]; linarith)
  refine ⟨K,hK,?_⟩
  intro i ξ hξ η hη
  exact (hbound i ξ hξ η hη).trans
    (mul_le_mul_of_nonneg_right (hle i) (add_nonneg dist_nonneg (norm_nonneg _)))

end RitzPk.Completion.Geometry.PieceNormal
