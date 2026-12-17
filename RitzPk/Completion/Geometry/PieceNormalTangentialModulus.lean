import RitzPk.Completion.Geometry.PieceNormalTangentialEstimate
import RitzPk.Completion.Geometry.PieceNormalModulusBudget
import RitzMain.Geometry.FirstOrderRemainder

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.PieceNormal
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set
open RitzPk.Completion.Public
open scoped BigOperators Topology NNReal

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- One reference-coordinate dilation is fixed for all original facets. -/
theorem exists_uniform_reference_inverse_scale (P : BoundaryPresentation Ω q) :
    ∃ D : ℝ, 1≤D ∧
      ∀ i, ∀ ξ ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i),
      ∀ η ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i),
        dist ξ η ≤ D*dist ((P.realization.mesh.T (P.cell i)).forward ξ)
          ((P.realization.mesh.T (P.cell i)).forward η) := by
  let L : Fin P.count → ℝ := fun i => P.realization.chartBound (P.cell i)
  have hL (i : Fin P.count) : 0<L i := (P.realization.chartBiLipschitz (P.cell i)).1
  let D : ℝ := 1+∑ i, L i
  have hsum : 0≤∑ i, L i := Finset.sum_nonneg (fun i _ => (hL i).le)
  have hD : 1≤D := by dsimp only [D]; linarith
  have hle (i : Fin P.count) : L i≤D :=
    (Finset.single_le_sum (fun j _ => (hL j).le) (Finset.mem_univ i)).trans
      (by dsimp only [D]; linarith)
  refine ⟨D,hD,?_⟩
  intro i ξ hξ η hη
  have hξ' := FixedChart.referenceFace_subset P.realization.mesh (P.cell i) (P.face i) hξ
  have hη' := FixedChart.referenceFace_subset P.realization.mesh (P.cell i) (P.face i) hη
  have hdist := ((P.realization.chartBiLipschitz (P.cell i)).2 ξ hξ' η hη').1
  have hfirst : dist ξ η≤L i*dist ((P.realization.mesh.T (P.cell i)).forward ξ)
      ((P.realization.mesh.T (P.cell i)).forward η) := by
    simpa only [mul_comm] using (div_le_iff₀ (hL i)).mp hdist
  exact hfirst.trans (mul_le_mul_of_nonneg_right (hle i) dist_nonneg)

theorem commonBoundaryModulus_ge_radius (P : BoundaryPresentation Ω q)
    {t : ℝ} (ht : 0≤t) : t≤commonBoundaryModulus P t := by
  unfold commonBoundaryModulus
  rw [abs_of_nonneg ht]
  apply le_add_of_nonneg_right
  apply Real.sSup_nonneg
  rintro v ⟨i,x,hx,y,hy,hxy,rfl⟩
  exact norm_nonneg _

/-- The order-one multilinear derivative carries exactly the usual
operator norm difference. The existing Mathlib identity is reused. -/
theorem firstDerivative_oscillation_le_common
    (P : BoundaryPresentation Ω 1) (i : Fin P.count)
    {ξ η : E d}
    (hξ : ξ ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i))
    (hη : η ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i))
    {t : ℝ} (ht : 0≤t) (hξη : dist ξ η≤t) :
    ‖fderiv ℝ (P.extension i).map ξ-fderiv ℝ (P.extension i).map η‖ ≤
      commonBoundaryModulus P t := by
  have he : ‖fderiv ℝ (P.extension i).map ξ-fderiv ℝ (P.extension i).map η‖ =
      ‖iteratedFDeriv ℝ 1 (P.extension i).map ξ-
        iteratedFDeriv ℝ 1 (P.extension i).map η‖ := by
    simpa only [iteratedFDerivWithin_univ,fderivWithin_univ,dist_eq_norm] using
      (dist_iteratedFDerivWithin_one (𝕜 := ℝ) (s := Set.univ) (t := Set.univ)
        (x := ξ) (y := η) (P.extension i).map (P.extension i).map
        uniqueDiffWithinAt_univ uniqueDiffWithinAt_univ).symm
  rw [he]
  unfold commonBoundaryModulus
  apply le_trans _ (le_add_of_nonneg_left (abs_nonneg t))
  apply le_csSup (commonBoundaryModulus_oscillation_bddAbove P t)
  exact ⟨i,ξ,hξ,η,hη,by simpa only [abs_of_nonneg ht] using hξη,rfl⟩

/-- The q = 1 normal modulus is a fixed dilation and multiple of the
SAME augmented first derivative modulus used for interpolation. -/
theorem exists_first_order_normal_modulus (hd : 1≤d)
    (P : BoundaryPresentation Ω 1) :
    ∃ A D : ℝ, 0<A ∧ 0<D ∧
      ∀ i, ∀ x ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i),
      ∀ y ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i),
        dist (closedPieceNormal P i x) (closedPieceNormal P i y) ≤
          A*commonBoundaryModulus P (D*dist x y) := by
  obtain ⟨C,hC,hbound⟩ := closedPieceNormal_uniform_derivative_bound hd le_rfl P
  obtain ⟨D,hD,hscale⟩ := exists_uniform_reference_inverse_scale P
  have hDpos : 0<D := zero_lt_one.trans_le hD
  refine ⟨2*C,D,mul_pos (by norm_num) hC,hDpos,?_⟩
  intro i x hx y hy
  obtain ⟨ξ,hξ,rfl⟩ := hx
  obtain ⟨η,hη,rfl⟩ := hy
  let t := dist ((P.realization.mesh.T (P.cell i)).forward ξ)
    ((P.realization.mesh.T (P.cell i)).forward η)
  have ht : 0≤t := dist_nonneg
  have hderiv : ‖fderiv ℝ (P.extension i).map ξ-fderiv ℝ (P.extension i).map η‖≤
      commonBoundaryModulus P (D*t) :=
    firstDerivative_oscillation_le_common P i hξ hη (mul_nonneg hDpos.le ht)
      (hscale i ξ hξ η hη)
  have hdist : t≤commonBoundaryModulus P (D*t) := by
    have htD : t≤D*t := by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hD ht
    exact htD.trans (commonBoundaryModulus_ge_radius P (mul_nonneg hDpos.le ht))
  calc
    dist (closedPieceNormal P i ((P.realization.mesh.T (P.cell i)).forward ξ))
        (closedPieceNormal P i ((P.realization.mesh.T (P.cell i)).forward η)) ≤
      C*(t+‖fderiv ℝ (P.extension i).map ξ-fderiv ℝ (P.extension i).map η‖) :=
      hbound i ξ hξ η hη
    _ ≤ C*(commonBoundaryModulus P (D*t)+commonBoundaryModulus P (D*t)) :=
      mul_le_mul_of_nonneg_left (add_le_add hdist hderiv) hC.le
    _ = (2*C)*commonBoundaryModulus P (D*t) := by ring

/-- Higher-order face regularity gives a Lipschitz first derivative on
the actual compact convex reference facet via the protected C2 result. -/
theorem exists_uniform_lipschitz_face_derivatives (hq : 2≤q)
    (P : BoundaryPresentation Ω q) : ∃ L : ℝ≥0,
      ∀ i, LipschitzOnWith L (fderiv ℝ (P.extension i).map)
        (P.realization.mesh.referenceFace (P.cell i) (P.face i)) := by
  have hpiece : ∀ i : Fin P.count, ∃ L : ℝ≥0,
      LipschitzOnWith L (fderiv ℝ (P.extension i).map)
        (P.realization.mesh.referenceFace (P.cell i) (P.face i)) := by
    intro i
    obtain ⟨L,hL,_⟩ := exists_lipschitz_fderiv_and_quadratic_remainder
      (P.extension i).neighborhood_open (reference_face_isCompact P i)
      (convex_convexHull ℝ _) (P.extension i).contains
      ((P.extension i).regular.of_le (by exact_mod_cast hq))
    exact ⟨L,hL⟩
  choose L hL using hpiece
  exact ⟨Finset.univ.sup L,fun i => (hL i).weaken (Finset.le_sup (Finset.mem_univ i))⟩

theorem exists_higher_order_normal_lipschitz (hd : 1≤d) (hq : 2≤q)
    (P : BoundaryPresentation Ω q) :
    ∃ A : ℝ, 0<A ∧
      ∀ i, ∀ x ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i),
      ∀ y ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i),
        dist (closedPieceNormal P i x) (closedPieceNormal P i y)≤A*dist x y := by
  obtain ⟨C,hC,hbound⟩ := closedPieceNormal_uniform_derivative_bound hd (by omega) P
  obtain ⟨D,hD,hscale⟩ := exists_uniform_reference_inverse_scale P
  obtain ⟨L,hL⟩ := exists_uniform_lipschitz_face_derivatives hq P
  have hDpos : 0<D := zero_lt_one.trans_le hD
  have hA : 0<C*(1+(L : ℝ)*D) :=
    mul_pos hC (by have h := mul_nonneg L.coe_nonneg hDpos.le; linarith)
  refine ⟨C*(1+(L : ℝ)*D),hA,?_⟩
  intro i x hx y hy
  obtain ⟨ξ,hξ,rfl⟩ := hx
  obtain ⟨η,hη,rfl⟩ := hy
  let t := dist ((P.realization.mesh.T (P.cell i)).forward ξ)
    ((P.realization.mesh.T (P.cell i)).forward η)
  have hderiv : ‖fderiv ℝ (P.extension i).map ξ-fderiv ℝ (P.extension i).map η‖≤
      (L : ℝ)*(D*t) := by
    have hfirst : ‖fderiv ℝ (P.extension i).map ξ-fderiv ℝ (P.extension i).map η‖≤
        (L : ℝ)*dist ξ η := by
      simpa only [dist_eq_norm] using (hL i).dist_le_mul ξ hξ η hη
    exact hfirst.trans (mul_le_mul_of_nonneg_left (hscale i ξ hξ η hη) L.coe_nonneg)
  calc
    dist (closedPieceNormal P i ((P.realization.mesh.T (P.cell i)).forward ξ))
        (closedPieceNormal P i ((P.realization.mesh.T (P.cell i)).forward η)) ≤
      C*(t+‖fderiv ℝ (P.extension i).map ξ-fderiv ℝ (P.extension i).map η‖) :=
      hbound i ξ hξ η hη
    _ ≤ C*(t+(L : ℝ)*(D*t)) :=
      mul_le_mul_of_nonneg_left (add_le_add (le_refl t) hderiv) hC.le
    _ = (C*(1+(L : ℝ)*D))*t := by ring

end RitzPk.Completion.Geometry.PieceNormal
