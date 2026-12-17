import RitzPk.Completion.Core.PolynomialNodalBounds
import RitzPk.Geometry.CanonicalDualSobolev
import RitzPk.Geometry.HostCompletion

/-!
# Full polynomial gradient bounds on the actual canonical mesh

The constant is selected before every canonical input. It uses the
actual attained minimum diameter and the actual inradius shape bound,
not an assigned mesh scale. The proof uses every degree-k lattice node.
The matched polynomial tuple is arbitrary at the outer boundary.

The finite sum of cell-gradient indicators is only a measurable vector
field. It is never declared to be an H01 function, nor is an indicator
differentiated. AE-disjointness makes it equal to the original polynomial
gradient on each whole cell, without a factor counting the mesh cells.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation Set MeasureTheory Filter Metric
open scoped Classical BigOperators ENNReal

variable {d k : ℕ} {Q : TopologicalSpace.Opens (E d)}

/-- Basis-level form of the already constructed full-lattice estimate.
No fictitious mapped realization of an affine simplex is introduced. -/
theorem simplex_polynomial_derivative_le (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (hk : 0<k) {C M r : ℝ} (hC : 0≤C) (hM : 0≤M) (hr : 0<r)
    (hball : r≤physicalInradius (convexHull ℝ (range b)))
    (bound : ∀ a : BaryIndex d k, ∀ z∈Icc (0 : Fin (d+1) → ℝ) 1,
      ‖fderiv ℝ (PolynomialNodal.cardinalModel d k a) z‖≤C)
    (p : totalDegreeSpace d k)
    (hp : ∀ x∈convexHull ℝ (range b), |p.val x|≤M)
    {x : E d} (hx : x∈convexHull ℝ (range b)) :
    ‖fderiv ℝ p.val x‖≤(Fintype.card (BaryIndex d k) : ℝ)*C*
      (((d+1 : ℕ) : ℝ)/r)*M := by
  have hcoords : (∑ a, ‖coordDerivative b a‖)≤((d+1 : ℕ) : ℝ)/r := by
    apply (le_div_iff₀ hr).mpr
    rw [Finset.sum_mul]
    calc
      _≤∑ _a : Fin (d+1), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro a _
        exact (mul_le_mul_of_nonneg_left hball (norm_nonneg _)).trans
          (coordDerivative_mul_physicalInradius_le_one b a)
      _=((d+1 : ℕ) : ℝ) := by simp
  have hcard (a : BaryIndex d k) :
      ‖fderiv ℝ (latticeCardinal b a).val x‖≤C*(((d+1 : ℕ) : ℝ)/r) := by
    rw [PolynomialNodal.latticeCardinal_fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (bound a _ (PolynomialNodal.barycentric_mem_cube b hx))
        ((PolynomialNodal.barycentricDerivative_norm_le b).trans hcoords)
        (norm_nonneg _) hC)
  have hnodes (a : BaryIndex d k) : |latticeEval b p a|≤M :=
    hp _ (latticeNode_mem b hk a)
  have he := lattice_reproduce b hk p
  rw [← he,PolynomialNodal.latticeLift_fderiv]
  calc
    _≤∑ a, ‖latticeEval b p a • fderiv ℝ (latticeCardinal b a).val x‖ := norm_sum_le _ _
    _≤∑ _a : BaryIndex d k, M*(C*(((d+1 : ℕ) : ℝ)/r)) := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (hnodes a) (hcard a) (norm_nonneg _) hM
    _=_ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

theorem canonical_domain_nonempty
    {h s s₀ Cm Cz Cw Cr κ : ℝ}
    (I : CanonicalHostInput Q k h s s₀ Cm Cz Cw Cr κ) :
    (Q : Set (E d)).Nonempty := by
  by_contra hn
  have hQ : (Q : Set (E d))=∅ := Set.not_nonempty_iff_eq_empty.mp hn
  have hz : (0 : ℝ≥0∞)=1 := by simpa [hQ] using I.unit
  exact zero_ne_one hz

/-- Constants depend on d,k,Cm,kappa, and precede every actual mesh,
scale, input, full polynomial piece, and bound on its values. -/
theorem exists_canonical_polynomial_gradient_constant (d k : ℕ) (hk : 1≤k)
    (Cm κ : ℝ) (hCm : 0<Cm) (hκ : 0<κ) :
    ∃ Cinv : ℝ, 0<Cinv ∧ ∀ (Q : TopologicalSpace.Opens (E d))
      (h s s₀ Cz Cw Cr : ℝ) (I : CanonicalHostInput Q k h s s₀ Cm Cz Cw Cr κ)
      (i : simplicialTopCells I.mesh.complex) (p : totalDegreeSpace d k)
      (M : ℝ), 0≤M →
      (∀ x∈simplicialTopCellHull I.mesh.complex i, |p.val x|≤M) →
      ∀ x∈simplicialTopCellHull I.mesh.complex i, ‖gradient p.val x‖≤(Cinv/h)*M := by
  obtain ⟨C₀,hC₀,hcard⟩ := PolynomialNodal.exists_cardinalModel_bound d k
  let Cinv : ℝ := (Fintype.card (BaryIndex d k) : ℝ)*C₀*((d+1 : ℕ) : ℝ)*κ/Cm+1
  have hCinv : 0<Cinv := by dsimp only [Cinv]; positivity
  refine ⟨Cinv,hCinv,?_⟩
  intro Q h s s₀ Cz Cw Cr I i p M hM hp x hx
  let b := physicalTopCellBasis I.mesh.complex i
  have hHull : convexHull ℝ (range b)=simplicialTopCellHull I.mesh.complex i := by
    simp only [b,range_physicalTopCellBasis,simplicialTopCellHull]
  have hρ := (I.shape i).1
  have hdiam := (I.shape i).2
  have hmin : Cm*h≤diam (simplicialTopCellHull I.mesh.complex i) :=
    I.minBound.trans ((I.mesh.minDiameter_isLeast (canonical_domain_nonempty I)).2
      ⟨i,rfl⟩)
  have hr : 0<Cm*h/κ := div_pos (mul_pos hCm I.hPos) hκ
  have hball : Cm*h/κ≤physicalInradius (convexHull ℝ (range b)) := by
    rw [hHull]
    apply (div_le_iff₀ hκ).mpr
    exact hmin.trans (by
      have hh := (div_le_iff₀ hρ).mp hdiam
      simpa only [mul_comm] using hh)
  have hp' : ∀ y∈convexHull ℝ (range b), |p.val y|≤M := by simpa only [hHull] using hp
  have hx' : x∈convexHull ℝ (range b) := by simpa only [hHull] using hx
  have hg := simplex_polynomial_derivative_le b (show 0<k by omega)
    hC₀.le hM hr hball hcard p hp' hx'
  have he : ‖gradient p.val x‖=‖fderiv ℝ p.val x‖ :=
    (InnerProductSpace.toDual ℝ (E d)).symm.norm_map _
  rw [he]
  refine hg.trans ?_
  have hscalar : (Fintype.card (BaryIndex d k) : ℝ)*C₀*
      (((d+1 : ℕ) : ℝ)/(Cm*h/κ))= (Cinv-1)/h := by
    dsimp only [Cinv]
    field_simp [hCm.ne',hκ.ne',I.hPos.ne']
    <;> ring
  rw [hscalar]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) I.hPos.le) hM

section GradientField
variable (Msh : BoundaryFittedMesh Q)

local instance canonicalTopFintype : Fintype (simplicialTopCells Msh.complex) :=
  (simplicialTopCells_finite _ Msh.finite_faces).fintype

/-- A literal measurable cell-gradient sum, with no derivatives of the
indicators and no boundary condition imposed on the matched tuple. -/
def canonicalCellGradient
    (p : matchedLocalPk (fun _ : simplicialTopCells Msh.complex => k)
      (simplicialTopCellHull Msh.complex)) (x : E d) : E d :=
  ∑ i, (simplicialTopCellHull Msh.complex i).indicator (gradient (p.val i).val) x

theorem canonicalCellGradient_measurable
    (p : matchedLocalPk (fun _ : simplicialTopCells Msh.complex => k)
      (simplicialTopCellHull Msh.complex)) : Measurable (canonicalCellGradient Msh p) := by
  apply Finset.measurable_sum
  intro i _
  exact (polynomialGradient_continuous (p.val i).property).measurable.indicator
    (simplicialTopCellHull_measurableSet Msh.complex i)

/-- AE uniqueness of actual cell membership, independently of how many
top cells meet at vertices or faces. -/
theorem canonical_cells_ae_unique : ∀ᵐ x ∂(volume : Measure (E d)),
    ∀ i j : simplicialTopCells Msh.complex,
      x∈simplicialTopCellHull Msh.complex i →
      x∈simplicialTopCellHull Msh.complex j → i=j := by
  have hp (i j : simplicialTopCells Msh.complex) :
      ∀ᵐ x ∂(volume : Measure (E d)),
        x∈simplicialTopCellHull Msh.complex i →
        x∈simplicialTopCellHull Msh.complex j → i=j := by
    by_cases hij : i=j
    · exact Eventually.of_forall (fun _ _ _ => hij)
    · have hn : volume (simplicialTopCellHull Msh.complex i∩
          simplicialTopCellHull Msh.complex j)=0 :=
        (boundaryFittedTopCells_aeDisjoint Msh hij).eq
      have ha : ∀ᵐ x ∂(volume : Measure (E d)),
          x∉simplicialTopCellHull Msh.complex i∩simplicialTopCellHull Msh.complex j :=
        ae_iff.mpr (by simpa only [not_not] using! hn)
      filter_upwards [ha] with x hx hi hj
      exact (hx ⟨hi,hj⟩).elim
  exact ae_all_iff.mpr (fun i => ae_all_iff.mpr (hp i))

theorem canonicalCellGradient_ae_cell
    (p : matchedLocalPk (fun _ : simplicialTopCells Msh.complex => k)
      (simplicialTopCellHull Msh.complex)) :
    ∀ᵐ x ∂(volume : Measure (E d)), ∀ i : simplicialTopCells Msh.complex,
      x∈simplicialTopCellHull Msh.complex i →
      canonicalCellGradient Msh p x=gradient (p.val i).val x := by
  filter_upwards [canonical_cells_ae_unique Msh] with x hx i hi
  unfold canonicalCellGradient
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem hi _
  · intro j _ hji
    apply indicator_of_notMem
    intro hj
    exact hji (hx j i hj hi)
  · intro hn
    exact (hn (Finset.mem_univ i)).elim

/-- A single uniform cell bound gives a global restricted bound with
the SAME constant, using actual coverage and the AE partition. -/
theorem canonicalCellGradient_ae_bound
    (p : matchedLocalPk (fun _ : simplicialTopCells Msh.complex => k)
      (simplicialTopCellHull Msh.complex)) {A : ℝ}
    (hp : ∀ i x, x∈simplicialTopCellHull Msh.complex i → ‖gradient (p.val i).val x‖≤A) :
    ∀ᵐ x ∂volume.restrict (Q : Set (E d)), ‖canonicalCellGradient Msh p x‖≤A := by
  filter_upwards [ae_restrict_of_ae (canonicalCellGradient_ae_cell Msh p),
    ae_restrict_mem Q.isOpen.measurableSet] with x hx hxQ
  obtain ⟨i,hi⟩ := mem_iUnion.mp
    (simplicialTopCellHull_cover Q Msh.complex Msh.finite_faces Msh.carrier_eq hxQ)
  rw [hx i hi]
  exact hp i x hi

theorem canonicalCellGradient_memLp
    (hQ : Bornology.IsBounded (Q : Set (E d)))
    (p : matchedLocalPk (fun _ : simplicialTopCells Msh.complex => k)
      (simplicialTopCellHull Msh.complex)) {A : ℝ}
    (hp : ∀ i x, x∈simplicialTopCellHull Msh.complex i → ‖gradient (p.val i).val x‖≤A) :
    MemLp (canonicalCellGradient Msh p) 2 (volume.restrict (Q : Set (E d))) := by
  letI : IsFiniteMeasure (volume.restrict (Q : Set (E d))) :=
    isFiniteMeasure_restrict.mpr hQ.measure_lt_top.ne
  exact MemLp.of_bound (canonicalCellGradient_measurable Msh p).aestronglyMeasurable
    A (canonicalCellGradient_ae_bound Msh p hp)

end GradientField
end RitzPk.Completion.Geometry.Host
