import RitzPk.Completion.Geometry.HostFreeProbeGradient
import RitzPk.Completion.Geometry.HostChartTransport
import RitzPk.Completion.Core.PolynomialNodalBounds
import RitzMain.Realization.AffineNodalEssentialSup

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

theorem freeProbe_ae_norm_le_sup {M : MappedMesh D} {degree : Fin M.n → ℕ}
    (v : FreeMappedProbe M degree) (hv : freeMappedSup v≠⊤) :
    ∀ᵐ x ∂volume.restrict (D : Set (E d)), ‖v.value x‖≤(freeMappedSup v).toReal := by
  have h := enorm_ae_le_eLpNormEssSup (v.value : E d → ℝ)
    (volume.restrict (D : Set (E d)))
  rw [← eLpNorm_exponent_top] at h
  filter_upwards [h] with x hx
  simpa only [freeMappedSup,toReal_enorm] using
    (ENNReal.toReal_le_toReal enorm_ne_top hv).mpr hx

/-- Bounds at ALL reference nodes follow from the actual essential
supremum, even though the free probe itself is only an L2 class. -/
theorem freeProbe_reference_polynomial_bound (R : FixedRealization D)
    (degree : Fin R.mesh.n → ℕ) (v : FreeMappedProbe R.mesh degree)
    (hv : freeMappedSup v≠⊤) (i : Fin R.mesh.n) (c : Coefficients d (degree i))
    (hc : v.value =ᵐ[volume.restrict ((R.mesh.T i).cell∩(D : Set (E d)))]
      (R.mesh.T i).physicalPolynomial c) :
    ∀ ξ∈(R.mesh.T i).refCell, |evalPolynomial c ξ|≤(freeMappedSup v).toReal := by
  have hp := (ae_restrict_iff'
    ((R.mesh.T i).compactCell.measurableSet.inter D.isOpen.measurableSet)).mp hc
  have hs := (ae_restrict_iff' D.isOpen.measurableSet).mp (freeProbe_ae_norm_le_sup v hv)
  have hcell : ∀ᵐ x ∂volume.restrict (R.mesh.T i).cell,
      ‖(R.mesh.T i).physicalPolynomial c x‖≤(freeMappedSup v).toReal := by
    filter_upwards [ae_restrict_of_ae hp,ae_restrict_of_ae hs,
      CompatibleNodal.ae_cell_interior R i] with x hpoly hsup hx
    rw [← hpoly ⟨interior_subset hx,R.mesh.interiorsFit i hx⟩]
    exact hsup (R.mesh.interiorsFit i hx)
  have href := closedCell_ae_forward (R.mesh.T i) (R.chartBiLipschitz i) hcell
  have href' : ∀ᵐ ξ ∂volume.restrict (R.mesh.T i).refCell,
      ‖evalPolynomial c ξ‖≤(freeMappedSup v).toReal := by
    filter_upwards [href,ae_restrict_mem (chart_ref_compact (R.mesh.T i)).measurableSet]
      with ξ hξ hξref
    rw [← (R.mesh.T i).physicalPolynomial_forward c hξref]
    exact hξ
  have hint : ∀ᵐ ξ ∂(volume : Measure (E d)),
      ξ∈interior (R.mesh.T i).refCell → ‖evalPolynomial c ξ‖≤(freeMappedSup v).toReal := by
    filter_upwards [(ae_restrict_iff' (chart_ref_compact (R.mesh.T i)).measurableSet).mp href']
      with ξ hξ hξint
    exact hξ (interior_subset hξint)
  intro ξ hξ
  have hcl : ξ∈closure (interior (R.mesh.T i).refCell) := by
    have hb := affineBasisHull_subset_closure_interior (CompatibleNodal.referenceBasis R.mesh i)
    simpa only [affineBasisHull,CompatibleNodal.referenceBasis_hull] using
      hb (by simpa only [affineBasisHull,CompatibleNodal.referenceBasis_hull] using hξ)
  simpa only [Real.norm_eq_abs] using
    continuous_norm_le_on_closure_of_ae_le_on_open (evalPolynomial c)
      (evalPolynomial_contDiff c).continuous isOpen_interior _ hint hcl

/-- The fixed full lattice supplies a uniform reference derivative
bound. This is an inverse estimate for every degree-k polynomial. -/
theorem referencePolynomial_derivative_le {k : ℕ} (hk : 0<k)
    {C B : ℝ} (hC : 0≤C) (hB : 0≤B)
    (bound : ∀ a : BaryIndex d k, ∀ z∈Icc (0 : Fin (d+1) → ℝ) 1,
      ‖fderiv ℝ (PolynomialNodal.cardinalModel d k a) z‖≤C)
    (M : MappedMesh D) (i : Fin M.n) {r : ℝ} (hr : 0<r)
    (href : r≤physicalInradius (M.T i).refCell) (p : totalDegreeSpace d k)
    (hp : ∀ ξ∈(M.T i).refCell, |p.val ξ|≤B) {ξ : E d} (hξ : ξ∈(M.T i).refCell) :
    ‖fderiv ℝ p.val ξ‖≤(Fintype.card (BaryIndex d k) : ℝ)*C*
      (((d+1 : ℕ) : ℝ)/r)*B := by
  have hn (a : BaryIndex d k) :
      |latticeEval (CompatibleNodal.referenceBasis M i) p a|≤B := by
    apply hp
    rw [← CompatibleNodal.referenceBasis_hull]
    exact latticeNode_mem _ hk a
  have h := PolynomialNodal.latticeLift_derivative_le hC hB bound M i hr href
    (latticeEval (CompatibleNodal.referenceBasis M i) p) hn hξ
  simpa only [lattice_reproduce _ hk p] using h

theorem physicalPolynomial_lipschitz_of_bound {k : ℕ} (hk : 0<k)
    {C B : ℝ} (hC : 0≤C) (hB : 0≤B)
    (bound : ∀ a : BaryIndex d k, ∀ z∈Icc (0 : Fin (d+1) → ℝ) 1,
      ‖fderiv ℝ (PolynomialNodal.cardinalModel d k a) z‖≤C)
    (M : MappedMesh D) (i : Fin M.n) {r : ℝ} (hr : 0<r)
    (href : r≤physicalInradius (M.T i).refCell) {L : ℝ≥0}
    (hinv : LipschitzOnWith L (M.T i).inverse (M.T i).cell)
    (c : Coefficients d k) (hc : ∀ ξ∈(M.T i).refCell, |evalPolynomial c ξ|≤B) :
    LipschitzOnWith
      ⟨(Fintype.card (BaryIndex d k) : ℝ)*C*(((d+1 : ℕ) : ℝ)/r)*B*(L : ℝ),
        by positivity⟩ ((M.T i).physicalPolynomial c) (M.T i).cell := by
  let p : totalDegreeSpace d k := ⟨evalPolynomial c,⟨c,rfl⟩⟩
  let A : ℝ≥0 := ⟨(Fintype.card (BaryIndex d k) : ℝ)*C*(((d+1 : ℕ) : ℝ)/r)*B,
    by positivity⟩
  have hconv : Convex ℝ (M.T i).refCell := by
    rw [M.refSimplex i]
    exact convex_convexHull ℝ _
  have hLip : LipschitzOnWith A (evalPolynomial c) (M.T i).refCell := by
    apply hconv.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x _ => (evalPolynomial_contDiff c).differentiable (by simp) x)
    intro x hx
    apply NNReal.coe_le_coe.mp
    exact referencePolynomial_derivative_le hk hC hB bound M i hr href p hc hx
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  calc
    dist ((M.T i).physicalPolynomial c x) ((M.T i).physicalPolynomial c y) ≤
        (A : ℝ)*dist ((M.T i).inverse x) ((M.T i).inverse y) :=
      hLip.dist_le_mul _ ((M.T i).mapsInverse hx) _ ((M.T i).mapsInverse hy)
    _ ≤ (A : ℝ)*((L : ℝ)*dist x y) :=
      mul_le_mul_of_nonneg_left (hinv.dist_le_mul x hx y hy) A.coe_nonneg
    _ = _ := by change _ = ((A : ℝ)*(L : ℝ))*dist x y; ring

/-- A genuine uniform constant for the entire free polynomial space
on every admitted mesh with the displayed fixed coarse geometry. -/
theorem exists_uniform_freeProbe_gradient_bound (d k : ℕ) (hk : 1≤k)
    (r : ℝ) (hr : 0<r) (L : ℝ≥0) :
    ∃ C : ℝ, 0<C ∧ ∀ (D : TopologicalSpace.Opens (E d)) (R : FixedRealization D),
      (∀ i, r≤physicalInradius (R.mesh.T i).refCell) →
      (∀ i, LipschitzOnWith L (R.mesh.T i).inverse (R.mesh.T i).cell) →
      ∀ v : FreeMappedProbe R.mesh (fun _=>k), freeMappedSup v≠⊤ →
        ∀ᵐ x ∂volume.restrict (D : Set (E d)), ‖v.gradient x‖≤C*(freeMappedSup v).toReal := by
  obtain ⟨C₀,hC₀,hbound⟩ := PolynomialNodal.exists_cardinalModel_bound d k
  let A : ℝ := (Fintype.card (BaryIndex d k) : ℝ)*C₀*(((d+1 : ℕ) : ℝ)/r)*(L : ℝ)
  have hA : 0≤A := by dsimp only [A]; positivity
  refine ⟨A+1,by linarith,?_⟩
  intro D R href hinv v hv
  have hcell (i : Fin R.mesh.n) : ∀ᵐ x ∂volume.restrict (R.mesh.T i).cell,
      ‖v.gradient x‖≤(A+1)*(freeMappedSup v).toReal := by
    obtain ⟨c,hc⟩ := v.polynomial i
    have hpoly := freeProbe_reference_polynomial_bound R (fun _=>k) v hv i c hc
    have hLip := physicalPolynomial_lipschitz_of_bound (by omega : 0<k) hC₀.le
      ENNReal.toReal_nonneg hbound R.mesh i hr (href i) (hinv i) c hpoly
    have hg := freeProbe_gradient_le_of_cell_lipschitz R (fun _=>k) v i hLip hc
    filter_upwards [hg] with x hx
    have he : (Fintype.card (BaryIndex d k) : ℝ)*C₀*(((d+1 : ℕ) : ℝ)/r)*
        (freeMappedSup v).toReal*(L : ℝ)=A*(freeMappedSup v).toReal := by dsimp only [A]; ring
    change ‖v.gradient x‖≤(Fintype.card (BaryIndex d k) : ℝ)*C₀*
      (((d+1 : ℕ) : ℝ)/r)*(freeMappedSup v).toReal*(L : ℝ) at hx
    rw [he] at hx
    exact hx.trans (mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg)
  have hcells : ∀ i : Fin R.mesh.n, ∀ᵐ x ∂volume,
      x∈(R.mesh.T i).cell → ‖v.gradient x‖≤(A+1)*(freeMappedSup v).toReal := fun i =>
    (ae_restrict_iff' (R.mesh.T i).compactCell.measurableSet).mp (hcell i)
  apply (ae_restrict_iff' D.isOpen.measurableSet).mpr
  filter_upwards [ae_all_iff.mpr hcells,R.mesh.ae_cover] with x hx hcover hxD
  obtain ⟨i,hi⟩ := hcover hxD
  exact hx i hi

/-- The actual reaction of any entire H01 dual. Its L1 gradient is
written explicitly; bounding it uniformly is a separate duty of the
coarse-dual constructor, not an assumed completion estimate. -/
theorem freeProbe_reaction_of_gradient_bound {M : MappedMesh D}
    {degree : Fin M.n → ℕ} (v : FreeMappedProbe M degree) (z : H01 D)
    {A : ℝ} (hA : 0≤A)
    (hgrad : ∀ᵐ x ∂volume.restrict (D : Set (E d)), ‖v.gradient x‖≤A) :
    |freeMappedPair v z|≤A*(∫ x in (D : Set (E d)), ‖H01_gradient D z x‖) := by
  letI : IsFiniteMeasure (volume.restrict (D : Set (E d))) :=
    isFiniteMeasure_restrict.mpr M.bounded.measure_lt_top.ne
  have hz : Integrable (fun x => ‖H01_gradient D z x‖)
      (volume.restrict (D : Set (E d))) :=
    ((Lp.memLp (H01_gradient D z)).restrict _).norm.integrable (by norm_num)
  rw [← Real.norm_eq_abs]
  change ‖∫ x in (D : Set (E d)), inner ℝ (v.gradient x) (H01_gradient D z x)‖≤_
  calc
    _ ≤ ∫ x in (D : Set (E d)), A*‖H01_gradient D z x‖ := by
      apply norm_integral_le_of_norm_le (hz.const_mul A)
      filter_upwards [hgrad] with x hx
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    _ = _ := integral_const_mul A _

/-- Common coarse geometry supplies the full free-probe reaction bound
with the actual dual gradient integral left visible. The constant is
selected before the domain, mesh, source, dual and free probe. -/
theorem exists_uniform_freeProbe_reaction_bound (d k : ℕ) (hk : 1≤k)
    (r : ℝ) (hr : 0<r) (L : ℝ≥0) :
    ∃ C : ℝ, 0<C ∧ ∀ (D : TopologicalSpace.Opens (E d)) (R : FixedRealization D),
      (∀ i, r≤physicalInradius (R.mesh.T i).refCell) →
      (∀ i, LipschitzOnWith L (R.mesh.T i).inverse (R.mesh.T i).cell) →
      ∀ (v : FreeMappedProbe R.mesh (fun _=>k)) (z : H01 D), freeMappedSup v≠⊤ →
        |freeMappedPair v z|≤(C*(freeMappedSup v).toReal)*
          (∫ x in (D : Set (E d)), ‖H01_gradient D z x‖) := by
  obtain ⟨C,hC,hbound⟩ := exists_uniform_freeProbe_gradient_bound d k hk r hr L
  refine ⟨C,hC,?_⟩
  intro D R href hinv v z hv
  exact freeProbe_reaction_of_gradient_bound v z
    (mul_nonneg hC.le ENNReal.toReal_nonneg) (hbound D R href hinv v hv)

end RitzPk.Completion.Geometry.Host
