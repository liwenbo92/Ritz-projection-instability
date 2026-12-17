import RitzPk.Completion.Geometry.FreeProbeLocalization
import RitzPk.Completion.Geometry.HostCoarseInverse
import RitzPk.Interface.PolynomialMeshWeld

/-!
# Finite regularity of every full mapped free probe

Each actual finite polynomial has a bounded gradient on its compact
reference simplex. The actual inverse chart converts that into a whole
physical-cell Lipschitz bound, and local distribution uniqueness
identifies the original free gradient. Finitely many genuine cell
bounds produce a finite essential gradient bound. This constant may
depend on the mesh AND probe: it is used only to obtain a continuous
representative, never as the uniform low-H10 reaction constant.

All original free coefficients and arbitrary outer trace are retained.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open scoped NNReal ENNReal BigOperators Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

/-- A nonuniform but finite Lipschitz constant for every literal mapped
polynomial on its ENTIRE cell. No essential-supremum hypothesis or
fixed degree lower bound is needed for this regularity statement. -/
theorem exists_physicalPolynomial_lipschitz (R : FixedRealization D)
    (i : Fin R.mesh.n) {k : ℕ} (c : Coefficients d k) :
    ∃ C : ℝ≥0, LipschitzOnWith C ((R.mesh.T i).physicalPolynomial c) (R.mesh.T i).cell := by
  obtain ⟨B,hB⟩ := polynomialGradient_bound_on_compact
    (show evalPolynomial c∈totalDegreeSpace d k from ⟨c,rfl⟩)
    (chart_ref_compact (R.mesh.T i))
  have hconv : Convex ℝ (R.mesh.T i).refCell := by
    rw [R.mesh.refSimplex i]
    exact convex_convexHull ℝ _
  have href : LipschitzOnWith B (evalPolynomial c) (R.mesh.T i).refCell := by
    apply hconv.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x _ => (evalPolynomial_contDiff c).differentiable (by simp) x)
    intro x hx
    apply NNReal.coe_le_coe.mp
    simpa only [gradient,LinearIsometryEquiv.norm_map] using! hB x hx
  let L : ℝ≥0 := ⟨R.chartBound i,(R.chartBiLipschitz i).1.le⟩
  have hinv : LipschitzOnWith L (R.mesh.T i).inverse (R.mesh.T i).cell :=
    closedCell_inverse_lipschitz (R.mesh.T i) (R.chartBiLipschitz i)
  refine ⟨B*L,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  calc
    dist ((R.mesh.T i).physicalPolynomial c x) ((R.mesh.T i).physicalPolynomial c y)≤
        (B : ℝ)*dist ((R.mesh.T i).inverse x) ((R.mesh.T i).inverse y) :=
      href.dist_le_mul _ ((R.mesh.T i).mapsInverse hx) _ ((R.mesh.T i).mapsInverse hy)
    _≤(B : ℝ)*((L : ℝ)*dist x y) :=
      mul_le_mul_of_nonneg_left (hinv.dist_le_mul x hx y hy) B.coe_nonneg
    _=(B*L : ℝ≥0)*dist x y := by simp only [NNReal.coe_mul]; ring

/-- Finite essential gradient for the original arbitrary-trace free
probe. The witness is deliberately chosen AFTER the mesh and probe.
It cannot be used as a uniform host reaction constant. -/
theorem freeProbe_exists_finite_gradient_bound (R : FixedRealization D)
    (degree : Fin R.mesh.n → ℕ) (v : FreeMappedProbe R.mesh degree) :
    ∃ C : ℝ≥0, ∀ᵐ x ∂volume.restrict (D : Set (E d)), ‖v.gradient x‖≤C := by
  classical
  have hlocal (i : Fin R.mesh.n) : ∃ C : ℝ≥0,
      ∀ᵐ x ∂volume.restrict (R.mesh.T i).cell, ‖v.gradient x‖≤C := by
    obtain ⟨c,hc⟩ := v.polynomial i
    obtain ⟨C,hC⟩ := exists_physicalPolynomial_lipschitz R i c
    exact ⟨C,freeProbe_gradient_le_of_cell_lipschitz R degree v i hC hc⟩
  choose C hC using hlocal
  let B : ℝ≥0 := ∑ i, C i
  have hCB (i : Fin R.mesh.n) : C i≤B :=
    Finset.single_le_sum (fun j _ => (show (0 : ℝ≥0)≤C j from zero_le)) (Finset.mem_univ i)
  have hall : ∀ᵐ x ∂(volume : Measure (E d)), ∀ i : Fin R.mesh.n,
      x∈(R.mesh.T i).cell → ‖v.gradient x‖≤(C i : ℝ) :=
    ae_all_iff.mpr (fun i =>
      (ae_restrict_iff' (R.mesh.T i).compactCell.measurableSet).mp (hC i))
  refine ⟨B,(ae_restrict_iff' D.isOpen.measurableSet).mpr ?_⟩
  filter_upwards [hall,R.mesh.ae_cover] with x hx hcover hxD
  obtain ⟨i,hi⟩ := hcover hxD
  exact (hx i hi).trans (NNReal.coe_le_coe.mpr (hCB i))

/-- On each strictly interior physical ball, every finite full mapped
free probe has a genuine representative, obtained through the cutoff
ambient pair. The domain is allowed to have arbitrary outer trace. -/
theorem freeProbe_exists_lipschitz_on_interior_ball (R : FixedRealization D)
    (degree : Fin R.mesh.n → ℕ) (v : FreeMappedProbe R.mesh degree)
    (c : E d) {r : ℝ} (hr : 0<r)
    (hinside : closedBall c (4*r)⊆(D : Set (E d))) :
    ∃ (C : ℝ≥0) (g : E d → ℝ), LipschitzWith C g ∧
      (v.value : E d → ℝ) =ᵐ[volume.restrict (ball c r)] g ∧
      (v.gradient : E d → E d) =ᵐ[volume.restrict (ball c r)] gradient g := by
  obtain ⟨C,hC⟩ := freeProbe_exists_finite_gradient_bound R degree v
  have hsub : ball c r⊆(D : Set (E d)) := by
    intro x hx
    exact hinside (mem_closedBall.mpr ((mem_ball.mp hx).le.trans (by linarith)))
  have hCball := hC.filter_mono (ae_mono (Measure.restrict_mono_set volume hsub))
  obtain ⟨g,hg,hv,hgrad⟩ := freeProbe_exists_lipschitzRepresentative_on_ball v c hr hinside hCball
  exact ⟨C,g,hg,hv,hgrad⟩

end RitzPk.Completion.Geometry.Host
