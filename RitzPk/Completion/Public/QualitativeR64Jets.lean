import RitzPk.Completion.Public.PolynomialLowerTaylor
import RitzPk.Completion.Public.PolynomialC1Secants
import RitzPk.Completion.Geometry.PersistentFixedApproximation

/-!
# Derivatives of the true nodal deformation on a Lipschitz original grid

At almost every fixed physical point, subtract the tangent of the
original chart at the corresponding reference point. The cost of
recovering the derivative is paid with this child's own diameter.
No uniform smallness of the Lipschitz displacement is used.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.QualitativeFlow
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open PolynomialHistory.NodalImage
open Set Metric Filter MeasureTheory
open scoped Classical NNReal Topology

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)} {κ : ℝ}

private theorem tangent_close (hd : 0 < d) (hq : 0 < q) (hk : 0 < κ)
    {g : E d → E d} {A : E d →L[ℝ] E d} {z : E d} (hg : HasFDerivAt g A z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (M : MappedMesh Ω) (i : Fin M.n), RefShape M κ →
      (M.T i).forward = g → z ∈ (M.T i).refCell → diam (M.T i).refCell < δ →
      dist (fderiv ℝ (poly M q i) z) A < ε := by
  obtain ⟨C,hC,hr⟩ := canonical_node_rates (d := d) hq
  obtain ⟨B,hB,hb⟩ := AffineSimplexNormalization.exists_uniform_normalization
    hd (FixedGrid.canonicalBasis d) κ hk
  let a := ε / (2 * (C 1 * B))
  have hc := hC 1
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨δ,hδ,hrem⟩ := FixedNodal.remainder_bound_map hg ha
  refine ⟨δ,hδ,?_⟩
  intro M i hshape he hz hsmall
  let b := CompatibleNodal.referenceBasis M i
  have hh : affineBasisHull b = (M.T i).refCell := CompatibleNodal.referenceBasis_hull M i
  have hp : 0 < physicalInradius (affineBasisHull b) := by rw [hh]; exact (hshape i).1
  have hs : diam (affineBasisHull b) / physicalInradius (affineBasisHull b) ≤ κ :=
    by rw [hh]; exact (hshape i).2
  let D := diam (M.T i).refCell
  have hD : 0 < D := by
    simpa only [hh,D] using
      (AffineSimplexNormalization.physical_ball_of_shape hd b hk hp hs).1
  have hmap : AffineControl (toRaw M i) D B := by
    have hm := hb b hp hs
    rw [hh] at hm
    exact hm
  let v := g z - A z
  let p := fun x => v + A x
  have ht : VectorPolynomial q p := by
    intro t
    exact totalDegreeSpace_mono hq (affine_mem_totalDegree_one (v t)
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) t).comp A))
  have hu (x) (hx : x ∈ (M.T i).refCell) : dist ((M.T i).forward x) (p x) ≤ a * D := by
    have hxz := dist_le_diam_of_mem (M.T i).boundedRef hx hz
    rw [he,dist_eq_norm,show g x - p x = g x - g z - A (x-z) by unfold p v; rw [map_sub]; abel]
    exact (hrem x (hxz.trans_lt hsmall)).trans
      (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm,D] using hxz) ha.le)
  obtain ⟨f,hf,hf₀,hrepr⟩ := normalized_remainder M i hq ht (mul_pos ha hD) hu
  let w := f ∘ (toRaw M i).symm
  have hw : ContDiff ℝ ⊤ w := (vector_poly_pullback hf (toRaw M i).symm).smooth
  have hw' : ‖fderiv ℝ w z‖ ≤ C 1 * (B/D) := by
    have h := (ChildAffine.iteratedFDeriv_comp_affine_norm f (toRaw M i).symm 1 z).trans
      (mul_le_mul (hr f hf hf₀ 1 _ (toRaw_into M i hz))
        (pow_le_pow_left₀ (norm_nonneg _) (control_symm hmap hD hB) 1)
        (by positivity) hc.le)
    simpa only [w,D,norm_iteratedFDeriv_one,pow_one] using h
  have hj : HasFDerivAt (poly M q i) (A + (a*D) • fderiv ℝ w z) z := by
    rw [hrepr]
    exact (A.hasFDerivAt.const_add v).add
      ((hw.differentiable (by simp) z).hasFDerivAt.const_smul (a*D))
  rw [hj.fderiv,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_pos (mul_pos ha hD)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hw' (mul_pos ha hD).le)
  calc
    _ = ε/2 := by unfold a; field_simp [hD.ne',hc.ne',hB.ne']
    _ < ε := half_lt_self hε

/-- Arbitrary choices of adjacent fine cells are harmless. For the
derivative identification the countable union of interfaces is null. -/
theorem deformation_derivatives (hd : 0 < d) (hq : 0 < q) (hk : 0 < κ)
    (R : FixedRealization Ω) (S : ℕ → RawSubdivision R)
    (hs : ∀ m, RefShape (S m).mesh κ)
    (hf : Tendsto (fun m => (S m).mesh.maxDiameter) atTop (𝓝 0))
    (e : ℕ → E d → E d)
    (he : ∀ m, EqOn (e m) (nodal (S m).mesh q) (closure (Ω : Set (E d)))) :
    ∀ᵐ x ∂volume, x ∈ (Ω : Set (E d)) →
      Tendsto (fun m => fderiv ℝ (e m) x) atTop (𝓝 (ContinuousLinearMap.id ℝ (E d))) := by
  have hgood : ∀ᵐ x ∂volume, ∀ m, ∀ i : Fin (S m).mesh.n,
      x ∈ ((S m).mesh.T i).cell → x ∈ interior ((S m).mesh.T i).cell := by
    apply ae_all_iff.mpr
    intro m
    apply ae_all_iff.mpr
    intro i
    exact (ae_restrict_iff' ((S m).mesh.T i).compactCell.measurableSet).mp
      (CompatibleNodal.ae_cell_interior (S m).realization i)
  have hparent : ∀ᵐ x ∂volume, ∀ i, x ∈ (R.mesh.T i).cell →
      Tendsto (fun m => fderiv ℝ (e m) x) atTop (𝓝 (ContinuousLinearMap.id ℝ (E d))) := by
    apply ae_all_iff.mpr
    intro i
    apply (ae_restrict_iff' (R.mesh.T i).compactCell.measurableSet).mp
    filter_upwards [FixedGrid.original_ae_derivative_data R i,
      hgood.filter_mono (ae_mono Measure.restrict_le_self),ae_containing_child R S i]
        with x hx hi hcover
    obtain ⟨A,hA,hI,_,_⟩ := hx
    choose t ht hcell using hcover
    let z := (R.mesh.T i).inverse x
    have hz (m) : z ∈ ((S m).mesh.T (t m)).refCell := by
      have h := ((S m).mesh.T (t m)).mapsInverse (hcell m)
      simpa only [(S m).inverse_eq (t m), ht m, z] using h
    have hp : Tendsto (fun m => fderiv ℝ (poly (S m).mesh q (t m)) z)
        atTop (𝓝 A.toContinuousLinearMap) := by
      apply Metric.tendsto_atTop.mpr
      intro ε hε
      obtain ⟨δ,hδ,h⟩ := tangent_close (Ω := Ω) hd hq hk hA hε
      obtain ⟨N,hN⟩ := eventually_atTop.mp
        ((reference_diameter_tendsto R S hf t).eventually (gt_mem_nhds hδ))
      exact ⟨N,fun m hm => h (S m).mesh (t m) (hs m)
        (by rw [(S m).forward_eq (t m),ht m]) (hz m) (hN m hm)⟩
    have hc : Tendsto (fun m => (fderiv ℝ (poly (S m).mesh q (t m)) z).comp
        A.symm.toContinuousLinearMap) atTop
        (𝓝 (A.toContinuousLinearMap.comp A.symm.toContinuousLinearMap)) :=
      ((continuous_id.clm_comp_const A.symm.toContinuousLinearMap).tendsto
        A.toContinuousLinearMap).comp hp
    have hid : A.toContinuousLinearMap.comp A.symm.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ (E d) := by
      apply ContinuousLinearMap.ext
      intro v
      exact A.apply_symm_apply v
    rw [hid] at hc
    refine hc.congr' (Eventually.of_forall ?_)
    intro m
    symm
    let f := poly (S m).mesh q (t m)
    have hloc : e m =ᶠ[𝓝 x] f ∘ (R.mesh.T i).inverse := by
      filter_upwards [mem_interior_iff_mem_nhds.mp (hi m (t m) (hcell m))] with y hy
      have hy' : y ∈ closure (Ω : Set (E d)) := by
        rw [(S m).mesh.cover]
        exact mem_iUnion.mpr ⟨_,hy⟩
      have hn : nodal (S m).mesh q y = f (((S m).mesh.T (t m)).inverse y) :=
        nodal_on (S m).realization hq (t m) hy
      refine ((he m hy').trans hn).trans ?_
      simp only [Function.comp_apply,(S m).inverse_eq (t m),ht m]
    exact hloc.fderiv_eq.trans (((poly_smooth (S m).mesh q (t m)).differentiable
      (by simp) z).hasFDerivAt.comp x hI).fderiv
  filter_upwards [hparent] with x hx hxΩ
  have h := subset_closure hxΩ
  rw [R.mesh.cover] at h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  exact hx i hi

end RitzPk.Completion.Public.QualitativeFlow
