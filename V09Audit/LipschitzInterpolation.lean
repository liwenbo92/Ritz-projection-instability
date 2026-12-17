import RitzPk.CompactInterpolationLattice
import RitzPk.Completion.Core.FixedChartNodalConsistency
import RitzPk.Completion.Core.AffineSimplexNormalization
import RitzPk.Completion.Geometry.WeakHessian

/-! Degree-q interpolation of Lipschitz data on arbitrary shrinking
shape-regular subdivisions. Only interiors are used to glue the pieces. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.CompactInterpolation
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation Set Metric Completion.PolynomialNodal
open Filter MeasureTheory
open scoped Classical NNReal Topology Distributions
variable {d k : ℕ} {κ : ℝ} {S : Set (E d)} {f : E d → ℝ}

private abbrev BasisD (d : ℕ) := AffineBasis (Fin (d+1)) ℝ (E d)

private theorem slope (hd : 0 < d) (hk : 1 ≤ k) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : BasisD d),
    diam (affineBasisHull b) / physicalInradius (affineBasisHull b) ≤ κ →
    ∀ (x : E d), x ∈ affineBasisHull b → ∀ (f : E d → ℝ)
      (A : E d →L[ℝ] ℝ) (δ : ℝ), 0 ≤ δ →
    (∀ y ∈ affineBasisHull b, ‖f y-f x-A (y-x)‖ ≤ δ*‖y-x‖) →
      ‖(lift b k f).val x - f x‖ ≤ C*δ*diam (affineBasisHull b) ∧
      ‖fderiv ℝ (lift b k f).val x - A‖ ≤ C*δ := by
  letI : NeZero d := ⟨hd.ne'⟩
  obtain ⟨B,hB,hbound⟩ := cardinal_constants d k hκ
  let D := (Fintype.card (BaryIndex d k) : ℝ)*B
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨D+1,by positivity,?_⟩
  intro b hs x hx f A δ hδ he
  let T := affineBasisHull b
  have hr := physicalInradius_pos_of_nonempty_interior (affineBasisHull_isCompact b).isBounded
    (affineBasisHull_interior_nonempty b)
  have ht : 0 < diam T :=
    (Completion.AffineSimplexNormalization.physical_ball_of_shape hd b hκ hr hs).1
  let P : totalDegreeSpace d k :=
    ⟨fun y => (f x - A x) + A y,totalDegreeSpace_mono hk (affine_mem_totalDegree_one _ _)⟩
  have hxP : P.val x = f x := sub_add_cancel _ _
  have haP : fderiv ℝ P.val x = A := (A.hasFDerivAt.const_add (f x - A x)).fderiv
  let c := fun a : BaryIndex d k => f (latticeNode b a) - P.val (latticeNode b a)
  have hc (a : BaryIndex d k) : ‖c a‖ ≤ δ / diam T ^ k * diam T ^ (k+1) := by
    let y := latticeNode b a
    have hy : y ∈ T := latticeNode_mem b hk a
    have eq : c a = f y-f x-A (y-x) := by
      change f y - (f x - A x + A y) = _
      rw [map_sub]; ring
    rw [eq,pow_succ,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ ht.ne')]
    have hyx : ‖y-x‖ ≤ diam T := by
      rw [← dist_eq_norm]
      exact dist_le_diam_of_mem (affineBasisHull_isCompact b).isBounded hy hx
    exact (he y hy).trans (mul_le_mul_of_nonneg_left hyx hδ)
  obtain ⟨hv,hg⟩ := lattice_bound b c ht.le (by positivity) hc
    (fun a => hbound b T rfl hr hs a x hx)
  have e : (lift b k f).val - P.val = (latticeLift b c).val := lift_sub_polynomial b hk f P
  have ed : fderiv ℝ (lift b k f).val x - A = fderiv ℝ (latticeLift b c).val x := by
    rw [← e,fderiv_sub ((top_polynomial (lift b k f).property).differentiable (by simp) x)
      ((top_polynomial P.property).differentiable (by simp) x),haP]
  have eq : D * (δ / diam T ^ k) * diam T ^ k = D*δ := by
    rw [mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ ht.ne')]
  have le : D*δ ≤ (D+1)*δ := mul_le_mul_of_nonneg_right (by linarith) hδ
  constructor
  · have ev := congrFun e x
    rw [Pi.sub_apply,hxP] at ev
    rw [ev]
    rw [pow_succ,← mul_assoc,eq] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right le ht.le)
  · rw [ed]
    rw [eq] at hg
    exact hg.trans le

/-- The scalar component statement. The hypotheses on g only prescribe
the standard Lagrange polynomial on each cell interior. In particular,
the conclusion is independent of the choice of values on the faces. -/
theorem lipschitz_subdivisions (hd : 0 < d) (hk : 1 ≤ k) (hκ : 0 < κ)
    (hS : IsCompact S) {L : ℝ≥0} (hf : LipschitzOnWith L f S)
    (n : ℕ → ℕ) (b : ∀ j, Fin (n j) → AffineBasis (Fin (d+1)) ℝ (E d))
    (h : ℕ → ℝ) (ht : Tendsto h atTop (𝓝 0))
    (cover : ∀ j, S = ⋃ i, affineBasisHull (b j i))
    (small : ∀ j i, diam (affineBasisHull (b j i)) ≤ h j)
    (shape : ∀ j i, diam (affineBasisHull (b j i)) /
      physicalInradius (affineBasisHull (b j i)) ≤ κ)
    (g : ℕ → E d → ℝ)
    (hg : ∀ j i, EqOn (g j) (lift (b j i) k f).val (interior (affineBasisHull (b j i)))) :
    (∃ C : ℝ, 0 < C ∧ ∀ j i, ∀ x ∈ affineBasisHull (b j i),
      ‖(lift (b j i) k f).val x - f x‖ ≤ C*L*diam (affineBasisHull (b j i)) ∧
      ‖fderiv ℝ (lift (b j i) k f).val x‖ ≤ C*L) ∧
    (∀ᵐ x ∂volume.restrict S,
      Tendsto (fun j => fderiv ℝ (g j) x) atTop (𝓝 (fderiv ℝ f x))) ∧
    ∀ p : ℝ, 0 < p →
      Tendsto (fun j => ∫ x in S, ‖fderiv ℝ (g j) x - fderiv ℝ f x‖ ^ p) atTop (𝓝 0) := by
  obtain ⟨C,hC,estimate⟩ := slope hd hk hκ
  let T := fun j i => affineBasisHull (b j i)
  have sub (j i) : T j i ⊆ S := (subset_iUnion (T j) i).trans_eq (cover j).symm
  have bounds (j i) (x) (hx : x ∈ T j i) :
      ‖(lift (b j i) k f).val x - f x‖ ≤ C*L*diam (T j i) ∧
      ‖fderiv ℝ (lift (b j i) k f).val x‖ ≤ C*L := by
    have h₀ (y) (hy : y ∈ T j i) : ‖f y-f x-(0 : E d →L[ℝ] ℝ) (y-x)‖ ≤ (L:ℝ)*‖y-x‖ := by
      simpa only [zero_apply,sub_zero,dist_eq_norm] using
        hf.dist_le_mul y (sub j i hy) x (sub j i hx)
    simpa only [sub_zero] using estimate _ (shape j i) x hx f 0 L L.coe_nonneg h₀
  have good : ∀ᵐ x ∂volume.restrict S, ∀ j, ∃ i, x ∈ interior (T j i) := by
    apply ae_all_iff.mpr
    intro j
    have avoid : ∀ᵐ x ∂volume, ∀ i, x ∈ T j i → x ∈ interior (T j i) := by
      apply ae_all_iff.mpr
      intro i
      have cv : Convex ℝ (T j i) := convex_convexHull ℝ _
      filter_upwards [interior_ae_eq_of_null_frontier (cv.addHaar_frontier volume)] with y hy h
      exact Eq.mpr hy h
    filter_upwards [ae_restrict_of_ae avoid,ae_restrict_mem hS.measurableSet] with x hx hs
    obtain ⟨i,hi⟩ := mem_iUnion.mp ((cover j) ▸ hs : x ∈ ⋃ i, affineBasisHull (b j i))
    exact ⟨i,hx i hi⟩
  have loc (j i x) (hi : x ∈ interior (T j i)) :
      fderiv ℝ (g j) x = fderiv ℝ (lift (b j i) k f).val x :=
    (show g j =ᶠ[nhds x] (lift (b j i) k f).val from
      eventually_of_mem (isOpen_interior.mem_nhds hi) (fun _ hy => hg j i hy)).fderiv_eq
  have conv : ∀ᵐ x ∂volume.restrict S,
      Tendsto (fun j => fderiv ℝ (g j) x) atTop (𝓝 (fderiv ℝ f x)) := by
    filter_upwards [good,hf.ae_differentiableWithinAt (μ := volume) hS.measurableSet] with x hx hdif
    obtain ⟨i,hi⟩ := hx 0
    have hd' := hdif.differentiableAt (mem_of_superset (mem_interior_iff_mem_nhds.mp hi) (sub 0 i))
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,hr⟩ := Completion.FixedNodal.remainder_bound_of_hasFDerivAt
      hd'.hasFDerivAt (show 0 < ε/2/C by positivity)
    filter_upwards [ht.eventually (gt_mem_nhds hδ)] with j hj
    obtain ⟨l,hl⟩ := hx j
    have hv := interior_subset hl
    rw [loc j l x hl,dist_eq_norm]
    refine lt_of_le_of_lt (estimate _ (shape j l) x hv f _ (ε/2/C) (by positivity) ?_).2 ?_
    swap
    · rw [mul_div_cancel₀ _ hC.ne']; linarith
    intro y hy
    exact hr y ((dist_le_diam_of_mem (affineBasisHull_isCompact (b j l)).isBounded hy hv).trans_lt
      ((small j l).trans_lt hj))
  refine ⟨⟨C,hC,bounds⟩,conv,?_⟩
  intro p hp
  letI : IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa using (hS.isBounded.measure_lt_top (μ := volume))⟩
  have hm (j : ℕ) : AEStronglyMeasurable
      (fun x => ‖fderiv ℝ (g j) x - fderiv ℝ f x‖ ^ p) (volume.restrict S) :=
    (((measurable_fderiv ℝ (g j)).sub (measurable_fderiv ℝ f)).norm.pow_const p).aestronglyMeasurable
  have hb (j : ℕ) : ∀ᵐ x ∂volume.restrict S,
      ‖‖fderiv ℝ (g j) x - fderiv ℝ f x‖ ^ p‖ ≤ (C*L+L)^p := by
    filter_upwards [good] with x hx
    obtain ⟨i,hi⟩ := hx j
    rw [loc j i x hi,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    apply Real.rpow_le_rpow (norm_nonneg _) _ hp.le
    exact (norm_sub_le _ _).trans (add_le_add (bounds j i x (interior_subset hi)).2
      (norm_fderiv_le_of_lipschitzOn ℝ (mem_of_superset (mem_interior_iff_mem_nhds.mp hi) (sub j i)) hf))
  have hpw : ∀ᵐ x ∂volume.restrict S,
      Tendsto (fun j => ‖fderiv ℝ (g j) x - fderiv ℝ f x‖ ^ p) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [conv] with x hx
    have h₀ := hx.sub (tendsto_const_nhds (x := fderiv ℝ f x))
    simpa only [sub_self,norm_zero,Real.zero_rpow hp.ne'] using h₀.norm.rpow_const (Or.inr hp.le)
  simpa using tendsto_integral_of_dominated_convergence
    (fun _ : E d => (C*L+L)^p) hm (integrable_const _) hb hpw

end RitzPk.CompactInterpolation
