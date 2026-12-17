import RitzPk.Completion.Public.RegularSmoothStep

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FilteredLift
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.AffineInterpolation
open RitzPk.Completion.Geometry BoundaryProjection CompatibleNodal PersistentFixed
open PolynomialHistory PolynomialHistory.ClosedFaces
open PolynomialHistory.NodalImage (RefShape)
open Set Metric
open scoped Classical BigOperators NNReal Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- An oscillation estimate on the full closed simplex is enough.
The difference is known to vanish at the vertices. -/
private theorem node_secants (M : MappedMesh Ω) (i : Fin M.n)
    {K A : ℝ} (hk : 0 ≤ K) (ha : 0 ≤ A)
    (hs : (∑ j, ‖coordDerivative (referenceBasis M i) j‖) * diam (M.T i).refCell ≤ K)
    (u : E d → E d) (hu : ∀ x ∈ (M.T i).refCell, DifferentiableAt ℝ u x)
    (ho : ∀ x ∈ (M.T i).refCell, ∀ y ∈ (M.T i).refCell,
      ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ A)
    (hz : ∀ j, u (M.vertices i j) = 0) :
    ∀ x ∈ (M.T i).refCell, ∀ y ∈ (M.T i).refCell,
      dist (u x) (u y) ≤ K * A * dist x y := by
  have hc : Convex ℝ (M.T i).refCell := by rw [M.refSimplex]; exact convex_convexHull ℝ _
  have hbound (z : E d) (hz' : z ∈ (M.T i).refCell) : ‖fderiv ℝ u z‖ ≤ K * A := by
    let D := fderiv ℝ u z
    let p := firstOrderAffine z (u z) D
    have hr (j : Fin (d+1)) : dist (p (M.vertices i j)) 0 ≤ A * diam (M.T i).refCell := by
      have hder (w : E d) (hw : w ∈ (M.T i).refCell) :
          HasFDerivWithinAt (fun t => u t - p t) (fderiv ℝ u w-D) (M.T i).refCell w := by
        have hp : HasFDerivAt (fun t => p t) D w := by
          simpa only [p,firstOrderAffine_apply,map_sub] using
            ((D.hasFDerivAt (x := w)).sub_const (D z)).const_add (u z)
        exact ((hu w hw).hasFDerivAt.sub hp).hasFDerivWithinAt
      have hv := reference_vertex_mem M i j
      have hm := (hc.norm_image_sub_le_of_norm_hasFDerivWithin_le hder
        (fun w hw => ho w hw z hz') hz' hv).trans
        (mul_le_mul_of_nonneg_left
          (show ‖M.vertices i j - z‖ ≤ diam (M.T i).refCell by
            rw [← dist_eq_norm]
            exact dist_le_diam_of_mem (M.T i).boundedRef hv hz') ha)
      have hpz : p z = u z := by simp [p]
      simpa only [hz j,hpz,sub_self,sub_zero,zero_sub,norm_neg,dist_zero_right] using hm
    have he : p = nodal (referenceBasis M i) (fun j => p (M.vertices i j)) :=
      nodal_unique _ _ _ (fun _ => rfl)
    apply D.opNorm_le_bound (mul_nonneg hk ha)
    intro v
    have h := nodal_dist M i hs ha (fun j => p (M.vertices i j)) 0 hr (z+v) z
    rw [← he,dist_eq_norm,dist_eq_norm] at h
    simpa only [p,firstOrderAffine_apply,add_sub_cancel_left,add_sub_cancel_right,
      sub_self,map_zero,add_zero] using h
  intro x hx y hy
  simpa only [dist_eq_norm] using hc.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hu z hz).hasFDerivAt.hasFDerivWithinAt) hbound hy hx

variable (P : ClosedFaces Ω 1)

private theorem final_secants
    (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    {κ B : ℝ} (hk : 0 < κ) (hb : 0 < B)
    (T : RawSubdivision P.realization) (hs : RefShape T.mesh κ)
    (i : Fin T.mesh.n) (g : E d → E d) (e : E d → E d)
    (hg : AtOrder 2 (T.mesh.T i).refCell B g)
    (hv : ∀ j, e (T.mesh.vertices i j) = 0)
    (he : ∀ x ∈ (T.mesh.T i).refCell, g x = (T.mesh.T i).forward x + e x) :
    ∀ x ∈ (T.mesh.T i).refCell, ∀ y ∈ (T.mesh.T i).refCell,
      dist (e x) (e y) ≤
        (((d+1 : ℕ) : ℝ) * (κ*(B+1)) + 1) * oldDerivativeModulus P.realization
          (FixedChart.commonChartBound P.realization*T.mesh.maxDiameter) * dist x y := by
  let R := P.realization
  let W := (T.mesh.T i).refCell
  let f := (T.mesh.T i).forward
  let K := ((d+1 : ℕ) : ℝ)*κ
  let L := FixedChart.commonChartBound R * T.mesh.maxDiameter
  let a := oldDerivativeModulus R L
  have ha : 0 ≤ a := volumeVariation_nonnegative _ _
  have hla : L ≤ a := (le_abs_self _).trans (volumeVariation_lower_bound R L)
  have hw : (∑ j, ‖coordDerivative (referenceBasis T.mesh i) j‖) * diam W ≤ K := by
    have hir := (hs i).1
    have hshape := (hs i).2
    unfold W
    rw [← referenceBasis_hull T.mesh i] at hir hshape ⊢
    simpa only [Fintype.card_fin,K] using
      sum_coordDerivative_mul_diam_le_of_shape (referenceBasis T.mesh i) hir hshape
  have hc : Convex ℝ W := by unfold W; rw [T.mesh.refSimplex]; exact convex_convexHull ℝ _
  have hf (z : E d) (hz : z ∈ W) : DifferentiableAt ℝ f z := by
    unfold f
    rw [T.forward_eq i]
    let V := reg (T.parent i)
    exact (V.regular.contDiffAt
      (V.neighborhood_open.mem_nhds (V.contains (T.referenceInto i hz)))).differentiableAt (by simp)
  let u := fun z => g z - f z
  have hu (z : E d) (hz : z ∈ W) :
      HasFDerivAt u (fderiv ℝ g z - fderiv ℝ f z) z :=
    ((hg.1 z hz).differentiableAt (by norm_num)).hasFDerivAt.sub (hf z hz).hasFDerivAt
  have ho (x : E d) (hx : x ∈ W) (y : E d) (hy : y ∈ W) :
      ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ (B+1)*a := by
    have hxy : dist x y ≤ L :=
      (dist_le_diam_of_mem (T.mesh.T i).boundedRef hx hy).trans (T.reference_diameter_le i)
    have h₁ : ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ B*a := by
      rw [← first_difference_norm]
      exact (last_lip (n := 1) hc hg.1 hg.2 x hx y hy).trans
        (mul_le_mul_of_nonneg_left (hxy.trans hla) hb.le)
    have h₂ : ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ a := by
      unfold f
      rw [T.forward_eq i]
      exact derivative_pair R reg (T.parent i) (T.referenceInto i hx) (T.referenceInto i hy) hxy
    rw [(hu x hx).fderiv,(hu y hy).fderiv,
      show (fderiv ℝ g x - fderiv ℝ f x) - (fderiv ℝ g y - fderiv ℝ f y) =
        (fderiv ℝ g x - fderiv ℝ g y) - (fderiv ℝ f x - fderiv ℝ f y) by abel]
    exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have heq (z : E d) (hz : z ∈ W) : u z = e z := by
    unfold u f
    rw [he _ hz,add_sub_cancel_left]
  have hz (j : Fin (d+1)) : u (T.mesh.vertices i j) = 0 :=
    (heq _ (reference_vertex_mem T.mesh i j)).trans (hv j)
  have hk' : 0 ≤ K := by unfold K; positivity
  intro x hx y hy
  rw [← heq x hx,← heq y hy]
  apply (node_secants T.mesh i hk' (mul_nonneg (by positivity : 0 ≤ B+1) ha)
    hw u (fun z h => (hu z h).differentiableAt) ho hz _ hx _ hy).trans
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  change K*((B+1)*a) ≤ (((d+1:ℕ):ℝ)*(κ*(B+1))+1)*a
  unfold K
  linarith only [ha]

set_option maxHeartbeats 2300000 in
theorem smooth_project (hd : 0 < d)
    (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    {κ B : ℝ} (hk : 0 < κ) (hb : 0 < B) :
    ∃ t : ℝ, 0 < t ∧ ∀ T : RawSubdivision P.realization, RefShape T.mesh κ →
      0 < T.mesh.maxDiameter → P.rate t T.mesh.maxDiameter ≤ 1/2 →
      ∀ (n : ℕ) (Q : ℕ → Fin T.mesh.n → (E d → E d) → Prop),
      (∀ r i g, Q r i g → Regular P T i g) →
      (∀ i, Q 0 i (Prism.referenceSecant T.mesh i)) → Advances P T n Q →
      (∀ i g, Q P.count i g → AtOrder 2 (T.mesh.T i).refCell B g) →
      ∃ Z : ProjectionAt P T (P.rate t T.mesh.maxDiameter), ∀ i, Q P.count i (Z.g i) := by
  let t := κ*(B+1)
  have ht : 0 < t := by unfold t; positivity
  have hkt : κ ≤ t := by unfold t; nlinarith
  refine ⟨t,ht,?_⟩
  intro T hs hh small n Q hQ base step ht₂
  have hs' : RefShape T.mesh t := fun i => ⟨(hs i).1,(hs i).2.trans hkt⟩
  apply project_via_threshold P T Q hQ reg ht hs' hh le_rfl small
  intro ε hε hε' he
  obtain ⟨L,hL,hsec⟩ := clear_secants hd hk n
  have hw : StepBound T.mesh n L := by
    intro U e A hpos hv hse
    exact hsec T.mesh U e hs hpos hv hse
  obtain ⟨e,H⟩ := progress P T n Q base step hL hw hε he Finset.univ
  refine ⟨e,H.coherent,H.vertices,H.fixed,H.interior,H.unchanged,H.charts,?_⟩
  intro i x hx y hy
  obtain ⟨g,hg,hchart⟩ := H.charts i
  rw [Finset.card_univ,Fintype.card_fin] at hg
  apply (final_secants P reg hk hb T hs i g (e i) (ht₂ i g hg)
    (H.vertices i) hchart x hx y hy).trans
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  apply hε'.trans
  exact le_mul_of_one_le_left hε.le
    (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))

end RitzPk.Completion.Public.FilteredLift
