import RitzPk.Completion.Public.RegularHolderJet

/-!
# Matching Hölder order on a filtered trace

Use the degree-m Taylor polynomial itself. The derivative of order m
of the polynomial part is constant, so we only need the weighted
residual. Its top derivative has size O(δ^α) on the raw cell.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FilteredLift
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.AffineInterpolation
open RitzPk.Completion.Geometry BoundaryProjection CompatibleNodal PersistentFixed
open RegularPhysical PolynomialHistory PolynomialHistory.ClosedFaces
open PolynomialHistory.NodalImage
open Set Metric Filter
open scoped Classical BigOperators NNReal Topology

variable {d q n m : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f g : E d → V} {S : Set (E d)}

variable {α A L K B H κ : ℝ}

/-- Taylor descent uses the positive diameter of the full child.
The marked face itself can be a single vertex. -/
theorem holder_model {u : E d → E d} (hs : Convex ℝ S) (hb : Bornology.IsBounded S)
    (hne : S.Nonempty) (hδ : 0 < diam S) (ha : 0 ≤ α) (hA : 0 ≤ A)
    (hu : Variation m S α A u) :
    ∃ p : E d → E d, VectorPolynomial m p ∧
      (∀ y ∈ S, dist (u y) (p y) ≤ A * diam S ^ α * diam S ^ m) ∧
      ∀ y ∈ S, JetEstimate.gap m p u y ≤ A * diam S ^ α := by
  obtain ⟨z,hz⟩ := hne
  obtain ⟨p,hp,hm,hk⟩ := PolynomialJets.of_contDiffAt hu.reg z hz
  have htop (y : E d) (hy : y ∈ S) : JetEstimate.gap m p u y ≤ A * diam S ^ α := by
    rw [JetEstimate.gap,hk y hy,hm m le_rfl]
    exact (hu.bound z hz y hy).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (dist_le_diam_of_mem hb hz hy) ha) hA)
  refine ⟨p,hp,?_,htop⟩
  have hmatch (j : ℕ) (hj : j ≤ m) : JetEstimate.gap j p u z = 0 := by
    rw [JetEstimate.gap,hm j hj,sub_self,norm_zero]
  let R := A * diam S ^ α / diam S
  have hr : 0 ≤ R := div_nonneg (mul_nonneg hA (Real.rpow_nonneg hδ.le _)) hδ.le
  have he : R * diam S = A * diam S ^ α := div_mul_cancel₀ _ hδ.ne'
  intro y hy
  have h := JetEstimate.descend hs hb hz hr p u (fun _ _ => (hp.smooth.of_le le_top).contDiffAt)
    hu.reg hmatch (fun w hw => (htop w hw).trans_eq he.symm) 0 (Nat.zero_le _) y hy
  rwa [JetEstimate.gap_zero,← dist_eq_norm,dist_comm,Nat.sub_zero,pow_succ',← mul_assoc,he] at h

set_option maxHeartbeats 2100000 in
theorem holder_anchor (d m : ℕ) (hm : 0 < m) (ha : 0 < α) (ha' : α ≤ 1)
    (hL : 0 < L) (hA : 0 < A) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : TopologicalSpace.Opens (E d)} (M : MappedMesh Ω)
      (U : Set (E d)) (i : Fin M.n) (e : Fin M.n → E d → E d) (a : Fin (d+1)),
      a ∈ marked M U i → ∀ u : E d → E d,
      (∀ y ∈ (M.T i).refCell, u y = e i (project M U i a y)) →
      Variation m (M.T i).refCell α A u →
      0 < diam (M.T i).refCell → AffineControl (toRaw M i) (diam (M.T i).refCell) L →
      ∀ c : E d →ᵃ[ℝ] ℝ, ‖c.linear.toContinuousLinearMap‖ * diam (M.T i).refCell ≤ K →
      (∀ x ∈ (M.T i).refCell, ‖c x‖ ≤ 1) →
        Variation m (M.T i).refCell α C (fun z =>
          c z • (u z - partialLift M U e m i (project M U i a z))) := by
  obtain ⟨F,hF,hnode⟩ := canonical_node_rates (d := d) hm
  obtain ⟨C,hC,hdis⟩ := partial_distance d m
  let b := (2+C)*A
  let cost := b*F m*L^m
  have hb : 0 < b := by unfold b; positivity
  have hcost : 0 < cost := mul_pos (mul_pos hb (hF _)) (pow_pos hL _)
  refine ⟨A+((m:ℝ)+1)*K*(A+cost),by positivity,?_⟩
  intro Ω M U i e a hj u he hu hH hM c hc hc'
  let S := (M.T i).refCell
  let H := diam S
  let π := project M U i a
  let v := fun z => partialLift M U e m i (π z)
  have hv : VectorPolynomial m v := fun t =>
    totalDegree_comp_affine (degree_partial M U e m i t) π
  have hs : Convex ℝ S := by
    unfold S
    rw [M.refSimplex]
    exact convex_convexHull ℝ _
  obtain ⟨p,hp,hval,hgap⟩ := holder_model hs (M.T i).boundedRef
    ⟨_,reference_vertex_mem M i 0⟩ hH ha.le hA.le hu
  have hpos : 0 < H := hH
  have htrace (y : E d) (hy : y ∈ M.referenceFace i (marked M U i)) :
      dist (e i y) (p y) ≤ A * H^α*H^m := by
    have h := referenceFace_subset M i _ hy
    have he' : u y = e i y := by
      rw [he y h,project_fixed M U i a hy,AffineMap.id_apply]
    exact he' ▸ hval y h
  let w : Fin M.n → E d → E d := fun _ => p
  have hd := hdis M U i e w (show 0 < A * H^α * H^m by positivity) htrace
  have hfull (y : E d) (hy : y ∈ S) : dist (p y) (v y) ≤ b * H^α*H^m := by
    have hmem : π y ∈ M.referenceFace i (marked M U i) := into_marked M U i hj hy
    have hr := hd (π y) (referenceFace_subset M i _ hmem)
    have hwp : partialLift M U w m i (π y) = p (π y) :=
      exact_at_degree M U w hm i p hp (fun _ _ => rfl) hmem
    rw [hwp] at hr
    have h1 : dist (p y) (e i (π y)) ≤ A*H^α*H^m := by
      rw [dist_comm,← show u y = e i (π y) from he y hy]
      exact hval y hy
    apply (dist_triangle (p y) (e i (π y)) (v y)).trans
    apply (add_le_add h1 ((dist_triangle (e i (π y)) (p (π y)) (v y)).trans
      (add_le_add (htrace _ hmem) (dist_comm _ _ |>.trans_le hr)))).trans_eq
    unfold b H S
    ring
  have hf : Variation m S α A (fun z => u z - v z) := by
    simpa only [add_zero] using hu.sub (Variation.polynomial (S := S) (α := α) hv)
  refine hf.weight ha ha' (add_pos hA hcost).le hK hs (M.T i).boundedRef ?_ c hc' hc
  intro x hx
  have hpoly := polynomial_gap M i hp hv hm hF hnode hH hL
    (show 0 < b * H^α * H^m by positivity) hM hfull hm hx
  have hr : ContDiffAt ℝ m v x := (hv.smooth.of_le le_top).contDiffAt
  rw [jet_sub (hu.reg x hx) hr,JetEstimate.gap,← dist_eq_norm]
  apply (dist_triangle _ (iteratedFDeriv ℝ m p x) _).trans
  rw [dist_comm (iteratedFDeriv ℝ m u x),dist_eq_norm,dist_eq_norm]
  apply (add_le_add (hgap x hx) hpoly).trans_eq
  change A*H^α + b*H^α*H^m*(F m*(L/H)^m) = (A+cost)*H^α
  unfold cost
  rw [div_pow]
  field_simp [hpos.ne'] <;> ring

variable (P : ClosedFaces Ω m)

def FaceVariation (α H : ℝ) : Prop :=
  ∀ a, Variation m (P.realization.mesh.referenceFace (P.cell a) (P.face a))
    α H (P.extension a).map

def VariationStep (κ α B C : ℝ) : Prop :=
  ∀ (T : RawSubdivision P.realization), RefShape T.mesh κ →
    ∀ (a : Fin P.count) (i : Fin T.mesh.n)
      (e : Fin T.mesh.n → E d → E d) (u v : E d → E d),
    Variation m (T.mesh.T i).refCell α B u → Regular P T i v →
    (∀ x ∈ (T.mesh.T i).refCell, u x = (T.mesh.T i).forward x + e i x) →
    (∀ x ∈ (T.mesh.T i).refCell, v x = (T.mesh.T i).forward x +
      clearFace T.mesh (wall P a) e m i x) →
    Variation m (T.mesh.T i).refCell α C v

set_option maxHeartbeats 4200000 in
theorem variation_step (hd : 0 < d) (hk : 0 < κ) (hb : 0 < B)
    (hm : 0 < m) (ha : 0 < α) (ha' : α ≤ 1) (hH : 0 ≤ H)
    (hface : FaceVariation P α H) :
    ∃ C : ℝ, 0 < C ∧ VariationStep P κ α B C := by
  let K := ((d+1:ℕ):ℝ) * κ
  let D := FixedChart.commonChartBound P.realization
  have hD : 0 < D := FixedChart.commonChartBound_pos _
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨L,hL,hN⟩ := AffineSimplexNormalization.exists_uniform_normalization
    hd (FixedGrid.canonicalBasis d) κ hk
  let A := K^m*(B*K^α) + (D*(D*K))^m*(H*(D*(D*K))^α)
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨C,hC,hanchor⟩ := holder_anchor d m hm ha ha' hL hA hK.le
  refine ⟨B+0+((d+1:ℕ):ℝ)*C,by positivity,?_⟩
  intro T hs a i e u v hu hv he hv'
  let M := T.mesh
  let S := (M.T i).refCell
  let U := wall P a
  let F := marked M U i
  let b := referenceBasis M i
  let π := project M U i
  let t := partialLift M U e m i
  obtain ⟨_,J,hJ,hJe⟩ := raw_contact P T a i
  have hs1 : 0 < physicalInradius (affineBasisHull b) := by
    rw [show affineBasisHull b = S from referenceBasis_hull M i]
    exact (hs i).1
  have hs2 : diam (affineBasisHull b)/physicalInradius (affineBasisHull b) ≤ κ := by
    rw [show affineBasisHull b = S from referenceBasis_hull M i]
    exact (hs i).2
  have hnorm := hN b hs1 hs2
  have hδ := (AffineSimplexNormalization.physical_ball_of_shape hd b hk hs1 hs2).1
  rw [show affineBasisHull b = S from referenceBasis_hull M i] at hnorm hδ
  have hweight : (∑ j, ‖coordDerivative b j‖) * diam S ≤ K := by
    rw [← show affineBasisHull b = S from referenceBasis_hull M i]
    simpa only [Fintype.card_fin,K] using! sum_coordDerivative_mul_diam_le_of_shape b hs1 hs2
  let r := fun j x => u (π j x) - (P.extension a).map (J (π j x))
  have hr (j : Fin (d+1)) (hj : j ∈ F) :
      Variation m S α A (r j) ∧ ∀ x ∈ S, r j x = e i (π j x) := by
    obtain ⟨hp,hπ,hJπ⟩ := projected_contact_metric P T a i J hJ hJe hK.le hweight j hj
    refine ⟨(hu.pull (π j) (fun _ hx => (hp hx).1) ha.le hb.le hK.le hπ).sub
      ((hface a).pull (J.comp (π j)) (hJ.comp hp) ha.le hH
      (by positivity : 0 ≤ D*(D*K)) hJπ),?_⟩
    intro x hx
    have hz : (P.extension a).map (J (π j x)) = (M.T i).forward (π j x) := hJe (hp hx)
    unfold r
    rw [hz,he _ (hp hx).1,add_sub_cancel_left]
  have ht : VectorPolynomial m t := degree_partial M U e m i
  let w := fun j x => b.coord j x • (r j x - t (π j x))
  have hw (j : Fin (d+1)) (hj : j ∈ F) : Variation m S α C (w j) := by
    obtain ⟨hu',he'⟩ := hr j hj
    have hgrad : ‖(b.coord j).linear.toContinuousLinearMap‖ * diam S ≤ K :=
      le_trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun a _ => norm_nonneg (coordDerivative b a))
          (Finset.mem_univ j)) diam_nonneg) hweight
    refine hanchor M U i e j hj (r j) he' hu' hδ hnorm (b.coord j) hgrad ?_
    intro x hx
    have hx' : x ∈ convexHull ℝ (range b) := (referenceBasis_hull M i).symm.subset hx
    rw [Real.norm_eq_abs,abs_of_nonneg (coord_nonneg b hx' j)]
    change b.coord j x ≤ 1
    rw [← b.sum_coord_apply_eq_one x]
    exact Finset.single_le_sum (fun c _ => coord_nonneg b hx' c) (Finset.mem_univ j)
  have hR := (hu.sub (Variation.polynomial ht)).sub (Variation.sum F w hw)
  have heq : EqOn v (fun x => u x - t x - ∑ j ∈ F, w j x) S := by
    intro x hx
    have hc : correction M U (e - partialLift M U e m) i x = ∑ j ∈ F, w j x := by
      rw [correction_sum]
      apply Finset.sum_congr rfl
      intro j hj
      unfold w
      rw [(hr j hj).2 x hx] <;> rfl
    dsimp only
    rw [hv' x hx,residual_shift,shift,he x hx]
    change (M.T i).forward x + (e i x - t x - correction M U (e - partialLift M U e m) i x) =
      (M.T i).forward x + e i x - t x - ∑ j ∈ F, w j x
    rw [hc]
    abel
  have hcard : (F.card : ℝ) ≤ ((d+1:ℕ):ℝ) := by
    exact_mod_cast (show F.card ≤ d+1 by simpa using Finset.card_le_univ F)
  have hr' := hR.enlarge (add_le_add (le_refl (B+0)) (mul_le_mul_of_nonneg_right hcard hC.le))
  have hjet := closed_eq (FixedHost.referenceOpen_closure M i).symm.subset hv.1 hR.reg heq
  refine ⟨hv.1,?_⟩
  intro x hx y hy
  rw [hjet x hx,hjet y hy]
  exact hr'.bound x hx y hy

end RitzPk.Completion.Public.FilteredLift
