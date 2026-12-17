import RitzPk.Completion.Public.QualitativeR64Prism
import RitzPk.Completion.Public.QualitativeR63Secants
import RitzPk.Completion.Geometry.HeightBestSelection

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.QualitativeFlow
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open RitzPk.Completion.Geometry PolynomialHistory.NodalImage
open scoped Classical NNReal Topology

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}
local notation "β₀" => FixedGrid.canonicalBasis d
local notation "Δ" => affineBasisHull (FixedGrid.canonicalBasis d)

/-- Apply the order zero and one node estimates to a single fixed
Euclidean direction. The scalar polynomial may have any offset c. -/
theorem scalar_bounds (hd : 0 < d) (hq : 0 < q) :
    ∃ B : ℝ, 0 < B ∧ ∀ (w : E d → ℝ), w ∈ totalDegreeSpace d q →
      ∀ c a : ℝ, 0 < a →
      (∀ i : BaryIndex d q, dist (w (latticeNode β₀ i)) c ≤ a) →
      ∀ x ∈ Δ, dist (w x) c ≤ B*a ∧ ∀ y ∈ Δ, dist (w x) (w y) ≤ B*a*dist x y := by
  obtain ⟨C,hC,hr⟩ := canonical_node_rates (d := d) hq
  let B := max (C 0) (C 1)
  refine ⟨B,(hC 0).trans_le (le_max_left _ _),?_⟩
  intro w hw c a ha hv
  let e : E d := EuclideanSpace.basisFun (Fin d) ℝ ⟨0,hd⟩
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one _
  let f (x : E d) := a⁻¹ • ((w x - c) • e)
  have hf : VectorPolynomial q f := by
    intro l
    have hl : (fun x => f x l) = a⁻¹ • (e l • (w - fun _ => c)) := by
      funext x
      simp only [f,PiLp.smul_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      rw [mul_comm (w x - c)]
    rw [hl]
    exact (totalDegreeSpace d q).smul_mem _ ((totalDegreeSpace d q).smul_mem _
      ((totalDegreeSpace d q).sub_mem hw (const_mem d q c)))
  have hn (x) : ‖f x‖ = dist (w x) c / a := by
    unfold f
    rw [norm_smul,norm_smul,he,mul_one,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),
      ← dist_eq_norm,div_eq_inv_mul]
  have hb (i : BaryIndex d q) : ‖f (latticeNode β₀ i)‖ ≤ 1 := by
    rw [hn,div_le_iff₀ ha,one_mul]
    exact hv i
  intro x hx
  have h₀ : ‖f x‖ ≤ C 0 := by
    simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,LinearIsometryEquiv.norm_map]
      using hr f hf hb 0 x hx
  rw [hn] at h₀
  refine ⟨(div_le_iff₀ ha).mp (h₀.trans (le_max_left _ _)),?_⟩
  intro y hy
  have h₁ := C1.canonical_secant hr hf hb hx hy
  have hs : dist (f x) (f y) = dist (w x) (w y) / a := by
    unfold f
    rw [dist_eq_norm,← smul_sub,← sub_smul,sub_sub_sub_cancel_right,norm_smul,norm_smul,
      he,mul_one,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),← dist_eq_norm,div_eq_inv_mul]
  rw [hs] at h₁
  rw [mul_right_comm B a]
  exact (div_le_iff₀ ha).mp
    (h₁.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg))

variable (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)

/-- Both constants are uniform over facets, pivot orders and layers.
The scale is the actual proxy scale. No values of the physical height
away from the frontier enter these bounds. -/
theorem projected_estimates (hd : 0 < d) (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (F : FixedFlowHeight.SurfaceFacet (P := P) Q m)
      (p : ProjectedMap F β₀) (j : Fin (2^m)), ∀ x ∈ Δ,
        dist (p.height q x) (P.height (F.place j (p.param x)).1) ≤
          C * heightScale m ∧
        ∀ y ∈ Δ, dist (p.height q x) (p.height q y) ≤
          C * heightScale m * dist x y := by
  obtain ⟨B,hB,hb⟩ := scalar_bounds hd hq
  let A := (P.heightLip : ℝ)*Q.b + 1
  have ha : 0 < A := add_pos_of_nonneg_of_pos
    (mul_nonneg P.heightLip.coe_nonneg Q.b_pos.le) one_pos
  refine ⟨B*A,mul_pos hB ha,?_⟩
  intro m F p j x hx
  let z (t : E d) := (F.place j (p.param t)).1
  have hf (t : E d) (ht : t ∈ Δ) : z t ∈ frontier (P.proxy : Set (E d)) :=
    (F.layer j (p.maps ht)).1
  have hc (t : E d) (ht : t ∈ Δ) : z t ∈ ((Q.mesh m).T F.i).cell :=
    ((Q.mesh m).T F.i).mapsForward
      (FixedChart.referenceFace_subset _ _ _ (p.maps ht).1)
  have hn (i : BaryIndex d q) :
      dist (p.height q (latticeNode β₀ i)) (P.height (z x)) ≤ A * heightScale m := by
    obtain ⟨w,hw⟩ := p.projected hq i
    have he : p.height q (latticeNode β₀ i) = P.height (z (latticeNode β₀ i)) := by
      change (FullMappedNodal.referencePiece (Q.mesh m) q P.height F.i).val
        (p.param (latticeNode β₀ i)).1 = P.height
          (((Q.mesh m).T F.i).forward (p.param (latticeNode β₀ i)).1)
      rw [hw]
      exact FullMappedNodal.referencePiece_node _ q hq _ _ w
    rw [he]
    have hi := latticeNode_mem β₀ hq i
    apply (P.heightLipschitz.dist_le_mul _ (hf _ hi) _ (hf _ hx)).trans
    have hu := (dist_le_diam_of_mem ((Q.mesh m).T F.i).compactCell.isBounded
      (hc _ hi) (hc _ hx)).trans (Q.sizes m F.i).2
    apply (mul_le_mul_of_nonneg_left hu P.heightLip.coe_nonneg).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (heightScale_pos m).le
  rw [mul_assoc B A (heightScale m)]
  exact hb _ (p.degree q) (P.height (z x)) _ (mul_pos ha (heightScale_pos m)) hn x hx

/-- The interpolation may overshoot the true graph. It stays in a
strictly interior positive height band for every sufficiently fine level. -/
theorem projected_bounds (hd : 0 < d) (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      ∀ (F : FixedFlowHeight.SurfaceFacet (P := P) Q m) (p : ProjectedMap F β₀) (j : Fin (2^m)),
      ∀ x ∈ Δ, P.lower / 2 < p.height q x ∧
        p.height q x < (P.upper + P.R) / 2 ∧
        dist (p.height q x) (P.height (F.place j (p.param x)).1) ≤
          C * heightScale m ∧
        ∀ y ∈ Δ, dist (p.height q x) (p.height q y) ≤
          C * heightScale m * dist x y := by
  obtain ⟨C,hC,he⟩ := projected_estimates P Q hd hq
  refine ⟨C,hC,?_⟩
  have ht : Tendsto (fun m => C * heightScale m) atTop (𝓝 0) := by
    simpa only [mul_zero] using heightScale_tendsto_zero.const_mul C
  filter_upwards [ht.eventually (Iio_mem_nhds (half_pos P.lower_pos)),
    ht.eventually (Iio_mem_nhds (half_pos (sub_pos.mpr P.upper_R)))] with m hl hu
  intro F p j x hx
  have h := he m F p j x hx
  have hdist := h.1
  rw [Real.dist_eq] at hdist
  obtain ⟨h₁,h₂⟩ := abs_le.mp hdist
  obtain ⟨h₃,h₄⟩ := P.heightRange _ (F.layer j (p.maps hx)).1
  change C * heightScale m < P.lower / 2 at hl
  change C * heightScale m < (P.R - P.upper) / 2 at hu
  exact ⟨by linarith only [h₁,h₃,hl],by linarith only [h₂,h₄,hu],h⟩

theorem height_estimates (hd : 0 < d) (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (F : FixedFlowHeight.SurfaceFacet (P := P) Q m)
      (p : F.Idx) (j : Fin (2^m)), ∀ x ∈ Δ,
        dist (heightPiece F p β₀ q x) (P.height (F.place j (F.param p β₀ x)).1) ≤
          C * heightScale m ∧
        ∀ y ∈ Δ, dist (heightPiece F p β₀ q x) (heightPiece F p β₀ q y) ≤
          C * heightScale m * dist x y := by
  obtain ⟨C,hC,h⟩ := projected_estimates P Q hd hq
  exact ⟨C,hC,fun m F p j => h m F (ProjectedMap.standard F p β₀ j) j⟩

theorem height_bounds (hd : 0 < d) (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      ∀ (F : FixedFlowHeight.SurfaceFacet (P := P) Q m) (p : F.Idx) (j : Fin (2^m)),
      ∀ x ∈ Δ, P.lower / 2 < heightPiece F p β₀ q x ∧
        heightPiece F p β₀ q x < (P.upper + P.R) / 2 ∧
        dist (heightPiece F p β₀ q x) (P.height (F.place j (F.param p β₀ x)).1) ≤
          C * heightScale m ∧
        ∀ y ∈ Δ, dist (heightPiece F p β₀ q x) (heightPiece F p β₀ q y) ≤
          C * heightScale m * dist x y := by
  obtain ⟨C,hC,h⟩ := projected_bounds P Q hd hq
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with m hm
  exact fun F p j => hm F (ProjectedMap.standard F p β₀ j) j

/-- The first pivot contains the entire bottom facet. Comparing both
lifts at time zero avoids an inverse estimate for a curved projection. -/
theorem facet_lipschitz (hd : 0 < d) (hq : 0 < q) :
    ∃ L : ℝ, 0 < L ∧ ∀ (m : ℕ) (F : FixedFlowHeight.SurfaceFacet (P := P) Q m),
      ∀ x ∈ (Q.mesh m).referenceFace F.i F.s, ∀ y ∈ (Q.mesh m).referenceFace F.i F.s,
        dist ((FullMappedNodal.referencePiece (Q.mesh m) q P.height F.i).val x)
          ((FullMappedNodal.referencePiece (Q.mesh m) q P.height F.i).val y) ≤
        L * dist (((Q.mesh m).T F.i).forward x) (((Q.mesh m).T F.i).forward y) := by
  obtain ⟨C,hC,he⟩ := height_estimates P Q hd hq
  obtain ⟨k,hk,hl⟩ := FixedFlowHeight.SurfaceFacet.uniform_lower
    (P := P) Q hd P.heightLip β₀
  have H : P.ShortHeight P.height P.heightLip :=
    ⟨P.heightLipschitz,fun _ _ => by rw [sub_self]; exact ⟨le_rfl,(half_pos P.lower_pos).le⟩⟩
  refine ⟨C/k,div_pos hC hk,?_⟩
  intro m F x hx y hy
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < F.s.card by rw [F.card]; exact hd)
  let hn : (Finset.univ : Finset F.Idx).Nonempty :=
    ⟨F.perm.symm ⟨a,ha⟩,Finset.mem_univ _⟩
  let p : F.Idx := Finset.univ.min' hn
  let j : Fin (2^m) := ⟨0,by positivity⟩
  have hlift (z : E d) (hz : z ∈ (Q.mesh m).referenceFace F.i F.s) :
      ∃ t ∈ Δ, F.param p β₀ t = (z,0) := by
    let A := (LinearMap.inl ℝ (E d) ℝ).toAffineMap
    have hsub : A '' convexHull ℝ (range F.base) ⊆ F.simplex p := by
      rw [A.image_convexHull]
      apply convexHull_mono
      rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      have hp : p ≤ i := Finset.min'_le _ _ (Finset.mem_univ _)
      refine ⟨some i,?_⟩
      rw [Staircase.vertex,if_neg (not_lt.mpr hp)] <;> rfl
    rw [F.base_hull,← F.param_image p β₀] at hsub
    exact hsub (mem_image_of_mem _ hz)
  have hbottom (z : E d) (hz : z ∈ (Q.mesh m).referenceFace F.i F.s) :
      F.chart P.height j (z,0) = ((Q.mesh m).T F.i).forward z := by
    have hp := F.side ⟨z,hz,rfl⟩
    simpa only [FixedFlowHeight.SurfaceFacet.chart,FixedFlowHeight.SurfaceFacet.place,
      FixedFlowHeight.dyadicTime,j,Nat.cast_zero,zero_mul,add_zero] using
        P.normalized_zero P.height _ hp
  obtain ⟨s,hs,hxs⟩ := hlift x hx
  obtain ⟨t,ht,hyt⟩ := hlift y hy
  have h := hl H F j p s hs t ht
  rw [hxs,hyt,hbottom x hx,hbottom y hy] at h
  have h₁ := (he m F p j s hs).2 t ht
  have hr (v : E d) : heightPiece F p β₀ q v =
      (FullMappedNodal.referencePiece (Q.mesh m) q P.height F.i).val (F.param p β₀ v).1 := rfl
  rw [hr s,hr t,hxs,hyt] at h₁
  apply h₁.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left h (div_pos hC hk).le)
  exact le_of_eq (by field_simp [hk.ne'] <;> ring)

end RitzPk.Completion.Public.QualitativeFlow
