import RitzPk.FitV8Path
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.QualitativeFlow
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open RitzPk.Completion.Geometry PolynomialHistory.NodalImage
open scoped Classical NNReal Topology

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {U : FixedRealization Ω} {W : E d ≃ₜ E d} {B C H T R : ℝ}

def Factorization (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (U : FixedRealization Ω) (q m : ℕ) (T C J D : ℝ) (Z : E d ≃ₜ E d) : Prop :=
  let H := heightScale m
  ∃ W A : E d ≃ₜ E d,
    GraphTransport P (globalHeight P Q m q) T H W ∧
    CellComparison U q W C H ∧
    Z = W.trans A ∧
    EqOn W id (ball 0 D)ᶜ ∧ EqOn A id (ball 0 D)ᶜ ∧
    (∀ x, dist (A x) x ≤ J*H^2) ∧ (∀ x, dist (A.symm x) x ≤ J*H^2) ∧
    (∀ x y, dist (A x-x) (A y-y) ≤ J*H*dist x y) ∧
    (∀ x ∈ closure (Ω : Set (E d)), A (W x) = nodal U.mesh q x)

set_option maxHeartbeats 2200000 in
/-- The eventual quantifier comes after B and C. The final displacement,
metric and chart constants are independent of both. -/
theorem factored_glue (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (hb : Bornology.IsBounded (Ω : Set (E d))) (hd : 2 ≤ d) (hq : 0 < q) :
    ∃ (D A K R T : ℝ) (L : ℝ≥0), 0 < A ∧ 0 < K ∧ 0 < R ∧ 0 < T ∧
      ∀ {B C : ℝ}, 0 < B → 0 < C → ∃ J : ℝ, 0 < J ∧ ∀ᶠ m : ℕ in atTop,
      ∀ U : FixedRealization Ω, U.mesh.maxDiameter ≤ B*heightScale m →
      (∀ (T : ℝ) (W : E d ≃ₜ E d), GraphTransport P (globalHeight P Q m q) T (heightScale m) W →
        CellComparison U q W C (heightScale m)) →
      ∃ Z : E d ≃ₜ E d, Factorization P Q U q m T C J D Z ∧ EqOn Z id (ball 0 D)ᶜ ∧ EqOn Z (nodal U.mesh q) (closure (Ω : Set (E d))) ∧
        (∀ x, dist (Z x) x ≤ A*heightScale m) ∧
        (∀ x y, dist (Z x) (Z y) ≤ K*dist x y) ∧
        (∀ x y, dist (Z.symm x) (Z.symm y) ≤ K*dist x y) ∧
        HasUniformLipschitzBoundary (Z '' (Ω : Set (E d))) R L := by
  obtain ⟨T,b,hT,hgraph⟩ := compact_transport P Q hd hq
  obtain ⟨u,hu⟩ := (isBounded_iff_subset_closedBall 0).mp hb.closure
  let D := max b (T+u+1)
  obtain ⟨R,L,hR,hchart⟩ := global_charts P Q hd hq
  refine ⟨D,1+T,2*T,R/2,T,4*graphParameterFactor L,by positivity,by positivity,half_pos hR,hT,?_⟩
  intro B C hB hC
  obtain ⟨A,hA,hres⟩ := residual_on_image Ω hq hB hC hT hR L
  obtain ⟨J,δ,hJ,hδ,extend⟩ := SecantAmbient.exists_uniform (d := d) (by omega) A hA.le L
  refine ⟨J,hJ,?_⟩
  have hlim : Tendsto (fun m => J*heightScale m) atTop (𝓝 0) := by
    simpa only [mul_zero] using heightScale_tendsto_zero.const_mul J
  filter_upwards [hgraph,hchart,heightScale_tendsto_zero.eventually
    (Iio_mem_nhds (lt_min hδ zero_lt_one)),hlim.eventually (Iio_mem_nhds zero_lt_one)]
    with m hg hc hs hsmall
  obtain ⟨W,hout,hW⟩ := hg
  rw [← hW.image] at hc
  let H := heightScale m
  have hH : 0 ≤ H := (heightScale_pos m).le
  have hδ' : H ≤ min δ 1 := le_of_lt hs
  intro U hmax hdif
  obtain ⟨hv,hl⟩ := hres H hH (hδ'.trans (min_le_right _ _)) U W hmax
    (hdif T W hW) hW.back hc
  let S := W '' (Ω : Set (E d))
  let Y := fun x => nodal U.mesh q (W.symm x)
  have hz : closure S ⊆ closedBall 0 (T+u) := by
    unfold S
    rw [← W.image_closure]
    rintro _ ⟨x,hx,rfl⟩
    exact mem_closedBall.mpr ((dist_triangle _ x _).trans (add_le_add
      ((hW.move x).trans (mul_le_of_le_one_right hT.le (hδ'.trans (min_le_right _ _))))
      (mem_closedBall.mp (hu hx))))
  obtain ⟨Z,hin,hext,hv',hl'⟩ := FixedFlowHeight.extend_outside hz zero_lt_one
    (show 0 ≤ A*H^2 by positivity) (mul_nonneg hA.le hH)
    (by rw [mul_one,sq,← mul_assoc]; exact mul_le_of_le_one_right (mul_nonneg hA.le hH) (hδ'.trans (min_le_right _ _))) Y hv hl
  obtain ⟨X⟩ := extend H hH (hδ'.trans (min_le_left _ _)) _ Z hv' hl'
  have hp : ∀ x ∈ closure (Ω : Set (E d)), X.map (W x) = nodal U.mesh q x := by
    intro x hx
    have hz : W x ∈ closure S := by
      unfold S
      rw [← W.image_closure]
      exact ⟨x,hx,rfl⟩
    rw [X.agrees (Or.inl hz),hin hz]
    unfold Y
    rw [W.symm_apply_apply]
  refine ⟨W.trans X.map,⟨W,X.map,hW,hdif T W hW,rfl,?_,?_,X.displacement,
    X.inverseDisplacement,X.residual,hp⟩,?_,hp,?_,?_,?_,?_⟩
  · intro x hx
    have h : D ≤ dist x 0 := le_of_not_gt hx
    exact hout (not_lt.mpr ((le_max_left b _).trans h))
  · intro x hx
    have h : D ≤ dist x 0 := le_of_not_gt hx
    have h₂ : x ∈ (ball 0 (T+u+1))ᶜ := not_lt.mpr ((le_max_right _ _).trans h)
    exact (X.agrees (Or.inr h₂)).trans (hext h₂)
  · intro x hx
    have h : D ≤ dist x 0 := le_of_not_gt hx
    have h₁ : x ∈ (ball 0 b)ᶜ := not_lt.mpr ((le_max_left _ _).trans h)
    have h₂ : x ∈ (ball 0 (T+u+1))ᶜ := not_lt.mpr ((le_max_right _ _).trans h)
    change X.map (W x) = x
    rw [hout h₁,id_eq,X.agrees (Or.inr h₂),hext h₂,id_eq]
  · intro x
    have hle : J*H ≤ 1 := le_of_lt hsmall
    calc
      _ ≤ dist (X.map (W x)) (W x) + dist (W x) x := dist_triangle _ _ _
      _ ≤ J*H^2 + T*H := add_le_add (X.displacement _) (hW.move _)
      _ = (J*H)*H + T*H := by ring
      _ ≤ 1*H + T*H := add_le_add (mul_le_mul_of_nonneg_right hle hH) le_rfl
      _ = _ := (add_mul _ _ _).symm
  · intro x y
    apply (X.forward (W x) (W y)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hW.forward x y) (by norm_num)
  · intro x y
    apply (hW.back (X.map.symm x) (X.map.symm y)).trans
    rw [mul_comm (2:ℝ) T,mul_assoc]
    exact mul_le_mul_of_nonneg_left (X.backward x y) hT.le
  · have him : (W.trans X.map) '' (Ω : Set (E d)) = X.map '' S := by
      unfold S
      rw [Set.image_image]; rfl
    rw [him]
    exact X.charts hc

end RitzPk.Completion.Public.QualitativeFlow

namespace RitzPk.Completion.Public.QualitativeFlow
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentFixed PersistentReference FaithfulLift
open PolynomialHistory PolynomialHistory.NodalImage
open Set Metric Filter
open scoped NNReal Topology Classical

variable {d m q : ℕ} {Ω B : TopologicalSpace.Opens (E d)}

namespace Aligned
variable (V : Aligned Ω)
set_option maxHeartbeats 1900000 in
/-- The distortion is chosen before the seed grid. The other constants
may depend on its scale and shape bounds. -/
theorem factored_lift (hd : 2 ≤ d) (hq : 0 < q) (hB : Buffer Ω B) :
    ∃ (D : ℝ) (K : ℝ≥0), 0 < (K:ℝ) ∧ ∀ {κ lo up : ℝ}, 0 < κ → 0 < lo → 0 < up →
      ∃ (G : PolynomialGeometryConstants) (first : ℕ) (T C J : ℝ), 0 < T ∧ 0 < C ∧ 0 < J ∧ graphCost d K ≤ G.transport ∧
      ∀ m : ℕ, first ≤ m → ∀ S : RawSubdivision V.R, Follows V.I m S →
        RefShape S.mesh κ → lo * dyadic m ≤ S.mesh.maxDiameter →
        S.mesh.maxDiameter ≤ up * dyadic m →
        ∃ Y : Stage S.realization q K,
          Factorization V.P V.Q S.realization q (m+V.offset) T C J D Y.home ∧
          EqOn Y.home id (ball 0 D)ᶜ ∧ C1Controlled G B (K+1) Y := by
  have hd' : 0 < d := by omega
  obtain ⟨D,C,J,r,T,l,hC,hJ,hr,hT,hglue⟩ := factored_glue V.P V.Q V.R.mesh.bounded hd hq
  let K : ℝ≥0 := ⟨J,hJ.le⟩
  have hK : 0 < (K:ℝ) := hJ
  letI : NeZero K := ⟨fun he => hK.ne' (by rw [he,NNReal.coe_zero])⟩
  refine ⟨D,K,hK,?_⟩
  intro κ lo up hκ hlo hup
  obtain ⟨L,hL,hnorm⟩ := subdivision_metric_with K hd' V.R hκ
  obtain ⟨F,hF,hfor⟩ := stage_forward_linear_with K hd' hq
  obtain ⟨I,hI,hinv⟩ := stage_inverse_rates_with K hd' hq hL
  let t := dyadic V.offset
  have ht : 0 < t := dyadic_pos V.offset
  have hscale (m : ℕ) : heightScale (m+V.offset) = dyadic m * t :=
    pow_add (1/2 : ℝ) m V.offset
  have hub := div_pos hup ht
  obtain ⟨E',hE',hcomp⟩ := classified_comparison V.P V.Q hd' hq V.R hκ hub V.positive
  let a := lo/(K:ℝ)
  have ha : 0 < a := div_pos hlo hK
  let G : PolynomialGeometryConstants := {
    comparison := C*t/a
    comparison_pos := div_pos (mul_pos hC ht) ha
    chartRadius := r
    chartRadius_pos := hr
    chartSlope := l
    normalized := L
    normalized_pos := hL
    forward := F
    forward_pos := hF
    inverse := I
    inverse_pos := hI
    transport := max 1 (graphCost d K)
    transport_pos := zero_lt_one.trans_le (le_max_left _ _) }
  have hv : Tendsto (fun m => C*t*dyadic m) atTop (𝓝 0) := by
    simpa using dyadic_tendsto_zero.const_mul (C*t)
  obtain ⟨M,hM,hg'⟩ := hglue hub hE'
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp (hg'.and hcomp)
  obtain ⟨m₁,hm₁⟩ := eventually_atTop.mp (hv.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨G,max m₀ m₁,T,E',M,hT,hE',hM,le_max_right _ _,?_⟩
  intro m hm S hfollow hs hlo' hup'
  obtain ⟨hg,hc⟩ := hm₀ (m+V.offset) (by omega)
  have hu : S.mesh.maxDiameter ≤ up/t * heightScale (m+V.offset) := by
    rw [hscale]
    exact hup'.trans_eq (by field_simp [ht.ne'])
  obtain ⟨Z,hfac,ho,hZ,hval,hf,hb,hchart⟩ :=
    hg S.realization hu (hc S hs hu (V.classified S hfollow))
  let X : Motion S.realization q K :=
    ⟨hq,Z,LipschitzWith.of_dist_le_mul hf,LipschitzWith.of_dist_le_mul hb,hZ⟩
  have hmetric := hnorm S hs X
  let Y := X.stage hd' hmetric
  have hlower : a*dyadic m ≤ Y.mesh.maxDiameter := by
    rw [show a = lo/(K:ℝ) from rfl,div_mul_eq_mul_div,div_le_iff₀ hK,mul_comm _ (K:ℝ)]
    exact hlo'.trans Y.maximum.1
  have hv' (x) : dist (Y.home x) x ≤ C*t*dyadic m := by
    apply (hval x).trans_eq
    rw [hscale]
    ring
  have hv'' : C*t*dyadic m ≤ C*t/a*Y.mesh.maxDiameter := by
    calc
      _ = C*t/a*(a*dyadic m) := by rw [← mul_assoc,div_mul_cancel₀ _ ha.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hlower (div_pos (mul_pos hC ht) ha).le
  refine ⟨Y,hfac,ho,?_,hchart,hmetric,fun x => (hv' x).trans hv'',?_,hfor Y,hinv Y hmetric⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hB x hx _ ((hv' x).trans (hm₁ m (by omega)).le)
  · intro x y
    rw [NNReal.coe_add,NNReal.coe_one,add_mul,one_mul]
    exact (dist_sub_sub_le _ _ _ _).trans (add_le_add (Y.lip.dist_le_mul x y) le_rfl)

end Aligned
end RitzPk.Completion.Public.QualitativeFlow
