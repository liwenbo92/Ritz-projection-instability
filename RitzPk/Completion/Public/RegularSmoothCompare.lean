import RitzPk.Completion.Public.RegularSmoothStep

/-!
# Comparing filter degrees before choosing a mesh level

At a fixed order r, the r-filter and every n-filter with n ≥ r
return the same lift on a polynomial trace of degree r. On smooth
data their values differ by O_n(δ^(r+1)). A second Taylor comparison,
now on the full raw simplex, gives an O_n(δ) gap in derivative r.
Thus the final r bound need only pay for the r-filter and one unit.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FilteredLift
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.AffineInterpolation
open RitzPk.Completion.Geometry BoundaryProjection CompatibleNodal PersistentFixed
open RegularPhysical PolynomialHistory PolynomialHistory.ClosedFaces
open PolynomialHistory.NodalImage
open Set Metric
open scoped Classical BigOperators NNReal

variable {d r n : ℕ} {Ω : TopologicalSpace.Opens (E d)} {κ B D A L : ℝ}

theorem clear_compare (d : ℕ) (hr : 0 < r) (hn : r ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : TopologicalSpace.Opens (E d)} (M : MappedMesh Ω)
      (U : Set (E d)) (i : Fin M.n) (e : Fin M.n → E d → E d)
      (p : E d → E d), VectorPolynomial r p → ∀ {a : ℝ}, 0 < a →
      (∀ y ∈ M.referenceFace i (marked M U i), dist (e i y) (p y) ≤ a) →
      ∀ x ∈ (M.T i).refCell,
        dist (clearFace M U e n i x) (clearFace M U e r i x) ≤ C*a := by
  obtain ⟨C,hC,h⟩ := partial_distance d n
  obtain ⟨F,hF,h'⟩ := partial_distance d r
  refine ⟨2*(C+F),by positivity,?_⟩
  intro Ω M U i e p hp a ha he x hx
  let w : Fin M.n → E d → E d := fun _ => p
  let t := partialLift M U e n
  let s := partialLift M U e r
  have hb (y : E d) (hy : y ∈ (M.T i).refCell) :
      dist (t i y) (s i y) ≤ (C+F)*a := by
    have hz := h M U i e w ha he y hy
    rw [stable M U w hr i p hp (fun _ _ => rfl) n hn] at hz
    rw [add_mul]
    exact (dist_triangle _ (partialLift M U w r i y) _).trans
      (add_le_add hz ((dist_comm _ _).trans_le (h' M U i e w ha he y hy)))
  have hc := correction_distance M U i (e-t) (e-s) (show 0 ≤ (C+F)*a by positivity)
    (by
      intro y hy
      simp only [Pi.sub_apply]
      apply (dist_sub_sub_le _ _ _ _).trans
      rw [dist_self,zero_add]
      exact hb y (referenceFace_subset M i _ hy)) x hx
  change dist (e i x - (t i x + correction M U (e-t) i x))
    (e i x - (s i x + correction M U (e-s) i x)) ≤ _
  apply (dist_sub_sub_le _ _ _ _).trans
  rw [dist_self,zero_add]
  exact (dist_add_add_le _ _ _ _).trans ((add_le_add (hb x hx) hc).trans_eq (by ring))

set_option maxHeartbeats 1700000 in
theorem gap_from_values (d : ℕ) (hr : 0 < r) (hL : 0 < L)
    (hB : 0 < B) (hD : 0 < D) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : TopologicalSpace.Opens (E d)} (M : MappedMesh Ω)
      (i : Fin M.n) (u v : E d → E d), let S := (M.T i).refCell
      0 < diam S → AffineControl (toRaw M i) (diam S) L →
      AtOrder (r+1) S B u → AtOrder (r+1) S D v →
      (∀ x ∈ S, dist (u x) (v x) ≤ A * diam S ^ (r+1)) →
      ∀ x ∈ S, JetEstimate.gap r u v x ≤ C * diam S := by
  obtain ⟨F,hF,hnode⟩ := canonical_node_rates (d := d) hr
  let b := B+(A+D)
  have hb : 0 < b := by unfold b; positivity
  have hf := hF r
  refine ⟨B+(b*F r*L^r+D),by positivity,?_⟩
  intro Ω M i u v S hδ hm hu hv h x hx
  have hs : Convex ℝ S := by
    unfold S
    rw [M.refSimplex]
    exact convex_convexHull ℝ _
  have hne : S.Nonempty := ⟨x,hx⟩
  obtain ⟨p,hp,hp₀,hp₁⟩ := trace_model hs (M.T i).boundedRef hne hB.le hu.1 hu.2
  obtain ⟨q,hq,hq₀,hq₁⟩ := trace_model hs (M.T i).boundedRef hne hD.le hv.1 hv.2
  have ht (y : E d) (hy : y ∈ S) : dist (p y) (q y) ≤ b * diam S ^ (r+1) := by
    unfold b
    rw [add_mul,add_mul]
    exact (dist_triangle _ (u y) _).trans (add_le_add ((dist_comm _ _).trans_le (hp₀ y hy))
      ((dist_triangle _ (v y) _).trans (add_le_add (h y hy) (hq₀ y hy))))
  have hd := polynomial_gap M i hp hq hr hF hnode hδ hL
    (mul_pos hb (pow_pos hδ _)) hm ht hr hx
  have hd' : JetEstimate.gap r p q x ≤ b*F r*L^r*diam S := by
    apply hd.trans_eq
    rw [div_pow,pow_succ]
    field_simp [hδ.ne'] <;> ring
  have hp' := hp₁ x hx
  have hq' := hq₁ x hx
  simp only [JetEstimate.gap,← dist_eq_norm] at hp' hq' hd' ⊢
  rw [add_mul,add_mul]
  exact (dist_triangle _ (iteratedFDeriv ℝ r p x) _).trans
    (add_le_add ((dist_comm _ _).trans_le hp')
      ((dist_triangle _ (iteratedFDeriv ℝ r q x) _).trans (add_le_add hd' hq')))

variable (P : ClosedFaces Ω 1)

theorem smooth_fixed (hg : P.GlobalSmooth) (hd : 0 < d) (hk : 0 < κ)
    (hr : 2 ≤ r) (hn : r ≤ n+1) (hb : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ FilterStep P κ B C n r := by
  cases r with
  | zero => omega
  | succ q => exact filter_step P hd hk hb (by omega) (by omega) (smooth_old P hg _)

theorem through (hg : P.GlobalSmooth) {T : RawSubdivision P.realization}
    {i : Fin T.mesh.n} {g : E d → E d} (h : Regular P T i g) (r : ℕ) :
    ∀ x ∈ (T.mesh.T i).refCell, ContDiffAt ℝ r g x :=
  fun _ _ => ((h.2 hg).of_le (WithTop.coe_le_coe.mpr (le_top : (r : ℕ∞) ≤ ⊤))).contDiffAt

set_option maxHeartbeats 4000000 in
theorem smooth_late (hg : P.GlobalSmooth) (hd : 0 < d) (hk : 0 < κ)
    (hr : 2 ≤ r) (hb : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, r ≤ n → ∀ D : ℝ, 0 < D → ∃ δ : ℝ, 0 < δ ∧
      SmoothStep P κ n r B D C (Iic δ) (r+1) := by
  obtain ⟨W,hW,fixed⟩ := smooth_fixed P hg hd hk hr (Nat.le_succ r) hb
  refine ⟨1+W,by positivity,?_⟩
  intro n hn D hD
  have hr' : 0 < r := by omega
  obtain ⟨W₁,hW₁,top⟩ := smooth_fixed P hg hd hk (show 2 ≤ r+1 by omega)
    (Nat.succ_le_succ hn) hD
  obtain ⟨W₂,hW₂,low⟩ := smooth_fixed P hg hd hk (show 2 ≤ r+1 by omega)
    (le_refl (r+1)) hD
  obtain ⟨L,hL,hN⟩ := AffineSimplexNormalization.exists_uniform_normalization
    hd (FixedGrid.canonicalBasis d) κ hk
  obtain ⟨H,hH,hface⟩ := smooth_old P hg (r+1)
  let K := ((d+1:ℕ):ℝ)*κ
  let M₀ := FixedChart.commonChartBound P.realization
  have hM : 0 < M₀ := FixedChart.commonChartBound_pos _
  have hK : 0 < K := by unfold K; positivity
  let A := K^(r+1)*D + (M₀*(M₀*K))^(r+1)*H
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨E₀,hE,hcomp⟩ := clear_compare d hr' hn
  obtain ⟨G,hG,hgap⟩ := gap_from_values d hr' hL hW₁ hW₂ (mul_pos hE hA)
  refine ⟨1/G,by positivity,?_⟩
  intro T hs a i e u v hnz hsmall hu hu' hru hrv he hv
  obtain ⟨w,hrw,hw⟩ := regular_advance P T r a i e u hru he
  have ht := top T hs a i e u v hu' (through P hg hrv _) he hv
  have hl := low T hs a i e u w hu' (through P hg hrw _) he hw
  have hw' := fixed T hs a i e u w hu (through P hg hrw _) he hw
  let M := T.mesh
  let S := (M.T i).refCell
  let U := wall P a
  let b := referenceBasis M i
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
  have hconv : Convex ℝ S := by
    unfold S
    rw [M.refSimplex]
    exact convex_convexHull ℝ _
  obtain ⟨j,hj⟩ := hnz
  obtain ⟨_,J,hJ,hJe⟩ := raw_contact P T a i
  obtain ⟨hπ₀,hπ,hJπ⟩ := projected_contact_metric P T a i J hJ hJe hK.le hweight j hj
  let π := project M U i j
  let f := fun y => u (π y) - (P.extension a).map (J (π y))
  have hf : AtOrder (r+1) S A f :=
    (hu'.pull π (fun _ hx => (hπ₀ hx).1) hK.le hπ).sub
      ((hface a).pull (J.comp π) (hJ.comp hπ₀) (by positivity : 0 ≤ M₀*(M₀*K)) hJπ)
  obtain ⟨p,hp,hval,_⟩ := trace_model hconv (M.T i).boundedRef
    ⟨_,reference_vertex_mem M i j⟩ hA.le hf.1 hf.2
  have htrace (y : E d) (hy : y ∈ M.referenceFace i (marked M U i)) :
      dist (e i y) (p y) ≤ A * diam S ^ (r+1) := by
    have h := referenceFace_subset M i _ hy
    have hz : (P.extension a).map (J (π y)) = (M.T i).forward (π y) := hJe (hπ₀ h)
    have he' : f y = e i y := by
      unfold f
      rw [hz,he _ (hπ₀ h).1,add_sub_cancel_left]
      exact congrArg (e i) (project_fixed M U i j hy)
    rw [← he']
    exact hval y h
  have hvw (x : E d) (hx : x ∈ S) : dist (v x) (w x) ≤ E₀*A * diam S ^ (r+1) := by
    rw [hv x hx,hw x hx,dist_add_left,mul_assoc]
    exact hcomp M U i e p hp (mul_pos hA (pow_pos hδ _)) htrace x hx
  refine ⟨through P hg hrv r,?_⟩
  intro x hx
  have hle : diam S ≤ 1/G := hsmall
  have hle' : G*diam S ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ hG).mp hle
  have hdist := (hgap M i v w hδ hnorm ht hl hvw x hx).trans hle'
  have hsum := norm_add_le (iteratedFDeriv ℝ r v x - iteratedFDeriv ℝ r w x)
    (iteratedFDeriv ℝ r w x)
  rw [sub_add_cancel] at hsum
  exact hsum.trans (add_le_add hdist (hw'.2 x hx))

end RitzPk.Completion.Public.FilteredLift
