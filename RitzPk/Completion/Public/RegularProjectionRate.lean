import RitzPk.Completion.Public.RegularProjection
import RitzPk.Completion.Public.RegularVolumeModulus

/-!
# A quantitative change on every sufficiently fine raw subdivision

Pay the finite face count only once, using the original first derivative
oscillation. A nodal zero on the very same child converts the Lipschitz
bound into a pointwise value bound with that child's diameter.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.ClosedFaces
open RitzMain.Analysis.Sobolev RitzMain.Geometry.AffineInterpolation Set Metric Filter
open RitzPk.Completion.Geometry BoundaryProjection CompatibleNodal PersistentFixed
open NodalImage (RefShape)
open scoped Classical BigOperators NNReal Topology
variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem derivative_pair (R : FixedRealization Ω)
    (reg : ∀ i, RegularCellExtension (R.mesh.T i) 1)
    (i : Fin R.mesh.n) {x y : E d} (hx : x ∈ (R.mesh.T i).refCell)
    (hy : y ∈ (R.mesh.T i).refCell) {t : ℝ} (ht : dist x y ≤ t) :
    ‖fderiv ℝ (R.mesh.T i).forward x - fderiv ℝ (R.mesh.T i).forward y‖ ≤
      oldDerivativeModulus R t := by
  have hb : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ (R.mesh.T j).refCell,
      ‖fderiv ℝ (R.mesh.T j).forward z‖ ≤ C := by
    intro j
    let V := reg j
    have hn : ContDiffOn ℝ 1 (R.mesh.T j).forward V.neighborhood := by
      simpa only [Nat.cast_one] using V.regular
    have hc := (hn.continuousOn_fderiv_of_isOpen V.neighborhood_open (by norm_num)).mono V.contains
    obtain ⟨C,hC⟩ := (Host.chart_ref_compact (R.mesh.T j)).exists_bound_of_continuousOn hc
    exact ⟨max 0 C,le_max_left _ _,fun z hz => (hC z hz).trans (le_max_right _ _)⟩
  choose C hC hK using hb
  unfold oldDerivativeModulus
  refine le_trans ?_ (le_add_of_nonneg_left (abs_nonneg t))
  refine le_csSup ?_ ⟨i,x,hx,y,hy,ht.trans (le_abs_self _),rfl⟩
  refine ⟨(∑ j, C j)+(∑ j, C j),?_⟩
  rintro w ⟨j,u,hu,v,hv,_,rfl⟩
  have hj : C j ≤ ∑ l, C l :=
    Finset.single_le_sum (fun l _ => hC l) (Finset.mem_univ j)
  exact (norm_sub_le _ _).trans (add_le_add ((hK j u hu).trans hj) ((hK j v hv).trans hj))

variable (P : ClosedFaces Ω q) (S : RawSubdivision P.realization)

def cost (κ : ℝ) : ℝ :=
  let K := ((d+1 : ℕ) : ℝ)*κ
  ((1+2*K)^P.count*(K+1))*FixedChart.commonChartBound P.realization

def rate (κ h : ℝ) : ℝ :=
  P.cost κ * oldDerivativeModulus P.realization (FixedChart.commonChartBound P.realization*h)

theorem cost_pos {κ : ℝ} (hk : 0 < κ) : 0 < P.cost κ := by
  have hD := FixedChart.commonChartBound_pos P.realization
  dsimp only [cost]
  positivity

theorem rate_nonneg {κ : ℝ} (hk : 0 < κ) (h : ℝ) : 0 ≤ P.rate κ h :=
  mul_nonneg (P.cost_pos hk).le (volumeVariation_nonnegative _ _)

theorem rate_limit (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1) (κ : ℝ) :
    Tendsto (P.rate κ) (𝓝 (0 : ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun h : ℝ => FixedChart.commonChartBound P.realization*h)
      (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id).const_mul (FixedChart.commonChartBound P.realization)
  simpa only [rate,mul_zero,Function.comp_def] using!
    ((volumeVariation_tends_zero P.realization le_rfl reg).comp ht).const_mul (P.cost κ)

structure ProjectionAt (L : ℝ) where
  motion : RegularChange Ω
  g : Fin S.mesh.n → E d → E d
  regular : ∀ i, Regular P S i (g i)
  chart : ∀ i, ∀ x ∈ (S.mesh.T i).refCell,
    g i x = (S.mesh.T i).forward x + motion.displacement ((S.mesh.T i).forward x)
  vertex : ∀ i j, motion.displacement (physicalVertex S.mesh i j) = 0
  unchanged : ∀ i, S.mesh.WholeMapAffine i → ∀ x ∈ (S.mesh.T i).cell, motion.displacement x = 0
  interior : ∀ i, Disjoint (S.mesh.T i).cell (frontier (Ω : Set (E d))) →
    EqOn (g i) (Prism.referenceSecant S.mesh i) (S.mesh.T i).refCell
  nonnegative : 0 ≤ L
  lip : ∀ x y, dist (motion.displacement x) (motion.displacement y) ≤ L*dist x y

namespace ProjectionAt
variable {P S} {L : ℝ} (X : ProjectionAt P S L)

theorem value_cell (i : Fin S.mesh.n) {x : E d} (hx : x ∈ (S.mesh.T i).cell) :
    ‖X.motion.displacement x‖ ≤ L*diam (S.mesh.T i).cell := by
  have h := X.lip x (physicalVertex S.mesh i 0)
  rw [X.vertex i 0,dist_zero_right] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (dist_le_diam_of_mem (S.mesh.T i).compactCell.isBounded hx (physicalVertex_mem S.mesh i 0))
    X.nonnegative)

theorem value {h : ℝ} (hh : 0 ≤ h) (hm : S.mesh.maxDiameter ≤ h) (x : E d) :
    ‖X.motion.displacement x‖ ≤ L*h := by
  by_cases hx : x ∈ (Ω : Set (E d))
  · have hy := subset_closure hx
    rw [S.mesh.cover] at hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    exact (X.value_cell i hi).trans (mul_le_mul_of_nonneg_left
      ((cell_diameter_le_maximum S.mesh i).trans hm) X.nonnegative)
  · rw [X.motion.outside x hx,norm_zero]
    exact mul_nonneg X.nonnegative hh

end ProjectionAt

/- The exact lower bound is exposed for a posteriori secant
estimates. Ordinary projections can ignore this extra information. -/
set_option maxHeartbeats 2100000 in
theorem project_via_threshold (B : ℕ → Fin S.mesh.n → (E d → E d) → Prop)
    (regB : ∀ n i g, B n i g → Regular P S i g)
    (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    {κ h : ℝ} (hk : 0 < κ) (hs : RefShape S.mesh κ)
    (hh : 0 < h) (hm : S.mesh.maxDiameter ≤ h) (small : P.rate κ h ≤ 1/2)
    (produce : ∀ ε : ℝ, 0 < ε →
      (((d+1 : ℕ) : ℝ)*κ+1) * oldDerivativeModulus P.realization
        (FixedChart.commonChartBound P.realization*h) ≤ ε →
      (∀ i, ∀ x ∈ (S.mesh.T i).refCell, ∀ y ∈ (S.mesh.T i).refCell,
        dist (error S.mesh i x) (error S.mesh i y) ≤ ε * dist x y) →
      ∃ e, Progress P S (B (Finset.univ : Finset (Fin P.count)).card)
        Finset.univ ((1+2*(((d+1 : ℕ) : ℝ)*κ))^(Finset.univ : Finset (Fin P.count)).card*ε) e) :
    ∃ X : ProjectionAt P S (P.rate κ h), ∀ i, B P.count i (X.g i) := by
  let R := P.realization
  let D := FixedChart.commonChartBound R
  let K := ((d+1 : ℕ) : ℝ)*κ
  let a := oldDerivativeModulus R (D*h)
  have hD : 0 < D := FixedChart.commonChartBound_pos R
  have hK : 0 < K := by unfold K; positivity
  have ha : 0 < a := (mul_pos hD hh).trans_le
    ((le_abs_self (D*h)).trans (volumeVariation_lower_bound R _))
  have hb (i) (x) (hx : x ∈ (S.mesh.T i).refCell) (y) (hy : y ∈ (S.mesh.T i).refCell) :
      dist (error S.mesh i x) (error S.mesh i y) ≤ (K+1)*a*dist x y := by
    have hw : (∑ j, ‖coordDerivative (referenceBasis S.mesh i) j‖)*diam (S.mesh.T i).refCell ≤ K := by
      have hir := (hs i).1
      have hshape := (hs i).2
      rw [← referenceBasis_hull S.mesh i] at hir hshape ⊢
      simpa only [Fintype.card_fin,K] using
        sum_coordDerivative_mul_diam_le_of_shape (referenceBasis S.mesh i) hir hshape
    refine affine_error S.mesh i hw ha.le ?_ ?_ hx hy
    · intro z hz
      rw [S.forward_eq i]
      let V := reg (S.parent i)
      exact (V.regular.contDiffAt
        (V.neighborhood_open.mem_nhds (V.contains (S.referenceInto i hz)))).differentiableAt (by simp)
    · intro u hu v hv
      rw [S.forward_eq i]
      exact derivative_pair R reg (S.parent i) (S.referenceInto i hu) (S.referenceInto i hv)
        ((dist_le_diam_of_mem (S.mesh.T i).boundedRef hu hv).trans
          ((S.reference_diameter_le i).trans (mul_le_mul_of_nonneg_left hm hD.le)))
  obtain ⟨e,H⟩ := produce _ (mul_pos (add_pos hK zero_lt_one) ha) le_rfl hb
  have hz : ∀ x ∉ (Ω : Set (E d)), displacement S.mesh e x = 0 := by
    refine BoundaryProjection.outside S.mesh e H.coherent S.faceToFace S.compatible S.boundaryFitted ?_
    intro i x hx hy
    rw [← P.cover] at hy
    obtain ⟨b,hb⟩ := mem_iUnion.mp hy
    exact H.fixed b (Finset.mem_univ b) i x ⟨hx,hb⟩
  let L : ℝ≥0 := ⟨P.rate κ h,P.rate_nonneg hk h⟩
  have hl : LipschitzWith L (displacement S.mesh e) := by
    refine BoundaryProjection.global_bound L S.realization e H.coherent hz ?_
    intro i x hx y hy
    have hi := (S.mesh.T i).mapsInverse hx
    have hj := (S.mesh.T i).mapsInverse hy
    have hu := (div_le_iff₀ (S.common_biLipschitz i).1).mp
      ((S.common_biLipschitz i).2 _ hi _ hj).1
    rw [(S.mesh.T i).rightInverse hx,(S.mesh.T i).rightInverse hy,mul_comm (dist x y)] at hu
    have he := H.secants i _ hi _ hj
    rw [Finset.card_univ,Fintype.card_fin] at he
    calc
      _ ≤ (1+2*K)^P.count*((K+1)*a)*dist ((S.mesh.T i).inverse x) ((S.mesh.T i).inverse y) := he
      _ ≤ (1+2*K)^P.count*((K+1)*a)*(D*dist x y) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = (((1+2*K)^P.count*(K+1))*D*a)*dist x y := by ring
      _ = _ := rfl
  have hle : L ≤ (1/2 : ℝ≥0) := by
    change (L : ℝ) ≤ ((1/2 : ℝ≥0) : ℝ)
    simpa [L] using! small
  let Z : RegularChange Ω := ⟨displacement S.mesh e,hl.weaken hle,hz⟩
  choose g hg hrep using H.charts
  rw [Finset.card_univ,Fintype.card_fin] at hg
  refine ⟨⟨Z,g,fun i => regB _ _ _ (hg i),?_,?_,?_,?_,P.rate_nonneg hk h,hl.dist_le_mul⟩,hg⟩
  · intro i x hx
    exact (hrep i x hx).trans (congrArg ((S.mesh.T i).forward x + ·)
      (displacement_chart S.mesh e H.coherent S.faceToFace S.compatible i hx).symm)
  · intro i j
    exact (displacement_chart S.mesh e H.coherent S.faceToFace S.compatible i
      (reference_vertex_mem S.mesh i j)).trans (H.vertices i j)
  · intro i hi x hx
    exact (displacement_cell S.mesh e H.coherent S.faceToFace S.compatible i hx).trans
      (H.unchanged i hi _ ((S.mesh.T i).mapsInverse hx))
  · intro i hi x hx
    rw [hrep i x hx,H.interior i hi x hx,error]
    abel

set_option maxHeartbeats 2100000 in
theorem project_via (B : ℕ → Fin S.mesh.n → (E d → E d) → Prop)
    (regB : ∀ n i g, B n i g → Regular P S i g)
    (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    {κ h : ℝ} (hk : 0 < κ) (hs : RefShape S.mesh κ)
    (hh : 0 < h) (hm : S.mesh.maxDiameter ≤ h) (small : P.rate κ h ≤ 1/2)
    (produce : ∀ ε : ℝ, 0 < ε →
      (∀ i, ∀ x ∈ (S.mesh.T i).refCell, ∀ y ∈ (S.mesh.T i).refCell,
        dist (error S.mesh i x) (error S.mesh i y) ≤ ε * dist x y) →
      ∃ e, Progress P S (B (Finset.univ : Finset (Fin P.count)).card)
        Finset.univ ((1+2*(((d+1 : ℕ) : ℝ)*κ))^(Finset.univ : Finset (Fin P.count)).card*ε) e) :
    ∃ X : ProjectionAt P S (P.rate κ h), ∀ i, B P.count i (X.g i) := by
  apply project_via_threshold P S B regB reg hk hs hh hm small
  exact fun ε hε _ => produce ε hε

set_option maxHeartbeats 2100000 in
theorem project_at_indexed (B : ℕ → Fin S.mesh.n → (E d → E d) → Prop)
    (regB : ∀ n i g, B n i g → Regular P S i g)
    (base : ∀ i, B 0 i (Prism.referenceSecant S.mesh i)) (step : AdvancesIndexed P S B)
    (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    {κ h : ℝ} (hk : 0 < κ) (hs : RefShape S.mesh κ)
    (hh : 0 < h) (hm : S.mesh.maxDiameter ≤ h) (small : P.rate κ h ≤ 1/2) :
    ∃ X : ProjectionAt P S (P.rate κ h), ∀ i, B P.count i (X.g i) := by
  apply project_via P S B regB reg hk hs hh hm small
  exact fun _ hε he => projected_charts_indexed P S B base step hk hs hε he Finset.univ

set_option maxHeartbeats 2100000 in
theorem project_at (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    {κ h : ℝ} (hk : 0 < κ) (hs : RefShape S.mesh κ)
    (hh : 0 < h) (hm : S.mesh.maxDiameter ≤ h) (small : P.rate κ h ≤ 1/2) :
    Nonempty (ProjectionAt P S (P.rate κ h)) := by
  obtain ⟨X,_⟩ := project_at_indexed P S (fun _ => Regular P S) (fun _ _ _ h => h)
    (regular_base P S) (fun _ a i e g hg _ h => regular_step P S a i e g hg h)
    reg hk hs hh hm small
  exact ⟨X⟩

end RitzPk.Completion.Public.PolynomialHistory.ClosedFaces
