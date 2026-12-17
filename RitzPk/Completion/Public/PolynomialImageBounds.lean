import RitzPk.Completion.Public.PolynomialNormalizedImage
import RitzPk.Completion.Geometry.PersistentFixedRaw
import RitzMain.Realization.AdmissibleRitzBackground

/-! Uniform metric estimates for the actual interpolated mesh. Only the
original parent distortion and the raw reference shape enter the bound. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.NodalImage
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzPk.Completion.Geometry PersistentFixed FixedChart Set Metric MeasureTheory
open scoped Classical NNReal

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {R U : FixedRealization Ω} {κ L : ℝ}

def RefShape (M : MappedMesh Ω) (κ : ℝ) : Prop :=
  ∀ i, 0 < physicalInradius (M.T i).refCell ∧
    diam (M.T i).refCell / physicalInradius (M.T i).refCell ≤ κ

/-- One constant works for all domains, subdivisions and motions. -/
theorem normal_metric (hd : 0 < d) (hκ : 0 < κ) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : TopologicalSpace.Opens (E d)} (M : MappedMesh D),
      RefShape M κ → (∀ i, ClosedCellBiLipschitz (M.T i) L) →
      (normal M).MetricBounds C := by
  obtain ⟨Lr,hLr,hnorm⟩ := AffineSimplexNormalization.exists_uniform_normalization
    hd (FixedGrid.canonicalBasis d) κ hκ
  let C := L^2 * Lr
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro D M hshape hbi
  refine ⟨hC,?_⟩
  intro i x hx y hy
  let A := toRaw M i
  let Hr := diam (M.T i).refCell
  let Hp := diam (M.T i).cell
  have hh : affineBasisHull (CompatibleNodal.referenceBasis M i) = (M.T i).refCell :=
    CompatibleNodal.referenceBasis_hull M i
  have ha := hnorm (CompatibleNodal.referenceBasis M i)
    (by rw [hh]; exact (hshape i).1) (by rw [hh]; exact (hshape i).2) x y
  rw [hh] at ha
  have hA := (Host.reparametrizeCell_parent (M.T i) A).1
  have ho := (hbi i).2 (A x) (hA.mapsTo hx) (A y) (hA.mapsTo hy)
  have hs := image_diameter_bounds (M.T i) (hbi i) (Set.Subset.refl _)
    (Host.chart_ref_compact (M.T i))
  rw [Host.chart_forward_image] at hs
  have hu : Hp ≤ L * Hr := hs.2
  have hl : Hr ≤ L * Hp := by
    rw [mul_comm]
    exact (div_le_iff₀ hL).mp hs.1
  constructor
  · change (Hp / C) * dist x y ≤ dist ((M.T i).forward (A x)) ((M.T i).forward (A y))
    calc
      _ ≤ ((L * Hr) / C) * dist x y := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hu hC.le) dist_nonneg
      _ = ((Hr / Lr) * dist x y) / L := by dsimp only [C]; field_simp [hL.ne', hLr.ne'] <;> ring
      _ ≤ dist (A x) (A y) / L := div_le_div_of_nonneg_right ha.1 hL.le
      _ ≤ _ := ho.1
  · change dist ((M.T i).forward (A x)) ((M.T i).forward (A y)) ≤ C * Hp * dist x y
    calc
      _ ≤ L * dist (A x) (A y) := ho.2
      _ ≤ L * (Lr * Hr * dist x y) := mul_le_mul_of_nonneg_left ha.2 hL.le
      _ = (L * Lr * dist x y) * Hr := by ring
      _ ≤ (L * Lr * dist x y) * (L * Hp) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = C * Hp * dist x y := by dsimp only [C]; ring

namespace Motion
variable {K : ℝ≥0} (X : Motion U q K)

theorem diam_bounds (i : Fin U.mesh.n) :
    diam (U.mesh.T i).cell ≤ (K:ℝ) * diam (X.raw.T i).cell ∧
    diam (X.raw.T i).cell ≤ (K:ℝ) * diam (U.mesh.T i).cell := by
  constructor
  · apply diam_le_of_forall_dist_le (mul_nonneg K.coe_nonneg diam_nonneg)
    intro x hx y hy
    exact (X.lower x y).trans (mul_le_mul_of_nonneg_left (dist_le_diam_of_mem
      (X.raw.T i).compactCell.isBounded ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩) K.coe_nonneg)
  · apply diam_le_of_forall_dist_le (mul_nonneg K.coe_nonneg diam_nonneg)
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact (X.upper x y).trans (mul_le_mul_of_nonneg_left (dist_le_diam_of_mem
      (U.mesh.T i).compactCell.isBounded hx hy) K.coe_nonneg)

theorem boundary_iff (i : Fin U.mesh.n) :
    ((X.raw.T i).cell ∩ frontier (X.domain : Set (E d))).Nonempty ↔
    ((U.mesh.T i).cell ∩ frontier (Ω : Set (E d))).Nonempty := by
  rw [← X.frontier_eq]
  change (X.home '' (U.mesh.T i).cell ∩ X.home '' frontier (Ω : Set (E d))).Nonempty ↔ _
  rw [← Set.image_inter X.home.injective, Set.image_nonempty]

theorem shape [NeZero K] (hd : 0 < d) (hk : 0 < κ) (hs : RefShape U.mesh κ)
    (hL : 0 < L) (h : ∀ i, U.chartBound i ≤ L) :
    X.raw.ShapeBound (2*((K:ℝ)*L)^2*κ) := by
  intro i
  let V := X.rawRealization
  obtain ⟨x,hx⟩ := V.mesh.interiorsNonempty i
  have hn : (V.mesh.T i).refCell.Nonempty :=
    ⟨_, (V.mesh.T i).mapsInverse (interior_subset hx)⟩
  have ht := image_shape_bound hd V i (Set.Subset.refl _) (Host.chart_ref_compact _) hn
    (hs i).1 (hs i).2
  rw [Host.chart_forward_image] at ht
  refine ⟨ht.1,ht.2.trans ?_⟩
  have hi : 0 < U.chartBound i := (U.chartBiLipschitz i).1
  change 2*((K:ℝ)*U.chartBound i)^2*κ ≤ _
  gcongr
  exact h i

end Motion

theorem subdivision_metric_with (K : ℝ≥0) [NeZero K] (hd : 0 < d) (R : FixedRealization Ω) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : RawSubdivision R), RefShape S.mesh κ →
      ∀ {q : ℕ} (X : Motion S.realization q K), (normal X.raw).MetricBounds C := by
  have hk : 0 < (K:ℝ) := lt_of_le_of_ne K.coe_nonneg (Ne.symm (by exact_mod_cast (NeZero.ne K)))
  obtain ⟨C,hC,h⟩ := normal_metric hd hκ (mul_pos hk
    (commonChartBound_pos R))
  refine ⟨C,hC,?_⟩
  intro S hs q X
  apply h X.raw hs
  intro i
  apply X.tile_bound i
  refine ⟨commonChartBound_pos R,?_⟩
  intro x hx y hy
  change dist x y / commonChartBound R ≤ dist ((S.mesh.T i).forward x) ((S.mesh.T i).forward y) ∧
    dist ((S.mesh.T i).forward x) ((S.mesh.T i).forward y) ≤ commonChartBound R * dist x y
  rw [S.forward_eq]
  exact (common_biLipschitz R (S.parent i)).2 x (S.referenceInto i hx) y (S.referenceInto i hy)

theorem subdivision_metric (hd : 0 < d) (R : FixedRealization Ω) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : RawSubdivision R), RefShape S.mesh κ →
      ∀ {q : ℕ} (X : Motion S.realization q), (normal X.raw).MetricBounds C :=
  subdivision_metric_with 2 hd R hκ

end RitzPk.Completion.Public.PolynomialHistory.NodalImage
