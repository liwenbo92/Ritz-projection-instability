import RitzPk.CatalogV9Ball
import RitzPk.Completion.Geometry.PersistentFixedApproximation
import RitzPk.Completion.Public.SuppliedScheduleInterface
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.CatalogV09
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Geometry Geometry.PersistentFixed Geometry.FixedChart PolynomialHistory.NodalImage
open scoped Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def canonical (R : FixedRealization Ω) (hd : 0 < d) {L : ℝ} (h : (normal R.mesh).MetricBounds L) :
    FixedRealization Ω where
  mesh := normal R.mesh
  faceToFace := (conformity R).1
  compatible := (conformity R).2.1
  boundaryFitted := (conformity R).2.2
  chartBound i := max (L / diam ((normal R.mesh).T i).cell) (L * diam ((normal R.mesh).T i).cell)
  chartBiLipschitz i := by
    have hL := h.1
    have hp := FixedChart.cell_diameter_pos hd (normal R.mesh) i
    refine ⟨by positivity,?_⟩
    intro x hx y hy
    obtain ⟨ha,hb⟩ := h.2 i x hx y hy
    constructor
    · apply le_trans _ ha
      apply (div_le_iff₀ (by positivity : 0 < max (L / diam ((normal R.mesh).T i).cell)
        (L * diam ((normal R.mesh).T i).cell))).mpr
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
      exact le_of_eq (by field_simp)
    · exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

def restrict_normal (R : FixedRealization Ω) :
    FixedRefinement R (normal R.mesh) where
  parent := id
  reference i := (toRaw R.mesh i).toAffineMap
  referenceInto i := (Host.reparametrizeCell_parent _ (toRaw R.mesh i)).1.mapsTo
  forwardIdentity i := (Host.reparametrizeCell_parent _ (toRaw R.mesh i)).2
  faceToFace := (conformity R).1
  compatible := (conformity R).2.1
  boundaryFitted := (conformity R).2.2

theorem raw_bi {L : ℝ} (R : FixedRealization Ω) (S : RawSubdivision R)
    (hl : commonChartBound R ≤ L) : ∀ i, ClosedCellBiLipschitz (S.mesh.T i) L := by
  intro i
  have h := common_biLipschitz R (S.parent i)
  refine ⟨h.1.trans_le hl,?_⟩
  intro x hx y hy
  rw [S.forward_eq]
  have he := h.2 x (S.referenceInto i hx) y (S.referenceInto i hy)
  exact ⟨(div_le_div_of_nonneg_left dist_nonneg h.1 hl).trans he.1,
    he.2.trans (mul_le_mul_of_nonneg_right hl dist_nonneg)⟩

theorem raw_small (hd : 2 ≤ d) (R : FixedRealization Ω) {κ : ℝ} (hκ : 0 < κ)
    (k : ℕ) (hk : 1 ≤ k) (u : H01 Ω) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∀ S : RawSubdivision R, S.mesh.ShapeBound κ →
      S.mesh.maxDiameter ≤ 1/(n+1 : ℝ) →
      ∃ v : (S.mesh.pkStage k).V, ‖u-(show H01 Ω from v.val)‖ < ε := by
  by_contra! h
  choose S hs hm hn using h
  have hf : Tendsto (fun j => (S j).mesh.maxDiameter) atTop (𝓝 0) := by
    apply squeeze_zero _ hm tendsto_one_div_add_atTop_nhds_zero_nat
    intro i
    let M := (S i).mesh
    exact diam_nonneg.trans (cell_diameter_bounds M ⟨0,M.nPos⟩).2
  have hp := commonChartBound_pos R
  have href j := reference_shape hd _ hκ hp (hs j) (raw_bi R (S j) le_rfl)
  obtain ⟨j,v,hv⟩ := (allLater_H01Approximation (by omega) R S
    (by positivity : 0 < 4*κ*(commonChartBound R)^2) href hf k hk u ε hε).exists
  exact (hn j v).not_gt hv

end RitzPk.Completion.Public.CatalogV09
