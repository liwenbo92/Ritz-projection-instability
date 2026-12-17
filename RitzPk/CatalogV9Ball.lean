import RitzPk.IntrinsicInverseOpen
import RitzPk.Completion.Public.PolynomialImageBounds
import RitzPk.Completion.Geometry.NormalizedReferenceMeasure
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.CatalogV09
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open Geometry Geometry.PersistentFixed Geometry.FixedChart PolynomialHistory.NodalImage
open scoped Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Pull an actual physical inball back inside a reference simplex. -/
theorem pull_ball (hd : 2 ≤ d) (T : MappedCell d) {L r : ℝ} {z : E d}
    (h : ClosedCellBiLipschitz T L) (hr : 0 < r) (hb : closedBall z r ⊆ T.cell) :
    closedBall (T.inverse z) (r/(2*L)) ⊆ T.refCell := by
  have hL := h.1
  have hz : z ∈ interior T.cell :=
    interior_maximal (ball_subset_closedBall.trans hb) isOpen_ball (mem_ball_self hr)
  have hc := IntrinsicApproximation.inverse_interior hd T h hz
  have hcl : IsClosed T.refCell := (Host.chart_ref_compact T).isClosed
  have hcover : ball (T.inverse z) (r/L) ⊆ interior T.refCell ∪ T.refCellᶜ := by
    intro y hy
    by_cases hY : y ∈ T.refCell
    · left
      have he : dist (T.forward y) z < r := by
        have he := (h.2 y hY (T.inverse z) (interior_subset hc)).2
        rw [T.rightInverse (interior_subset hz)] at he
        exact he.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hL).mp hy)
      have hh := IntrinsicApproximation.inverse_interior hd T h
        (interior_maximal (ball_subset_closedBall.trans hb) isOpen_ball he)
      rwa [T.leftInverse hY] at hh
    exact Or.inr hY
  have hsmall : ball (T.inverse z) (r/L) ⊆ interior T.refCell :=
    IsPreconnected.subset_left_of_subset_union isOpen_interior hcl.isOpen_compl
      (Set.disjoint_left.mpr (fun _ hy hn => hn (interior_subset hy))) hcover
      ⟨_,mem_ball_self (div_pos hr hL),hc⟩ (convex_ball _ _).isPreconnected
  intro y hy
  exact interior_subset (hsmall (hy.trans_lt
    (div_lt_div_of_pos_left hr hL (by linarith))))

theorem reference_shape (hd : 2 ≤ d) (M : MappedMesh Ω) {κ L : ℝ}
    (hκ : 0 < κ) (hL : 0 < L) (hs : M.ShapeBound κ)
    (hb : ∀ i, ClosedCellBiLipschitz (M.T i) L) : RefShape M (4*κ*L^2) := by
  letI : NeZero d := ⟨by omega⟩
  intro i
  let T := M.T i
  have ht : 0 < diam T.cell := cell_diameter_pos (by omega) M i
  obtain ⟨z,hz⟩ := NormalizedReference.physical_ball_of_shape (by omega) T
    hκ ht (hs i).1 (hs i).2
  have hr : 0 < diam T.cell / (2*κ) / (2*L) := by positivity
  have hr' : diam T.cell / (2*κ) / (2*L) ≤ physicalInradius T.refCell :=
    le_csSup (inscribedRadii_bddAbove T.boundedRef)
      ⟨hr.le,T.inverse z,pull_ball hd T (hb i) (by positivity) hz⟩
  have hdiam : diam T.refCell ≤ diam T.cell * L := by
    apply diam_le_of_forall_dist_le (by positivity)
    intro x hx y hy
    exact (div_le_iff₀ hL).mp (((hb i).2 x hx y hy).1.trans
      (dist_le_diam_of_mem T.compactCell.isBounded (T.mapsForward hx) (T.mapsForward hy)))
  refine ⟨hr.trans_le hr', (div_le_iff₀ (hr.trans_le hr')).mpr ?_⟩
  calc
    _ ≤ diam T.cell * L := hdiam
    _ = 4*κ*L^2 * (diam T.cell / (2*κ) / (2*L)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr' (by positivity)

end RitzPk.Completion.Public.CatalogV09
