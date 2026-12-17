import V09Audit.Windows

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace RitzPk.Resolution.V09.Window
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Completion Completion.Public Completion.Geometry Set MeasureTheory Metric Filter
open Completion.Public.SuppliedNormalized
open scoped Classical ENNReal Distributions Topology NNReal
variable {d k : ℕ} {A : AffineBasis (Fin (d+1)) ℝ (E d)} {L : ℝ} {K : Set (E d)}
  {hd : 2 ≤ d} {P : InsertionConstants} {l Λ ν a r δ : ℝ}

theorem compact_meeting {D : TopologicalSpace.Opens (E d)} (hc : IsCompact K)
    (hi : K ⊆ (D : Set (E d))) :
    ∃ (K' : Set (E d)) (r : ℝ), IsCompact K' ∧ K' ⊆ (D : Set (E d)) ∧ 0 < r ∧
    ∀ (M : MappedMesh D) (i : Fin M.n), M.maxDiameter ≤ r →
      ((M.T i).cell ∩ K).Nonempty → (M.T i).cell ⊆ K' := by
  obtain ⟨r,hr,h⟩ := hc.exists_cthickening_subset_open D.isOpen hi
  refine ⟨_,r,hc.cthickening,h,hr,?_⟩
  rintro M i hm ⟨x,hx,hK⟩ y hy
  exact mem_cthickening_of_dist_le y x r K hK
    ((dist_le_diam_of_mem (M.T i).compactCell.isBounded hy hx).trans
      ((FixedChart.cell_diameter_bounds M i).2.trans hm))

theorem exterior (X : Host A L K) {n : ℕ} (Z : Work hd k P l X n)
    (hl : 0 < l) {κ : ℝ} (hκ : ∀ i, i ≠ X.i →
      0 < physicalInradius (X.R.mesh.T i).cell ∧
      diam (X.R.mesh.T i).cell / physicalInradius (X.R.mesh.T i).cell ≤ κ) :
    ∃ R : FixedRealization X.D, R.mesh = Z.Y.mesh ∧
      R.mesh.ShapeBound (max κ (2*l^2*refShape (FixedHostNormalized.canonicalBasis d))) ∧
      (∀ i, ((X.R.mesh.T i).cell ∩ frontier (X.D : Set (E d))).Nonempty →
        ∃ j, R.mesh.T j = X.R.mesh.T i) := by
  have hbound (i) : ∃ B, ClosedCellBiLipschitz (Z.Y.mesh.T i) B := by
    by_cases he : Z.Y.parent i = Z.Y.host
    · let s := diam (Z.Y.mesh.T i).cell
      have hp : 0 < s := FixedChart.cell_diameter_pos (by omega) _ _
      refine ⟨max (l/s) (l*s),lt_max_of_lt_left (by positivity),?_⟩
      intro x hx y hy
      have h := (Z.shape i (he.trans Z.selected)).2.2 x hx y hy
      refine ⟨?_,h.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)⟩
      apply (div_le_div_of_nonneg_left dist_nonneg (div_pos hl hp) (le_max_left _ _)).trans
      rw [div_div_eq_mul_div,mul_comm,← div_mul_eq_mul_div]
      exact h.1
    rw [Z.Y.noExtraExterior i he]
    exact ⟨_,X.R.chartBiLipschitz _⟩
  choose B hB using hbound
  let R : FixedRealization X.D :=
    ⟨Z.Y.mesh,Z.Y.faceToFace,Z.Y.compatible,Z.Y.boundary,B,hB⟩
  refine ⟨R,rfl,?_,?_⟩
  · intro i
    by_cases he : Z.Y.parent i = Z.Y.host
    · have hi := Z.shape i (he.trans Z.selected)
      have hh := host_shape (by omega : 0 < d) hl (FixedHostNormalized.canonicalBasis d) R i hi.1 hi.2.2
      exact ⟨hh.1,hh.2.trans (le_max_right _ _)⟩
    change 0 < physicalInradius (Z.Y.mesh.T i).cell ∧ diam (Z.Y.mesh.T i).cell / _ ≤ _
    rw [Z.Y.noExtraExterior i he]
    have hi := hκ _ (fun h => he (h.trans Z.selected.symm))
    exact ⟨hi.1,hi.2.trans (le_max_left _ _)⟩
  rintro i ⟨x,hx,hf⟩
  apply Z.Y.everyExterior
  intro he
  rw [he,Z.selected] at hx
  exact hf.2 (X.D.isOpen.interior_eq.symm ▸ X.inside (X.localizes hx))

def PowerWindows (G : Set (Host A L K)) (a r : ℝ) :=
  ∃ U V T : ℝ, 1 ≤ U ∧ 0 ≤ V ∧ ∀ t ≥ T, ∃ X ∈ G, t ≤ X.t ∧ X.t ≤ U*t+V ∧ a*X.H^r ≤ X.h

theorem from_minimum {G : Set (Host A L K)} (hd : 2 ≤ d) (ha : 0 < a)
    (hΛ : 0 < Λ) (hr : r < ν) (hw : PowerWindows G a r) :
    Windows G Λ ν a r := by
  obtain ⟨U,V,T,hU,hV,h⟩ := hw
  have hp := sub_pos.mpr hr
  refine ⟨U,V,max T ((Real.log Λ-Real.log a)/(ν-r)),hU,hV,?_⟩
  intro t ht
  obtain ⟨X,hX,hl,hu,hm⟩ := h t ((le_max_left _ _).trans ht)
  have hH := (FixedChart.diameters_pos (by omega : 0 < d) X.R.mesh).2
  refine ⟨X,hX,hl,hu,le_trans ?_ hm,hm.trans (FixedChart.cell_diameter_bounds X.R.mesh X.i).1⟩
  have h1 := (div_le_iff₀ hp).mp ((le_max_right _ _).trans (ht.trans hl))
  rw [Host.t,one_div,Real.log_inv] at h1
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul hΛ.ne' (Real.rpow_pos_of_pos hH _).ne',
    Real.log_mul ha.ne' (Real.rpow_pos_of_pos hH _).ne',Real.log_rpow hH,Real.log_rpow hH]
  linarith

end RitzPk.Resolution.V09.Window
end
