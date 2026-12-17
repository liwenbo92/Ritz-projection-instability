import V09Audit.Best
import V09Audit.Square

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace RitzPk.V09Audit
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open CornerV5 PlanarV5 PlanarV5.Regular PlanarV5.Regular.Polygon PlanarV5.Regular.Reduce
open scoped Classical Topology Distributions ENNReal
local notation "V" => E 2
local notation "D" => box 2
local notation "R" => meshRitz (by decide) D (box_bounded 2) 1
local notation "N" => physicalEssentialSup D

/-- Both conclusions of the introduction, with a prescribed area exponent. -/
theorem same_square :
    ∃ (K : Set V) (κ c γ : ℝ), IsCompact K ∧ K ⊆ (D : Set V) ∧
    0 < κ ∧ 0 < c ∧ 1 < γ ∧
    ∀ α : ℝ, 2 < α → ∀ Λ : ℝ, 0 < Λ →
    ∃ (M : ℕ → BoundaryFittedMesh D) (w : ℕ → TestFunction D ℝ ⊤) (b C B : ℝ),
    0 < b ∧ 0 < C ∧ 0 < B ∧ Tendsto (fun j => (M j).maxDiameter) atTop (𝓝 0) ∧
    (∀ j : ℕ, 1 ≤ j →
      let u := H01_test D (w j)
      (M j).ShapeBound κ ∧ Λ*(M j).maxDiameter^(α/2) ≤ (M j).minDiameter ∧
      1 + |Real.log (M j).minDiameter| ≤ B*(1+(j:ℝ)) ∧
      (∀ t : simplicialTopCells (M j).complex,
        b*(M j).maxDiameter^α ≤ volume.real (simplicialTopCellHull (M j).complex t)) ∧
      tsupport (w j : V → ℝ) ⊆ K ∧ (∀ x, 0 ≤ w j x) ∧ N u = 1 ∧
      bestError 1 (M j) u ≤ 1 ∧ c*γ^j ≤ (N (R (M j) u)).toReal ∧
      (∀ (z : H01 D) (A : MatrixL2 D), WeakHessian z A → hessianSup A ≠ ⊤ →
        N (z - R (M j) z) ≤ ENNReal.ofReal
          (C*(M j).maxDiameter^2*(1+|Real.log (M j).maxDiameter|)*(hessianSup A).toReal))) ∧
    (∀ p : ℝ, Tendsto (fun j =>
      let u := H01_test D (w j)
      (N (u - R (M j) u)).toReal / (1 + |Real.log (M j).minDiameter|)^p) atTop atTop) ∧
    (∀ p : ℝ, Tendsto (fun j =>
      (N (R (M j) (H01_test D (w j)))).toReal /
        (1 + |Real.log (M j).minDiameter|)^p) atTop atTop) ∧
    (∀ u : H01 D, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∃ v : simplicialFullPk D 1 (M j).complex, ‖u - v.val‖ < ε) ∧
    ∀ u : H01 D, Tendsto (fun j => ‖u - R (M j) u‖) atTop (𝓝 0) := by
  have hn : (D : Set V).Nonempty := ⟨_,center_inside 2⟩
  obtain ⟨K,c,γ,κ,_,hk,hs,hc,hγ,hκ,_,h⟩ :=
    strongInstability (by decide) D (box_bounded 2) hn squareMesh 1 le_rfl 1 one_pos
  refine ⟨K,κ,c,γ,hk,hs,hκ,hc,hγ,?_⟩
  intro α ha Λ hl
  obtain ⟨M,w,B,hB,hshape,hsupp,hpos,hone,hfine,_,hg,hsize,hf,hsig,_,hlog,happ,_,hconv⟩ :=
    h Λ (α/2) hl (by linarith)
  let b := Λ^2 * unitArea / (2*κ)^2
  have hb : 0 < b := by have := area_unit_pos; unfold b; positivity
  obtain ⟨C,hC,hA⟩ := appendix_A1_area squareCuts hn (box_bounded 2) κ hb α
  have hu (j) : N (H01_test D (w j)) = 1 := by
    have he : (H01_value D (H01_test D (w j)) : V → ℝ) =ᵐ[volume] w j :=
      testPairLinear_value_ae D (w j)
    exact (eLpNorm_congr_ae (he.filter_mono (ae_mono Measure.restrict_le_self))).trans (hone j)
  refine ⟨M,w,b,C,B,hb,hC,hB,hfine,?_,?_,by simpa only [div_one] using hlog,happ,hconv⟩
  · intro j hj u
    have ar := area_of_grade hn hκ hl _ (hshape j) (hg j hj)
    rw [show 2*(α/2) = α by ring] at ar
    exact ⟨hshape j,hg j hj,by simpa only [div_one] using hsize j hj,ar,hsupp j,hpos j,hu j,(best_zero 1 _ u).trans_eq (hu j),
      hsig j hj,hA _ (hshape j) ar⟩
  intro p
  apply Filter.tendsto_atTop.2
  intro a
  filter_upwards [(hlog p).eventually (eventually_ge_atTop (2*a)),
    (hlog 0).eventually (eventually_ge_atTop 2)] with j hp hz
  have ht := (unit_error_lower _ _ (hu j) (hf j)).2
  simp only [div_one, Real.rpow_zero] at hp hz
  have hL := Real.rpow_pos_of_pos (by positivity : 0 < 1 + |Real.log (M j).minDiameter|) p
  apply (le_div_iff₀ hL).mpr
  linarith only [(le_div_iff₀ hL).mp hp,hz,ht]

end RitzPk.V09Audit
end
