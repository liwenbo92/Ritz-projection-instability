import RitzPk.Completion.Geometry.IntrinsicRankOne
import RitzPk.Completion.Geometry.CutGraphLocalization
import RitzPk.Completion.Geometry.HostFiniteDifference
import RitzPk.Completion.Geometry.HostChangeVariables
import RitzMain.Geometry.BoundedExtension

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.Intrinsic
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Distributions Topology

variable {d : ℕ}

theorem forward_extension (T : MappedCell d) {L : ℝ} (hL : ClosedCellBiLipschitz T L) :
    ∃ (f : E d → E d) (A : ℝ≥0), EqOn f T.forward T.refCell ∧
      LipschitzWith A f ∧ HasCompactSupport f := by
  obtain ⟨C,_,he⟩ := RitzMain.Geometry.exists_compact_lipschitz_extension_constant (E := E d)
  obtain ⟨M,hMpos,hM⟩ := T.compactCell.isBounded.exists_pos_norm_le
  obtain ⟨f,hf,_,hl,hc⟩ := he T.refCell T.boundedRef T.forward _ ⟨M,hMpos.le⟩
    (Host.closedCell_forward_lipschitz T hL) (fun _ hx => hM _ (T.mapsForward hx))
  exact ⟨f,_,hf,hl,hc⟩

theorem local_pullback (T : MappedCell d) {L : ℝ} (hL : ClosedCellBiLipschitz T L)
    {p : E d} (hp : p ∈ interior T.refCell) {r : ℝ}
    (hrK : closedBall p r ⊆ interior T.refCell)
    (φ : TestFunction (⟨ball (T.forward p) (r/L),isOpen_ball⟩ :
      TopologicalSpace.Opens (E d)) ℝ ⊤) :
    ∃ (u : E d → ℝ) (N : ℝ≥0), EqOn u ((φ : E d → ℝ) ∘ T.forward) T.refCell ∧
      LipschitzWith N u ∧ HasCompactSupport u ∧ tsupport u ⊆ interior T.refCell := by
  obtain ⟨f,A,he,hf,_⟩ := forward_extension T hL
  obtain ⟨b,_,hb⟩ := Cut.compact_envelope
    (⟨interior T.refCell,isOpen_interior⟩ : TopologicalSpace.Opens (E d))
    (isCompact_closedBall p r) hrK (zero_le_one : (0:ℝ) ≤ 1)
  obtain ⟨B,hB⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    b.hasCompactSupport b.contDiff (by simp)
  obtain ⟨D,hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    φ.hasCompactSupport φ.contDiff (by simp)
  obtain ⟨Y,hY⟩ := hB.continuous.bounded_above_of_compact_support b.hasCompactSupport
  obtain ⟨Z,hZ⟩ := hD.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hY0 : 0 ≤ Y := (abs_nonneg (b p)).trans (hY p)
  have hZ0 : 0 ≤ Z := (abs_nonneg (φ p)).trans (hZ p)
  have hl := Host.bounded_product_lipschitz (C := ⟨Y,hY0⟩) (D := ⟨Z,hZ0⟩)
    hB (hD.comp hf) (fun x => hY x) (fun x => hZ (f x))
  refine ⟨fun x => b x * φ (f x),_,?_,hl,b.hasCompactSupport.mul_right,?_⟩
  · intro x hx
    change b x * φ (f x) = φ (T.forward x)
    rw [he hx]
    by_cases hz : φ (T.forward x) = 0
    · rw [hz,mul_zero]
    have hy : T.forward x ∈ ball (T.forward p) (r/L) :=
      φ.tsupport_subset (subset_tsupport _ hz)
    have hdist := lt_of_le_of_lt (hL.2 x hx p (interior_subset hp)).1 (mem_ball.mp hy)
    have hx' : x ∈ closedBall p r := mem_closedBall.mpr
      (by
        have h := (div_lt_iff₀ hL.1).mp hdist
        rw [div_mul_cancel₀ _ hL.1.ne'] at h
        exact h.le)
    rw [hb x hx',one_mul]
  · apply Subset.trans _ b.tsupport_subset
    apply closure_mono
    intro x hx
    change b x ≠ 0
    intro hz
    exact hx (show b x * φ (f x) = 0 by rw [hz,zero_mul])

theorem integral_chart_row (hd : 2 ≤ d) (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L) (hconv : Convex ℝ T.refCell)
    {p : E d} (hp : p ∈ interior T.refCell) {r : ℝ}
    (hrK : closedBall p r ⊆ interior T.refCell)
    (φ : TestFunction (⟨ball (T.forward p) (r/L),isOpen_ball⟩ :
       TopologicalSpace.Opens (E d)) ℝ ⊤)
    (b : Module.Basis (Fin d) ℝ (E d)) (i : Fin d) :
    (∫ x in T.refCell, fderiv ℝ (φ : E d → ℝ) (T.forward x) (b i) *
      (fderiv ℝ T.forward x).det) = 0 := by
  obtain ⟨f,A,he,hf,hc⟩ := forward_extension T hL
  obtain ⟨u,N,hu,hl,huc,hsub⟩ := local_pullback T hL hp hrK φ
  let R := eraseRow b i
  let v := (ContinuousLinearMap.id ℝ ℝ).smulRight (b i)
  let G := (R ∘ f) + (v ∘ u)
  have hg := (R.lipschitz.comp hf).add (v.lipschitz.comp hl)
  have hgc : HasCompactSupport G :=
    (hc.comp_left (map_zero R)).add (huc.comp_left (map_zero v))
  let w := fun x => fderiv ℝ (φ : E d → ℝ) (T.forward x) (b i) * (fderiv ℝ T.forward x).det
  have hm := (Host.chart_ref_compact T).measurableSet
  have hi : ∀ᵐ x ∂volume.restrict T.refCell, x ∈ interior T.refCell := by
    rw [convex_restrictVolume_eq_interior T.refCell hconv]
    exact ae_restrict_mem isOpen_interior.measurableSet
  have hdiff := Host.closedCell_ae_forward_differentiable_of_convex T hL hconv
  have hae : T.refCell.indicator w =ᵐ[volume] (fun x => (fderiv ℝ G x).det) := by
    filter_upwards [(ae_restrict_iff' hm).mp hi,(ae_restrict_iff' hm).mp hdiff,
      hf.ae_differentiableAt (μ := volume)] with x hx hdx hfx
    by_cases hxK : x ∈ T.refCell
    · let H := fun y => R y + φ y • b i
      have hnear : G =ᶠ[𝓝 x] H ∘ T.forward := by
        filter_upwards [mem_interior_iff_mem_nhds.mp (hx hxK)] with z hz
        change R (f z) + u z • b i = R (T.forward z) + φ (T.forward z) • b i
        rw [he hz,hu hz,Function.comp_apply]
      let l := fderiv ℝ (φ : E d → ℝ) (T.forward x)
      have hφ : HasFDerivAt (φ : E d → ℝ) l (T.forward x) :=
        (φ.contDiff.differentiable (by simp) _).hasFDerivAt
      have hH : HasFDerivAt H (R + l.smulRight (b i)) (T.forward x) :=
        R.hasFDerivAt.add (v.hasFDerivAt.comp (T.forward x) hφ)
      rw [indicator_of_mem hxK,hnear.fderiv_eq,
        (hH.comp x (hdx hxK).hasFDerivAt).fderiv,det_comp_clm]
      change w x = (eraseRow b i + l.smulRight (b i)).det * _
      rw [replaceRow_det]
      <;> rfl
    · have hnear : G =ᶠ[𝓝 x] R ∘ f := by
        have hx' : x ∈ (tsupport u)ᶜ := fun hs => hxK (interior_subset (hsub hs))
        filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hx'] with z hz
        change R (f z) + v (u z) = R (f z)
        rw [image_eq_zero_of_notMem_tsupport hz,map_zero,add_zero]
      rw [indicator_of_notMem hxK,hnear.fderiv_eq,
        (R.hasFDerivAt.comp x hfx.hasFDerivAt).fderiv,det_comp_clm]
      change (0:ℝ) = (eraseRow b i).det * _
      rw [eraseRow_det,zero_mul]
  change (∫ x in T.refCell, w x) = _
  rw [← integral_indicator hm,integral_congr_ae hae]
  exact integral_det_zero hd G hg hgc

end RitzPk.Completion.Geometry.Intrinsic
