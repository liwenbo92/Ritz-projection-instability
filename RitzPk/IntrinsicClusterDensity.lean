import RitzPk.IntrinsicComponents
import RitzPk.IntrinsicSequence
import RitzPk.IntrinsicStar

/-!
# All-later density for intrinsic whole exceptional components
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.IntrinsicApproximation
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation Set Metric MeasureTheory Filter
open Public CompatibleNodal Geometry.ExceptionalClusters
open scoped Classical BigOperators NNReal ENNReal Distributions Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

open ExceptionalClusterNodal
variable {N : ℕ}

theorem clustered_representative_energy_le (hd : 0<d) (R : Frame Ω)
    (f : E d → ℝ) {B C Γ : ℝ≥0} (hf : LipschitzWith B f)
    (hfD : Differentiable ℝ f) (hC : LipschitzWith C (fderiv ℝ f))
    (hΓ : 0<(Γ : ℝ)) (hshape : R.mesh.ShapeBound Γ)
    (S : Set (E d)) (hS : IsCompact S) {r δ H Q : ℝ}
    (hr : 0≤r) (hH : 0≤H) (hQ : 1≤Q) (hsmall : r+((N : ℝ)+1)*H≤δ)
    (hdiam : ∀ i, diam (R.mesh.T i).cell≤H)
    (hcard : ∀ a : BadCell R.mesh, ((R.mesh.T a.val).cell∩cthickening δ S).Nonempty →
      (exceptionalCluster R.mesh a).card≤N)
    (hneighbor : ∀ i t, ((R.mesh.T i).cell∩cthickening δ S).Nonempty →
      VertexNeighbors R.mesh i t → diam (R.mesh.T t).cell≤Q*diam (R.mesh.T i).cell)
    (hK : IsCompact (cthickening r S)) (hKΩ : cthickening r S⊆(Ω : Set (E d)))
    (hfK : tsupport f⊆cthickening r S) (hfU : tsupport f⊆cthickening δ S)
    (hstar : ∀ (i : Fin R.mesh.n) (v : Fin (d+1)),
      assigned R.mesh f (physicalVertex R.mesh i v)≠0 → (R.mesh.T i).cell⊆cthickening r S) :
    (∫⁻ x, ENNReal.ofReal (‖CompatibleNodal.interpolant R.mesh (assigned R.mesh f) x-f x‖^2))+
      (∫⁻ x, ENNReal.ofReal (‖gradient (CompatibleNodal.interpolant R.mesh (assigned R.mesh f)) x-
        gradient f x‖^2)) ≤
      ENNReal.ofReal (((B : ℝ)*((N : ℝ)+1)*H)^2)*volume (cthickening r S)+
      ENNReal.ofReal ((((d+1 : ℕ) : ℝ)*(Γ : ℝ)*(C : ℝ)*H)^2)*volume (cthickening r S)+
      ENNReal.ofReal ((gradientBound d N Γ B Q)^2)*starVolumeFactor d Γ Q*
        volume (cthickening δ S∩exceptionalRegion R.mesh) := by
  have hv := lintegral_mono (μ := volume) (IntrinsicApproximation.clustered_value_error_le R f hf hH hdiam
    (cthickening r S) (cthickening δ S) hKΩ hfK hfU hcard hstar)
  have hg := lintegral_mono_ae (IntrinsicApproximation.clustered_gradient_error_le R f hf hfD hC hshape
    S hS hr hH hQ hsmall hdiam hcard hneighbor hK hKΩ hfK hstar)
  have hconst (U : Set (E d)) (hU : MeasurableSet U) (a : ℝ≥0∞) :
      (∫⁻ x, U.indicator (fun _ : E d => a) x)=a*volume U := by
    rw [lintegral_indicator hU,lintegral_const,Measure.restrict_apply_univ]
  rw [hconst _ hK.measurableSet] at hv
  rw [lintegral_add_left (measurable_const.indicator hK.measurableSet),
    hconst _ hK.measurableSet,hconst _ (influenceRegion_measurable R.mesh _)] at hg
  have hvolume := mul_le_mul_right
    (influenceRegion_volume_le hd R.mesh (cthickening δ S) hΓ hQ hshape hneighbor)
    (ENNReal.ofReal ((gradientBound d N Γ B Q)^2))
  have hg' := hg.trans (add_le_add le_rfl hvolume)
  simpa only [add_assoc,mul_assoc] using! add_le_add hv hg'

/-- The exact original all-later contract follows on the original
supplied meshes for every full degree k >= 1. The dimension assumption
is used for positive physical cell diameters and their actual inballs. -/
theorem allLaterDensity_of_boundedClusters (hd : 0<d) (B : Sequence Ω)
    (k : ℕ) (hk : 1≤k) (fine : CatalogueFine B)
    (neighbors : LocalNeighborComparability B) (bad : VanishingBadVolume B)
    (clusters : BoundedExceptionalClusters B) : AllLaterDensity B k := by
  apply allLater_H01Approximation_of_tests Ω (fun j => ((B.realization j).mesh.pkStage k).V)
  intro φ ε hε
  obtain ⟨δ,hδ,hOuter,hOuterΩ⟩ := compact_test_support_enlargement Ω φ
  let S := tsupport (φ : E d → ℝ)
  let U := cthickening δ S
  let r : ℝ := δ/2
  let K := cthickening r S
  have hr : 0≤r := (half_pos hδ).le
  have hKU : K⊆U := cthickening_mono (by dsimp only [r]; linarith) S
  have hK : IsCompact K := hOuter.of_isClosed_subset isClosed_cthickening hKU
  have hKΩ : K⊆(Ω : Set (E d)) := hKU.trans hOuterΩ
  have hφK : S⊆K := self_subset_cthickening _
  have hφU : S⊆U := self_subset_cthickening _
  obtain ⟨N,hclusters⟩ := clusters U hOuter hOuterΩ
  obtain ⟨Q,hQ,hneighbors⟩ := neighbors U hOuter hOuterΩ
  obtain ⟨Bφ,hBφ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    φ.hasCompactSupport φ.contDiff (by simp)
  have hφD : ContDiff ℝ 1 (fderiv ℝ (φ : E d → ℝ)) :=
    (φ.contDiff.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).fderiv_right (by norm_num)
  obtain ⟨Cφ,hCφ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (φ.hasCompactSupport.fderiv ℝ) hφD one_ne_zero
  let H (j : ℕ) : ℝ := max (B.realization j).mesh.maxDiameter 0
  let V : ℝ := (Bφ : ℝ)*((N : ℝ)+1)
  let T : ℝ := ((d+1 : ℕ) : ℝ)*B.shape*(Cφ : ℝ)
  let D : ℝ := gradientBound d N B.shape Bφ Q
  let A : ℝ≥0∞ := ENNReal.ofReal (D^2)*starVolumeFactor d B.shape Q
  let μ (j : ℕ) : ℝ≥0∞ := volume (U∩exceptionalRegion (B.realization j).mesh)
  let bound (j : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((V*H j)^2)*volume K+
    ENNReal.ofReal ((T*H j)^2)*volume K+A*μ j
  have hH (j : ℕ) : 0≤H j := le_max_right _ _
  have hHlim : Tendsto H atTop (𝓝 0) := by
    simpa only [H,max_self] using fine.max
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hwindow : Tendsto (fun j => ((N : ℝ)+1)*H j) atTop (𝓝 0) := by
    simpa only [mul_zero] using hHlim.const_mul ((N : ℝ)+1)
  have hμlim : Tendsto μ atTop (𝓝 0) := bad U hOuter hOuterΩ
  have hAfin : A≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (starVolumeFactor_ne_top _ _ _)
  have hboundlim : Tendsto bound atTop (𝓝 0) := by
    have hv₀ : Tendsto (fun j => ENNReal.ofReal ((V*H j)^2)) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_pow (by decide : 2≠0),ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal ((hHlim.const_mul V).pow 2)
    have ht₀ : Tendsto (fun j => ENNReal.ofReal ((T*H j)^2)) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_pow (by decide : 2≠0),ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal ((hHlim.const_mul T).pow 2)
    have hv := ENNReal.Tendsto.mul_const (b:=volume K) hv₀ (Or.inr hK.measure_lt_top.ne)
    have ht := ENNReal.Tendsto.mul_const (b:=volume K) ht₀ (Or.inr hK.measure_lt_top.ne)
    have hm := ENNReal.Tendsto.const_mul (a := A) hμlim (Or.inr hAfin)
    simpa only [bound,zero_mul,mul_zero,zero_add] using! (hv.add ht).add hm
  have hεsq : (0 : ℝ≥0∞)<ENNReal.ofReal (ε^2) :=
    ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)
  filter_upwards [hclusters,hneighbors,hwindow.eventually (gt_mem_nhds (half_pos hδ)),
    hboundlim.eventually (gt_mem_nhds hεsq)] with j hcount hratio hsmall hbound
  have hdiam : ∀ i, diam ((B.realization j).mesh.T i).cell≤H j := fun i =>
    (cell_diameter_le_maximum (B.realization j).mesh i).trans (le_max_left _ _)
  have hsmallr : ((N : ℝ)+1)*H j≤r := hsmall.le
  have hbuffer : r+((N : ℝ)+1)*H j≤δ := by dsimp only [r]; linarith
  have hneighbor : ∀ i t, (((B.realization j).mesh.T i).cell∩U).Nonempty →
      VertexNeighbors (B.realization j).mesh i t →
      diam ((B.realization j).mesh.T t).cell≤Q*diam ((B.realization j).mesh.T i).cell :=
    fun i t hmeet hn => (hratio i t hmeet hn).2
  let g := assigned (B.realization j).mesh (φ : E d → ℝ)
  have hstar : ∀ (i : Fin (B.realization j).mesh.n) (v : Fin (d+1)),
      g (physicalVertex (B.realization j).mesh i v)≠0 → ((B.realization j).mesh.T i).cell⊆K :=
    fun i v hv => assigned_active_cell_subset (B.realization j).mesh (φ : E d → ℝ)
      (hH j) hsmallr hdiam U hφU hcount i v hv
  obtain ⟨u,hu,hDu⟩ := IntrinsicApproximation.exists_fullMappedPk_interpolant (B.realization j) g K hstar
    (assigned_flat_supported _ φ hKΩ hstar) k hk hK hKΩ
  refine ⟨u,?_⟩
  let Γ : ℝ≥0 := ⟨B.shape,B.shape_pos.le⟩
  have he := clustered_representative_energy_le hd (B.realization j) (φ : E d → ℝ)
    hBφ (φ.contDiff.differentiable (by simp)) hCφ
    (Γ := Γ) B.shape_pos (B.shapes j) S φ.hasCompactSupport.isCompact
    hr (hH j) hQ hbuffer hdiam hcount hneighbor hK hKΩ hφK hφU hstar
  have henergy : (∫⁻ x, ENNReal.ofReal (‖CompatibleNodal.interpolant (B.realization j).mesh g x-φ x‖^2))+
      (∫⁻ x, ENNReal.ofReal (‖gradient (CompatibleNodal.interpolant (B.realization j).mesh g) x-
        gradient (φ : E d → ℝ) x‖^2))≤bound j := by
    simpa only [bound,V,T,D,A,μ,K,U,Γ,g] using! he
  have hsquared : ENNReal.ofReal (‖H01_test Ω φ-(show H01 Ω from u.val)‖^2)<ENNReal.ofReal (ε^2) :=
    (H01_error_le_representative_energy φ (show H01 Ω from u.val)
      (CompatibleNodal.interpolant (B.realization j).mesh g) hu hDu).trans_lt
        (henergy.trans_lt hbound)
  have hreal : ‖H01_test Ω φ-(show H01 Ω from u.val)‖^2<ε^2 :=
    (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε)).mp hsquared
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hreal

end RitzPk.Completion.IntrinsicApproximation
