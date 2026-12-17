import RitzPk.Completion.Geometry.FixedChartTopology
import RitzPk.Completion.Geometry.TrueBoundaryLift
import RitzPk.Completion.Geometry.SurfaceLipCharts
import RitzMain.Geometry.BoundaryNormal

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.P18
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter InnerProductSpace
open scoped Topology NNReal Classical

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem regular_lipschitz (hq : 1 ≤ q)
    (hr : HasOneSidedRegularBoundary (Ω : Set (E d)) q) :
    HasOneSidedLipschitzBoundary (Ω : Set (E d)) := by
  apply Public.oneSided_lipschitz_of_C1
  intro z hz
  obtain ⟨G,hG⟩ := hr z hz
  exact ⟨G,hG.of_le (by exact_mod_cast hq)⟩

namespace GaugeLevel
variable {A : RoughGauge Ω} (B : GaugeLevel A)

theorem level_boundary {x : E d} (hx : x ∈ frontier (Ω : Set (E d))) : B.level x = 0 := by
  have hz := (A.edge x).mp hx
  obtain ⟨ha,_,hh⟩ := B.central (show |A.f x| ≤ A.c*B.T/8 by
    rw [hz,abs_zero]; exact div_nonneg (mul_pos A.c_pos B.time_pos).le (by norm_num))
  rw [hh,← (B.hit_base ha).2.mp hz,neg_zero]

theorem gradient_ne (hc : ContDiff ℝ 1 B.level) {x : E d}
    (hx : x ∈ frontier (Ω : Set (E d))) : gradient B.level x ≠ 0 := by
  let f := fun s => B.level (A.ray x s)
  have hz := (A.edge x).mp hx
  have he : f 0 = 0 := by unfold f; rw [A.ray_zero,B.level_boundary hx]
  have hline : HasDerivAt (A.ray x) (A.V x) 0 := by
    simpa only [RoughGauge.ray,one_smul] using!
      ((hasDerivAt_id' (0:ℝ)).smul_const (A.V x)).const_add x
  have hf : HasDerivAt f (fderiv ℝ B.level x (A.V x)) 0 := by
    have h := (hc.differentiable one_ne_zero (A.ray x 0)).hasFDerivAt.comp_hasDerivAt 0 hline
    rwa [A.ray_zero] at h
  have hd : deriv f 0 ≠ 0 := by
    apply Public.FixedFlowHeight.slope_ne_zero
      (div_pos (mul_pos (by norm_num : (0:ℝ) < 2) A.L_pos) A.c_pos) hf.differentiableAt he
    have hs : ∀ᶠ s : ℝ in 𝓝 0, |s| < B.T :=
      continuous_abs.continuousAt.eventually (Iio_mem_nhds (by rw [abs_zero]; exact B.time_pos))
    have hp : ∀ᶠ s : ℝ in 𝓝 0, |A.f (A.ray x s)| < A.c*B.T/8 :=
      (A.lip.continuous.comp (A.ray_continuous x)).abs.continuousAt.eventually
        (Iio_mem_nhds (by
          simp only [Function.comp_apply,A.ray_zero,hz,abs_zero]
          exact div_pos (mul_pos A.c_pos B.time_pos) (by norm_num)))
    have hx' : x ∈ B.active := by
      change |A.f x| < A.c*B.T
      rw [hz,abs_zero]; exact mul_pos A.c_pos B.time_pos
    filter_upwards [hs,hp] with s ht hy
    obtain ⟨ha,_,hh⟩ := B.central hy.le
    have hl := B.hit_gap hx' ht.le
    rw [← (B.hit_base hx').2.mp hz] at hl
    unfold f
    rw [hh,abs_neg,div_mul_eq_mul_div,le_div_iff₀ A.c_pos]
    linarith only [hl,B.hit_size ha]
  intro hzero
  apply hd
  rw [hf.deriv,← inner_gradient_left,hzero,inner_zero_left]

def direction (x : E d) := ‖gradient B.level x‖⁻¹ • gradient B.level x

theorem direction_spec (hc : ContDiff ℝ 1 B.level) :
    (∀ x ∈ frontier (Ω : Set (E d)), IsOutwardNormal Ω x (B.direction x)) ∧
    ContinuousOn B.direction (frontier (Ω : Set (E d))) := by
  have hg : Continuous (gradient B.level) :=
    (toDual ℝ (E d)).symm.continuous.comp (hc.continuous_fderiv one_ne_zero)
  constructor
  · intro x hx
    have hn := B.gradient_ne hc hx
    refine ⟨NormedSpace.norm_normalize hn,univ,B.level,‖gradient B.level x‖,
      isOpen_univ,mem_univ _,hc.contDiffOn,B.level_boundary hx,norm_pos_iff.mpr hn,
      fun y _ => B.level_sign y,?_⟩
    rw [direction,smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)]
  · exact (hg.continuousOn.norm.inv₀
      (fun _ hx => norm_ne_zero_iff.mpr (B.gradient_ne hc hx))).smul hg.continuousOn

/-- Enumerate the actual closed facets once. A volume chart of the
requested order is already a valid face extension. -/
theorem volume_presentation (hd : 2 ≤ d) (q : ℕ)
    (U : BoundaryRegularRealization Ω 1)
    (hne : (Ω : Set (E d)).Nonempty)
    (hlip : HasOneSidedLipschitzBoundary (Ω : Set (E d)))
    (hf : ∀ j, ContDiff ℝ q (U.mesh.T j).forward)
    (n : E d → E d)
    (hn : ∀ x ∈ frontier (Ω : Set (E d)), IsOutwardNormal Ω x (n x))
    (hc : ContinuousOn n (frontier (Ω : Set (E d)))) :
    ∃ P : BoundaryPresentation Ω q, P.realization = U ∧
      (∃ J : P.MixedJoins q, J.selected = ∅) ∧
      ∀ α : ℝ, (∀ j, TopDerivativeHolder q α (U.mesh.T j).forward (U.mesh.T j).refCell) →
        P.Holder α := by
  have hd' : 0 < d := by omega
  let N := U.mesh
  have hl : ∀ i, ∃ K : ℝ≥0, LipschitzOnWith K (N.T i).forward (N.T i).refCell := by
    intro i
    obtain ⟨hp,hh⟩ := U.chartBiLipschitz i
    exact ⟨⟨_,hp.le⟩,LipschitzOnWith.of_dist_le_mul (fun x hx y hy => (hh x hx y hy).2)⟩
  let I := {a : Fin N.n × Finset (Fin (d+1)) //
    a.2.card = d ∧ N.physicalFace a.1 a.2 ⊆ frontier (Ω : Set (E d))}
  have hcover : ∀ x ∈ frontier (Ω : Set (E d)), ∃ a : I, x ∈ N.physicalFace a.val.1 a.val.2 := by
    intro x hx
    obtain ⟨i,s,hs,ht,hx'⟩ := SurfaceChart.actual_boundary_facet hd hlip N U.boundaryFitted hl x hx
    exact ⟨⟨(i,s),hs,ht⟩,hx'⟩
  obtain ⟨z,hz⟩ := bounded_open_frontier_nonempty hd' Ω U.mesh.bounded hne
  obtain ⟨j,_⟩ := hcover z hz
  letI : Fintype I := Fintype.ofFinite I
  let e := (Fintype.equivFin I).symm
  let P : BoundaryPresentation Ω q :=
    { realization := U
      oneSided := hlip
      count := Fintype.card I
      count_pos := Fintype.card_pos_iff.mpr ⟨j⟩
      cell := fun i => (e i).val.1
      face := fun i => (e i).val.2
      facet := fun i => (e i).property.1
      cover := by
        ext x
        constructor
        · intro hx
          obtain ⟨i,hi⟩ := mem_iUnion.mp hx
          exact (e i).property.2 hi
        · intro hx
          obtain ⟨i,hi⟩ := hcover x hx
          refine mem_iUnion.mpr ⟨e.symm i,?_⟩
          simpa only [Equiv.apply_symm_apply] using hi
      extension := fun i =>
        { map := (N.T (e i).val.1).forward
          neighborhood := univ
          neighborhood_open := isOpen_univ
          contains := subset_univ _
          regular := (hf (e i).val.1).contDiffOn
          agrees := fun x _ => rfl } }
  refine ⟨P,rfl,?_,?_⟩
  · let J : P.MixedJoins q :=
      { selected := ∅
        closed := isClosed_empty
        original := ⟨∅,by simp,by simp⟩
        exact := by
          intro i s hs hem j
          refine ⟨0,Submodule.zero_mem _,?_⟩
          intro x hx
          exact (hem ⟨x,hx,rfl⟩).elim
        normal := n
        normalValid := fun x hx => hn x hx.1
        normalContinuous := hc.mono diff_subset }
    exact ⟨J,rfl⟩
  · intro α ha i
    obtain ⟨C,hC,hbound⟩ := ha (e i).val.1
    have hs := FixedChart.referenceFace_subset N (e i).val.1 (e i).val.2
    exact ⟨C,hC,fun x hx y hy => hbound x (hs hx) y (hs hy)⟩

include B in
theorem regular_presentation_with_volume (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (hr : HasOneSidedRegularBoundary (Ω : Set (E d)) q) :
    ∃ P : BoundaryPresentation Ω q, (∃ i, P.realization.mesh.WholeMapAffine i) ∧
      (∀ i, Nonempty (RegularCellExtension (P.realization.mesh.T i) q)) ∧
      (∃ J : P.MixedJoins q, J.selected = ∅) ∧
      ∀ α : ℝ, 0 < α → α ≤ 1 → HasIntrinsicHolderBoundary Ω q α → P.Holder α ∧
        ∀ i, TopDerivativeHolder q α (P.realization.mesh.T i).forward
          (P.realization.mesh.T i).refCell := by
  have hd' : 0 < d := by omega
  have hlip := regular_lipschitz (Ω := Ω) hq hr
  obtain ⟨R,hhost,hvolume,hcharts⟩ := B.exact_initialization hd' hq hΩ hne hr
  let U : BoundaryRegularRealization Ω 1 :=
    { toRegularRealization := R.toRegularRealization
      referenceDomain := R.referenceDomain
      referenceMesh := R.referenceMesh
      referenceCells := R.referenceCells
      sameReferenceCells := R.sameReferenceCells
      gluedMap := R.gluedMap
      gluedOnCell := R.gluedOnCell
      interiorImage := R.interiorImage
      regularOpen := R.regularOpen
      boundaryRegular := fun i s h =>
        { map := (R.boundaryRegular i s h).map
          neighborhood := (R.boundaryRegular i s h).neighborhood
          neighborhood_open := (R.boundaryRegular i s h).neighborhood_open
          contains := (R.boundaryRegular i s h).contains
          regular := (R.boundaryRegular i s h).regular.of_le (by exact_mod_cast hq)
          agrees := (R.boundaryRegular i s h).agrees } }
  choose a ha using hcharts
  have hf (j : Fin U.mesh.n) : ContDiff ℝ q (U.mesh.T j).forward := by
    change ContDiff ℝ q (R.mesh.T j).forward
    rw [ha j]
    exact B.extension_regular hq hr _
  obtain ⟨hn,hc⟩ := B.direction_spec ((B.level_regular hq hr).of_le (by exact_mod_cast hq))
  obtain ⟨P,hP,hJ,hH⟩ := volume_presentation hd q U hne hlip hf B.direction hn hc
  refine ⟨P,?_,?_,hJ,?_⟩
  · rw [hP]
    exact hhost
  · rw [hP]
    exact hvolume
  · intro α hp hb hreg
    suffices hvol : ∀ i, TopDerivativeHolder q α (U.mesh.T i).forward (U.mesh.T i).refCell from
      ⟨hH α hvol,by rw [hP]; exact hvol⟩
    intro j
    apply HolderGerm.on_compact hp (Host.chart_ref_compact (U.mesh.T j))
      (hf j).continuous_iteratedFDeriv'.continuousOn
    intro x _
    change HolderGerm α (iteratedFDeriv ℝ q (R.mesh.T j).forward) x
    rw [ha j]
    exact (B.extension_holder hq hp hb hreg _ x).2

include B in
theorem regular_presentation (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (hr : HasOneSidedRegularBoundary (Ω : Set (E d)) q) :
    ∃ P : BoundaryPresentation Ω q, (∃ i, P.realization.mesh.WholeMapAffine i) ∧
      (∀ i, Nonempty (RegularCellExtension (P.realization.mesh.T i) q)) ∧
      (∃ J : P.MixedJoins q, J.selected = ∅) ∧
      ∀ α : ℝ, 0 < α → α ≤ 1 → HasIntrinsicHolderBoundary Ω q α → P.Holder α := by
  obtain ⟨P,hhost,hvol,hJ,hh⟩ := B.regular_presentation_with_volume hd hq hΩ hne hr
  exact ⟨P,hhost,hvol,hJ,fun α ha hb hh' => (hh α ha hb hh').1⟩

end GaugeLevel

theorem all_exponents_presentation (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (hreg : HasIntrinsicBelowOneBoundary Ω q) :
    ∃ P : BoundaryPresentation Ω q, P.RateClassR := by
  have hr : HasOneSidedRegularBoundary (Ω : Set (E d)) q := by
    intro z hz
    obtain ⟨G,hG,_⟩ := hreg (1/2) (by norm_num) (by norm_num) z hz
    exact ⟨G,hG⟩
  obtain ⟨A⟩ := roughGauge_exists (by omega : 0 < d) hΩ hne (regular_lipschitz (Ω := Ω) hq hr)
  obtain ⟨B⟩ := A.level_exists
  obtain ⟨P,_,_,hj,hh⟩ := B.regular_presentation hd hq hΩ hne hr
  exact ⟨P,fun α ha hb => hh α ha hb.le (hreg α ha hb),hj⟩

end RitzPk.Completion.Geometry.P18
