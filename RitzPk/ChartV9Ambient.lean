import RitzPk.ChartV9Fix
import RitzPk.Completion.Public.OneSidedRealization
import RitzPk.Completion.Public.QualitativeR64TransportPath
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.ChartsV09
open RitzMain.Analysis.Sobolev Set Filter Metric
open RitzPk.Completion.Geometry
open scoped Topology NNReal

theorem lipschitz {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} (hd : 2 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (hLip : HasOneSidedLipschitzBoundary (Ω : Set (E d))) :
    Nonempty (Ambient Ω) := by
  obtain ⟨P,⟨Q⟩⟩ := flow_with_hierarchy hd hΩ hne hLip
  obtain ⟨z,hz⟩ := P.coreNonempty
  obtain ⟨r₀,hr₀,hball⟩ := Metric.mem_nhds_iff.mp (P.core.isOpen.mem_nhds hz)
  let r := r₀/2
  have hr : 0 < r := half_pos hr₀
  have hc₀ : ball z (2*r) ⊆ closure (P.core : Set (E d)) := by
    rw [show 2*r = r₀ by unfold r; ring]
    exact hball.trans subset_closure
  have hp : 0 < d := by omega
  obtain ⟨B,δ,hδ,hfit⟩ := P.fitted_prisms hd Q
  obtain ⟨C,ε,hC,hε,hext⟩ :=
    SecantAmbient.exists_uniform hp B.error B.error_nonneg B.lip
  obtain ⟨K,hK⟩ := Q.uniform_shifted_lipschitz hd (P.proxySmooth 2)
    P.height P.heightLipschitz
  letI : NeZero d := ⟨hp.ne'⟩
  let L := max P.heightLip K
  obtain ⟨M,hM,hvertical⟩ := QualitativeFlow.FibreMove.descend P hp L
  have hcost : Tendsto (fun n => C * heightScale n + r⁻¹*(C * (heightScale n)^2)) atTop (𝓝 0) := by
    simpa using (heightScale_tendsto_zero.const_mul C).add
      (((heightScale_tendsto_zero.pow 2).const_mul C).const_mul r⁻¹)
  have hb := P.heightLipschitz.continuousOn
  have hlim : Tendsto (fun m => 2 * Q.interpolationError P.height m) atTop (𝓝 0) := by
    simpa only [mul_zero] using (Q.interpolationError_tendsto_zero P.height hb).const_mul (2:ℝ)
  obtain ⟨m,hcostm,hs,hc⟩ := ((hcost.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and ((heightScale_tendsto_zero.eventually
    (Iio_mem_nhds (lt_min hδ hε))).and
    (hlim.eventually (Iio_mem_nhds (lt_min hδ (half_pos P.lower_pos)))))).exists
  let a := Q.interpolationError P.height m
  let u := fun x => Q.nodal m P.height x - a
  have ha : 0 ≤ a := Q.interpolationError_nonneg P.height m
  have hm : heightScale m ≤ min δ ε := (show heightScale m < min δ ε from hs).le
  have hsmall : 2*a ≤ min δ (P.lower/2) := (show 2*a < min δ (P.lower/2) from hc).le
  have hgap (x : E d) (hx : x ∈ frontier (P.proxy : Set (E d))) :
      0 ≤ P.height x - u x ∧ P.height x - u x ≤ 2*a := by
    have h : |P.height x - Q.nodal m P.height x| ≤ a :=
      Q.interpolationError_controls P.proxyBounded P.height hb m x hx
    unfold u
    constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]
  obtain ⟨T⟩ := hfit m a (hm.trans (min_le_left _ _))
    (fun x hx => ⟨(hgap x hx).1,(hgap x hx).2.trans (hsmall.trans (min_le_left _ _))⟩)
  have hu : P.TubeHeight u L := by
    refine ⟨(hK m a).weaken (le_max_right _ _),?_⟩
    intro p hp'
    constructor <;> linarith [(P.heightRange p hp').1,(P.heightRange p hp').2,
      (hgap p hp').1,(hgap p hp').2,hsmall.trans (min_le_right _ _)]
  have hh : P.TubeHeight P.height L := by
    refine ⟨P.heightLipschitz.weaken (le_max_left _ _),fun p hp' =>
      ⟨(half_le_self P.lower_pos.le).trans (P.heightRange p hp').1,(P.heightRange p hp').2⟩⟩
  obtain ⟨V,hV,_,hf,hi⟩ := hvertical _ _ (2*a) (by positivity)
    (hsmall.trans (min_le_right _ _)) hh hu hgap
  obtain ⟨X⟩ := hext (heightScale m) (heightScale_pos m).le
    (hm.trans (min_le_right _ _)) (T.U : Set (E d)) T.Y T.displacement T.residual
  have hVU : V '' (Ω : Set (E d)) = (T.U : Set (E d)) := by
    rw [P.domain_eq]
    exact hV.image.trans T.subgraph.symm
  have hXD : X.map '' (T.U : Set (E d)) = (T.D : Set (E d)) :=
    (X.image_eq Subset.rfl).trans T.secants
  have hU : ball z (2*r) ⊆ (T.U : Set (E d)) := by
    rw [T.subgraph]
    exact hc₀.trans subset_union_left
  obtain ⟨Z,hZ,hfix,hk,hj⟩ := fix_ball hr hU X.map _ _
    (le_of_lt hcostm) X.residual X.displacement
  let W := V.trans Z
  have hW : W '' (Ω : Set (E d)) = (T.D : Set (E d)) := by
    rw [← hXD,← hZ,← hVU,Set.image_image]
    rfl
  have hf' : LipschitzWith (Real.toNNReal M) V :=
    LipschitzWith.of_dist_le_mul (by rw [Real.coe_toNNReal _ hM.le]; exact hf)
  have hi' : LipschitzWith (Real.toNNReal M) V.symm :=
    LipschitzWith.of_dist_le_mul (by rw [Real.coe_toNNReal _ hM.le]; exact hi)
  have hfix' : EqOn W id (ball z r) := by
    intro x hx
    change Z (V x) = x
    rw [hV.fixed _ (P.coreInside (hc₀ (ball_subset_ball (by linarith) hx)))]
    exact hfix hx
  have ho : ball z r ⊆ (Ω : Set (E d)) := by
    rw [P.domain_eq]
    exact (ball_subset_ball (by linarith : r ≤ 2*r)).trans (hc₀.trans subset_union_left)
  refine ⟨⟨T.D,T.mesh,W.symm,_,_,hi'.comp hj,hk.comp hf',?_,z,r,hr,?_,ho,?_⟩⟩
  · rw [← hW,Set.image_image]
    simp
  · intro x hx
    rw [← hW]
    exact ⟨x,ho hx,hfix' hx⟩
  · intro x hx
    exact W.symm_apply_eq.mpr (hfix' hx).symm

end RitzPk.Completion.Public.ChartsV09
