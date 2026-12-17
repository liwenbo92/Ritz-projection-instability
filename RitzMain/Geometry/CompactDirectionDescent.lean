import RitzMain.Geometry.UniformDescent
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-!
Compact control of all bounded strictly inward physical directions.

The direction set is constructed from the actual scalar derivative, compactness
of the base set, and a closed bound in the supplied physical norm. Uniform descent is then
applied in the point/direction product space. No inward-cone or tubular
realization theorem is an ordinary hypothesis.
-/

set_option autoImplicit false
open Set Metric Filter Topology

namespace RitzMain.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- One positive step size works for every bounded direction with a fixed strict
negative derivative margin at every point of a compact zero set. The norm is
the actual norm of the physical direction in E. -/
theorem exists_uniform_bounded_direction_descent_time
    {F : E → ℝ} {U S : Set E}
    (hU : IsOpen U) (hS : IsCompact S) (hSU : S ⊆ U)
    (hF : ContDiffOn ℝ 1 F U) (hzero : ∀ x ∈ S, F x = 0)
    {a B : ℝ} (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, ∀ v : E, ‖v‖ ≤ B →
      (fderiv ℝ F x) v ≤ -a → ∀ t : ℝ, 0 < t → t ≤ δ →
        x + t • v ∈ U ∧ F (x + t • v) < 0 := by
  let base : Set (E × E) := S ×ˢ closedBall (0 : E) B
  let evalD : E × E → ℝ := fun p => (fderiv ℝ F p.1) p.2
  let K : Set (E × E) := base ∩ evalD ⁻¹' Iic (-a)
  have hbase : IsCompact base := hS.prod (isCompact_closedBall (0 : E) B)
  have hDF : ContinuousOn (fderiv ℝ F) U :=
    hF.continuousOn_fderiv_of_isOpen hU le_rfl
  have heval : ContinuousOn evalD base := by
    exact (hDF.comp continuous_fst.continuousOn (fun _ hp => hSU hp.1)).clm_apply
      continuous_snd.continuousOn
  have hKclosed : IsClosed K :=
    heval.preimage_isClosed_of_isClosed (hS.isClosed.prod isClosed_closedBall) isClosed_Iic
  have hK : IsCompact K := hbase.of_isClosed_subset hKclosed inter_subset_left
  let G : E × E → ℝ := fun p => F p.1
  let W : E × E → E × E := fun p => (p.2, 0)
  have hKU : K ⊆ U ×ˢ (univ : Set E) := by
    intro p hp
    exact ⟨hSU hp.1.1, mem_univ _⟩
  have hG : ContDiffOn ℝ 1 G (U ×ˢ (univ : Set E)) :=
    hF.comp contDiffOn_fst (fun _ hp => hp.1)
  have hW : ContinuousOn W K :=
    (continuous_snd.prodMk continuous_const).continuousOn
  have hGzero : ∀ p ∈ K, G p = 0 := by
    intro p hp
    exact hzero p.1 hp.1.1
  have hGderiv (p : E × E) (hp : p.1 ∈ U) :
      fderiv ℝ G p = (fderiv ℝ F p.1).comp (ContinuousLinearMap.fst ℝ E E) := by
    have hdiff : DifferentiableAt ℝ F p.1 :=
      (hF.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
    simpa only [G, Function.comp_def] using!
      (hdiff.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).fderiv
  have hGneg : ∀ p ∈ K, (fderiv ℝ G p) (W p) < 0 := by
    intro p hp
    rw [hGderiv p (hSU hp.1.1)]
    change (fderiv ℝ F p.1) p.2 < 0
    have hmargin : (fderiv ℝ F p.1) p.2 ≤ -a := hp.2
    linarith
  obtain ⟨δ, hδ, hdescent⟩ := exists_uniform_descent_time
    (F := G) (V := W) (U := U ×ˢ (univ : Set E)) (S := K)
    (hU.prod isOpen_univ) hK hKU hG hW hGzero hGneg
  refine ⟨δ, hδ, ?_⟩
  intro x hx v hv hmargin t ht htδ
  have hp : (x, v) ∈ K := by
    refine ⟨⟨hx, ?_⟩, hmargin⟩
    simpa only [mem_closedBall, dist_zero_right] using hv
  have hres := hdescent (x, v) hp t ht htδ
  exact ⟨hres.1.1, hres.2⟩

end RitzMain.Geometry
