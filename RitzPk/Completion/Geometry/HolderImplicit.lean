import RitzPk.Completion.Geometry.ScalarImplicit
import RitzPk.Completion.Geometry.HolderJet
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Hölder control for the actual scalar implicit graph

Use the C¹ inverse theorem once. Evaluate the two differentiated zero
identities on the same base vector and subtract them. The difference of
the two graph tangents is vertical. Thus the denominator in the estimate
is just a positive local lower bound for the scalar vertical derivative.
No choice of a family of inverse operators is needed.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev Filter Set Metric
open scoped Topology NNReal

variable {d : ℕ} {α : ℝ} {F : E d × ℝ → ℝ} {x : E d} {t : ℝ}

/-- The derivative lower bound holds on an ambient neighborhood. -/
theorem implicit_vertical_bound (hF : ContDiffAt ℝ 1 F (x,t))
    (hder : deriv (fun s => F (x,s)) t ≠ 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ w in 𝓝 (x,t),
      DifferentiableAt ℝ F w ∧ b ≤ ‖fderiv ℝ F w (0,1)‖ := by
  have hline : HasDerivAt (fun s : ℝ => (x,s)) ((0,1) : E d × ℝ) t :=
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) x t).hasDerivAt
  have hlineF : HasDerivAt (fun s => F (x,s)) (fderiv ℝ F (x,t) (0,1)) t :=
    (hF.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hline
  have hp : 0 < ‖fderiv ℝ F (x,t) (0,1)‖ := by
    rw [← hlineF.deriv]
    exact norm_pos_iff.mpr hder
  obtain ⟨b,hb,hsmall⟩ := exists_between hp
  have hreg : ∀ᶠ w in 𝓝 (x,t), ContDiffAt ℝ 1 F w := hF.eventually (fun heq => ENat.one_ne_top (WithTop.coe_injective heq))
  obtain ⟨U,hU,ho,hx⟩ := _root_.mem_nhds_iff.mp hreg
  have hUreg : ContDiffOn ℝ 1 F U := fun w hw =>
    (show ContDiffAt ℝ 1 F w from hU hw).contDiffWithinAt
  have hc : ContinuousOn (fun w => ‖fderiv ℝ F w (0,1)‖) U :=
    ((hUreg.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply continuousOn_const).norm
  have hnear : ∀ᶠ w in 𝓝 (x,t), b < ‖fderiv ℝ F w (0,1)‖ :=
    (hc.continuousAt (ho.mem_nhds hx)).eventually (Ioi_mem_nhds hsmall)
  refine ⟨b,hb,?_⟩
  filter_upwards [hreg,hnear] with w hw hbw
  exact ⟨hw.differentiableAt one_ne_zero,hbw.le⟩

theorem implicit_tangent_zero {g : E d → ℝ} {y : E d}
    (hF : DifferentiableAt ℝ F (y,g y)) (hg : DifferentiableAt ℝ g y)
    (he : ∀ᶠ z in 𝓝 y, F (z,g z) = 0) (v : E d) :
    (fderiv ℝ F (y,g y)) (v,fderiv ℝ g y v) = 0 := by
  let p : E d → E d × ℝ := fun z => (z,g z)
  have hp : HasFDerivAt p ((ContinuousLinearMap.id ℝ (E d)).prod (fderiv ℝ g y)) y :=
    (hasFDerivAt_id y).prodMk hg.hasFDerivAt
  have hcomp := hF.hasFDerivAt.comp y hp
  have hzero : HasFDerivAt (F ∘ p) (0 : E d →L[ℝ] ℝ) y :=
    (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq he
  exact congrArg (fun D : E d →L[ℝ] ℝ => D v) (hcomp.unique hzero)

/-- Compare two kernels written as scalar graphs. Only the first
vertical coefficient and the second tangent bound are needed. -/
private theorem implicit_tangent_difference
    {A B : E d × ℝ →L[ℝ] ℝ} {L M : E d →L[ℝ] ℝ}
    {b K : ℝ} (hb : 0 < b) (hA : b ≤ ‖A (0,1)‖)
    (hM : ‖M‖ ≤ K) (hK : 1 ≤ K)
    (hu : ∀ v, A (v,L v) = 0) (hw : ∀ v, B (v,M v) = 0) :
    ‖L-M‖ ≤ ‖B-A‖ * K / b := by
  have hK₀ := zero_le_one.trans hK
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (mul_nonneg (norm_nonneg _) hK₀) hb.le)
  intro v
  have hvec : (L-M) v • ((0,1) : E d × ℝ) = (v,L v) - (v,M v) := by
    apply Prod.ext <;> simp
  have hdiff : (L-M) v * A (0,1) = (B-A) (v,M v) := by
    rw [← smul_eq_mul,← map_smul,hvec,map_sub,hu,ContinuousLinearMap.sub_apply,hw]
  have hnorm : ‖((v,M v) : E d × ℝ)‖ ≤ K * ‖v‖ := by
    rw [Prod.norm_def]
    exact max_le (le_mul_of_one_le_left (norm_nonneg v) hK)
      ((M.le_opNorm v).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg v)))
  rw [div_mul_eq_mul_div,le_div_iff₀ hb]
  calc
    ‖(L-M) v‖ * b ≤ ‖(L-M) v‖ * ‖A (0,1)‖ :=
      mul_le_mul_of_nonneg_left hA (norm_nonneg _)
    _ = ‖(B-A) (v,M v)‖ := by rw [← norm_mul,hdiff]
    _ ≤ ‖B-A‖ * ‖((v,M v) : E d × ℝ)‖ := (B-A).le_opNorm _
    _ ≤ ‖B-A‖ * (K * ‖v‖) := mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
    _ = ‖B-A‖ * K * ‖v‖ := (mul_assoc _ _ _).symm

/-- The derivative of any given C¹ local scalar root inherits the full
exponent of the ambient derivative. The constants are local to the root. -/
theorem implicit_graph_holderJet (hα : 0 < α) (hF : HolderJet α F (x,t))
    (hder : deriv (fun s => F (x,s)) t ≠ 0)
    {g : E d → ℝ} (hg : ContDiffAt ℝ 1 g x) (hgt : g x = t)
    (he : ∀ᶠ y in 𝓝 x, F (y,g y) = 0) : HolderJet α g x := by
  obtain ⟨b,hb,hB⟩ := implicit_vertical_bound hF.1 hder
  let p := fun y => (y,g y)
  have hp : ContDiffAt ℝ 1 p x := contDiffAt_id.prodMk hg
  have hpx : p x = (x,t) := Prod.ext rfl hgt
  have hA : HolderGerm α (fderiv ℝ F) (p x) := by
    rw [hpx]
    exact hF.2
  obtain ⟨C,hC,U,hU,hpair⟩ := hA.comp_C1 hp hα
  have hb' : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F (p y) ∧
      b ≤ ‖fderiv ℝ F (p y) (0,1)‖ := by
    rw [← hpx] at hB
    exact hp.continuousAt.eventually hB
  obtain ⟨L,V,hV,hL⟩ := hg.exists_lipschitzOnWith
  let K := max 1 (L:ℝ)
  have hK : 1 ≤ K := le_max_left _ _
  have hLK : (L:ℝ) ≤ K := le_max_right _ _
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 g y :=
    hg.eventually (fun heq => ENat.one_ne_top (WithTop.coe_injective heq))
  have hV' : ∀ᶠ y in 𝓝 x, y ∈ interior V :=
    isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hV)
  have hz : ∀ᶠ y in 𝓝 x, y ∈ interior {z | F (z,g z) = 0} :=
    isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr he)
  let S := {y | y ∈ U ∧ b ≤ ‖fderiv ℝ F (p y) (0,1)‖ ∧
    ‖fderiv ℝ g y‖ ≤ K ∧ ∀ v, fderiv ℝ F (p y) (v,fderiv ℝ g y v) = 0}
  have hS : S ∈ 𝓝 x := by
    filter_upwards [hU,hb',hd,hV',hz] with y hy hby hgy hv hyz
    refine ⟨hy,hby.2,?_,?_⟩
    · exact (norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp hv) hL).trans hLK
    · exact implicit_tangent_zero (F := F) (g := g) (y := y) hby.1
        (hgy.differentiableAt one_ne_zero) (mem_interior_iff_mem_nhds.mp hyz)
  refine ⟨hg,C * K / b,div_nonneg (mul_nonneg hC hK₀) hb.le,S,hS,?_⟩
  intro y hy z hz'
  obtain ⟨hyU,hyb,_,hyD⟩ := hy
  obtain ⟨hzU,_,hzK,hzD⟩ := hz'
  have hdiff : ‖fderiv ℝ F (p z) - fderiv ℝ F (p y)‖ ≤ C * dist y z ^ α := by
    rw [dist_comm y z]
    exact hpair z hzU y hyU
  refine (implicit_tangent_difference hb hyb hzK hK hyD hzD).trans ?_
  calc
    ‖fderiv ℝ F (p z) - fderiv ℝ F (p y)‖ * K / b ≤ C * dist y z ^ α * K / b :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdiff hK₀) hb.le
    _ = C * K / b * dist y z ^ α := by ring

/-- Recover a Hölder derivative for the very function returned by the
C¹ graph theorem, preserving the nearby-zero implication verbatim. -/
theorem holder_scalar_implicit {d : ℕ} {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (F : E d × ℝ → ℝ) (x : E d) (t : ℝ) (hF : HolderJet α F (x,t))
    (h0 : F (x,t) = 0) (hder : deriv (fun s => F (x,s)) t ≠ 0) :
    ∃ g : E d → ℝ, HolderJet α g x ∧
      ∀ᶠ w : E d × ℝ in 𝓝 (x,t), F w = 0 → g w.1 = w.2 := by
  obtain ⟨g,hg,hgt,he,hu⟩ := scalar_implicit_graph F x t hF.1 h0 hder
  exact ⟨g,implicit_graph_holderJet hα hF hder hg hgt he,hu⟩

end RitzPk.Completion.Geometry
