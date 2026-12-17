import RitzPk.Completion.Geometry.CompactExtension
import RitzPk.Completion.Geometry.GaugeLevel
import RitzPk.Completion.Geometry.ScalarImplicit
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# C² extensions of the lift on a compact cell

Freeze the base point in the ray parameter. Differentiating the lower
increment bound gives the transversality needed by the scalar graph
theorem. Its uniqueness is used only in the relative filter of the cell.
Glue the scalar times before applying the ambient smooth vector field.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.P18.GaugeLevel
open RitzMain.Analysis.Sobolev Set Filter
open scoped Topology NNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {A : RoughGauge Ω} (B : GaugeLevel A)

private theorem lift_band {x : E d} (hx : |B.g x| ≤ A.c * B.T / 4) :
    |A.f x| ≤ A.r := by
  obtain ⟨hl,hu⟩ := B.offset x
  obtain ⟨hm,hp⟩ := abs_le.mp hx
  apply abs_le.mpr
  constructor <;> linarith only [hl,hu,hm,hp,B.short,B.travel,B.allowance,
    mul_pos A.c_pos B.time_pos]

/-- The scalar derivative with the target frozen is positive throughout
the closed active band. The spare time in the cylinder handles its ends. -/
theorem lift_time_deriv_lower {x : E d} (hx : |B.g x| ≤ A.c * B.T / 4)
    {s : ℝ} (hs : |s| ≤ B.T / 2) (q : ℝ) :
    A.c ≤ deriv (fun t => B.g (A.ray x t) - q) s := by
  have hline : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun t : ℝ => (x,t)) :=
    contDiff_const.prodMk contDiff_id
  have hR : ContDiff ℝ (↑(⊤ : ℕ∞)) (A.ray x) := A.ray_smooth.comp hline
  have hC : ContDiff ℝ 1 (fun t => B.g (A.ray x t) - q) :=
    ((B.smooth.comp hR).sub contDiff_const).of_le (by simp)
  have hd := (hC.contDiffAt (x := s)).differentiableAt one_ne_zero
  change deriv (fun t => B.g (A.ray x t) - q) s ∈ Ici A.c
  apply isClosed_Ici.mem_of_tendsto hd.hasDerivAt.tendsto_slope_zero_right
  have hpos : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  have hsmall : ∀ᶠ u : ℝ in 𝓝[>] 0, u < B.T :=
    (show ∀ᶠ u : ℝ in 𝓝 0, u < B.T from Iio_mem_nhds B.time_pos).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [hpos,hsmall] with u hu hu'
  change A.c ≤ u⁻¹ * ((B.g (A.ray x (s+u)) - q) - (B.g (A.ray x s) - q))
  rw [← div_eq_inv_mul,le_div_iff₀ hu,sub_sub_sub_cancel_right]
  have hs' : |s| ≤ 2*B.T := by linarith only [hs,B.time_pos]
  have hsu : |s+u| ≤ 2*B.T := by
    refine (abs_add_le s u).trans ?_
    rw [abs_of_pos hu]
    linarith only [hs,hu',B.time_pos]
  have h := B.rise_g (B.lift_band hx) hs' hsu (le_add_of_nonneg_right hu.le)
  rwa [add_sub_cancel_left] at h

/-- A target germ is needed only on the active part of the compact
set. Off the band the zero time is already an ambient smooth germ. -/
theorem lift_time_extension {K : Set (E d)} (hK : IsCompact K)
    {q τ : E d → ℝ}
    (hq : ∀ y ∈ K, |B.g y| ≤ A.c * B.T / 4 → ContDiffAt ℝ 2 q y)
    (hτ : ContinuousOn τ K) (ht : ∀ y ∈ K, |τ y| ≤ B.T / 2)
    (hfix : ∀ y ∈ K, A.c * B.T / 4 < |B.g y| → τ y = 0)
    (he : ∀ y ∈ K, B.g (A.ray y (τ y)) = q y) :
    ∃ u : E d → ℝ, ∃ U : Set (E d), IsOpen U ∧ K ⊆ U ∧
      ContDiffOn ℝ 2 u U ∧ EqOn u τ K := by
  refine compact_scalar_extension_of_finite_order (n := 2) (ENat.ofNat_ne_top 2) hK τ ?_
  intro x hx
  by_cases hband : |B.g x| ≤ A.c * B.T / 4
  · let F : E d × ℝ → ℝ := fun w => B.g (A.ray w.1 w.2) - q w.1
    have hR : ContDiff ℝ 2 (fun w : E d × ℝ => B.g (A.ray w.1 w.2)) :=
      (B.smooth.comp A.ray_smooth).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have hfst : ContDiffAt ℝ 2 (fun w : E d × ℝ => w.1) (x,τ x) := contDiff_fst.contDiffAt
    have hF : ContDiffAt ℝ 2 F (x,τ x) :=
      hR.contDiffAt.sub ((hq x hx hband).comp (x,τ x) hfst)
    have hz : F (x,τ x) = 0 := sub_eq_zero.mpr (he x hx)
    have hd : deriv (fun t => F (x,t)) (τ x) ≠ 0 :=
      (A.c_pos.trans_le (B.lift_time_deriv_lower hband (ht x hx) (q x))).ne'
    obtain ⟨u,hu,_,_,huniq⟩ := scalar_implicit_graph_of_order (n := 2)
      (by norm_num) F x (τ x) hF hz hd
    have hid : Tendsto (fun y : E d => y) (𝓝[K] x) (𝓝 x) := continuousWithinAt_id
    have hgraph : Tendsto (fun y => (y,τ y)) (𝓝[K] x) (𝓝 (x,τ x)) :=
      hid.prodMk_nhds (hτ x hx)
    refine ⟨u,hu,?_⟩
    filter_upwards [self_mem_nhdsWithin,hgraph.eventually huniq] with y hy hy'
    exact hy' (sub_eq_zero.mpr (he y hy))
  · have hnear : ∀ᶠ y in 𝓝 x, A.c * B.T / 4 < |B.g y| :=
      B.smooth.continuous.abs.continuousAt.eventually (Ioi_mem_nhds (lt_of_not_ge hband))
    refine ⟨fun _ => 0,contDiffAt_const,?_⟩
    filter_upwards [self_mem_nhdsWithin,hnear.filter_mono nhdsWithin_le_nhds] with y hy hy'
    exact (hfix y hy hy').symm

/-- A scalar model that is C² at the relevant points suffices.
The equation for the time involves the actual function p on K. -/
theorem lift_extension_of_germs {K : Set (E d)} (hK : IsCompact K)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) {p pK τ : E d → ℝ}
    (hpK : ∀ y ∈ K, ContDiffAt ℝ 2 pK y) (hp : EqOn pK p K)
    (hτ : ContinuousOn τ K) (ht : ∀ y ∈ K, |τ y| ≤ B.T / 2)
    (hfix : ∀ y ∈ K, A.c * B.T / 4 < |B.g y| → τ y = 0)
    (he : ∀ y ∈ K, B.g (A.ray y (τ y)) = B.g y + χ (B.g y) * (p y - B.g y)) :
    ∃ X : E d → E d, ∃ U : Set (E d), IsOpen U ∧ K ⊆ U ∧
      ContDiffOn ℝ 2 X U ∧ EqOn X (fun y => A.ray y (τ y)) K := by
  let q : E d → ℝ := fun y => B.g y + χ (B.g y) * (pK y - B.g y)
  have h₂ : (2 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) :=
    WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  have hg : ContDiff ℝ 2 B.g := B.smooth.of_le h₂
  have hq : ∀ y ∈ K, |B.g y| ≤ A.c * B.T / 4 → ContDiffAt ℝ 2 q y := by
    intro y hy _
    exact hg.contDiffAt.add ((hχ.comp hg).contDiffAt.mul ((hpK y hy).sub hg.contDiffAt))
  have heq : ∀ y ∈ K, B.g (A.ray y (τ y)) = q y := by
    intro y hy
    unfold q
    rw [hp hy,he y hy]
  obtain ⟨u,U,hU,hKU,hu,huτ⟩ := B.lift_time_extension hK hq hτ ht hfix heq
  refine ⟨fun y => A.ray y (u y),U,hU,hKU,?_,?_⟩
  · exact contDiff_id.contDiffOn.add (hu.smul (A.smooth.of_le h₂).contDiffOn)
  · intro y hy
    exact congrArg (A.ray y) (huτ hy)

/-- In particular an affine or smooth model on the ambient space
provides a C² extension of the lift on an open neighborhood of K. -/
theorem lift_extension_on {K : Set (E d)} (hK : IsCompact K)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) {p pK τ : E d → ℝ}
    (hpK : ContDiff ℝ 2 pK) (hp : EqOn pK p K)
    (hτ : ContinuousOn τ K) (ht : ∀ y ∈ K, |τ y| ≤ B.T / 2)
    (hfix : ∀ y ∈ K, A.c * B.T / 4 < |B.g y| → τ y = 0)
    (he : ∀ y ∈ K, B.g (A.ray y (τ y)) = B.g y + χ (B.g y) * (p y - B.g y)) :
    ∃ X : E d → E d, ∃ U : Set (E d), IsOpen U ∧ K ⊆ U ∧
      ContDiffOn ℝ 2 X U ∧ EqOn X (fun y => A.ray y (τ y)) K :=
  B.lift_extension_of_germs hK hχ (fun _ _ => hpK.contDiffAt) hp hτ ht hfix he

end RitzPk.Completion.Geometry.P18.GaugeLevel
