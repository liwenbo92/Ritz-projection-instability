import RitzPk.MirandaV5Area
import RitzPk.Completion.Geometry.HostCompactTransport
import RitzPk.Interface.BoundaryH01
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace RitzPk.PlanarV5.Regular
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory Metric InnerProductSpace
open scoped Classical Topology Distributions ContDiff ENNReal
local notation "V" => E 2
local notation "B" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => RitzPk.directional
local notation "lap" => RitzPk.polynomialLaplacian
variable {Ω : TopologicalSpace.Opens V} {f g : V → ℝ} {x : V}

namespace Polygon
variable {ι : Type} (P : Polygon Ω ι) {h : ℝ}
local notation "K" => closure (Ω : Set V)

variable {F : V → V}
local notation "e₀" => B (0 : Fin 2)
local notation "e₁" => B (1 : Fin 2)
local notation "μ" => volume.restrict (Ω : Set V)

include P in
theorem inside_convex : Convex ℝ (Ω : Set V) := by
  intro x hx y hy a b ha hb hab
  apply (P.inside _).mpr
  intro i
  change 0 < P.gap i _
  rw [P.gap_affine i hab]
  have h1 : 0 < P.gap i x := (P.inside _).mp hx i
  have h2 : 0 < P.gap i y := (P.inside _).mp hy i
  rcases ha.eq_or_lt with e|e
  · rw [← e,zero_mul,zero_add]; exact mul_pos (by linarith) h2
  exact add_pos_of_pos_of_nonneg (mul_pos e h1) (mul_nonneg hb h2.le)

variable [Nonempty ι]
include P in
theorem nonempty : (Ω : Set V).Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact closure_nonempty_iff.mp ⟨_,P.side i⟩

include P in
theorem inside_eq : interior K = (Ω : Set V) := by
  have hi : (interior (Ω : Set V)).Nonempty := by rw [Ω.isOpen.interior_eq]; exact P.nonempty
  exact (P.inside_convex.interior_closure_eq_interior_of_nonempty_interior hi).trans Ω.isOpen.interior_eq

include P in
theorem lift (hf : ContDiff ℝ ∞ f) (ht : ZeroTrace Ω f) :
    ∃ u : H01 Ω, H01_value Ω u =ᵐ[μ] f ∧ H01_gradient Ω u =ᵐ[μ] gradient f := by
  obtain ⟨L,hL⟩ := hf.contDiffOn.exists_lipschitzOnWith (by simp) P.convex P.compact
  have hz : EqOn f 0 (frontier K) := by
    rw [frontier,closure_closure,P.inside_eq]
    exact fun y hy => ht y hy.1 hy.2
  let g := (closure (Ω : Set V)).indicator f
  have hl : LipschitzWith L g := Completion.Geometry.Host.closed_indicator_lipschitz isClosed_closure hL hz
  have hsub : tsupport g ⊆ K :=
    closure_minimal (fun y hy => by by_contra hn; exact hy (indicator_of_notMem hn f)) isClosed_closure
  have hc : HasCompactSupport g := P.compact.of_isClosed_subset isClosed_closure hsub
  have he (x : V) (hx : x ∈ Ω) : g =ᶠ[𝓝 x] f := by
    filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
    exact indicator_of_mem (subset_closure hy) f
  have ha : ∀ᵐ x ∂volume, ∃ p : V → ℝ, ContDiff ℝ 1 p ∧ g =ᶠ[𝓝 x] p := by
    filter_upwards [show ∀ᵐ x ∂volume, x ∉ frontier K from
      ae_iff.mpr (by simpa using P.convex.addHaar_frontier volume)] with y hy
    by_cases ho : y ∈ Ω
    · exact ⟨f,hf.of_le (by simp),he y ho⟩
    refine ⟨0,contDiff_const,?_⟩
    rw [frontier,closure_closure,P.inside_eq] at hy
    have hn : y ∉ K := fun h => hy ⟨h,ho⟩
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with z hz'
    exact indicator_of_notMem hz' _
  obtain ⟨z,hz'⟩ := P.nonempty
  have hu := BoundaryH01.compactLipschitzGraph_mem_interior_H01 hl hc _ P.compact P.convex z
    (by rwa [P.inside_eq]) hsub ha
  have heq : (⟨interior K,isOpen_interior⟩ : TopologicalSpace.Opens V) = Ω :=
    SetLike.coe_injective P.inside_eq
  rw [heq] at hu
  let u : H01 Ω := ⟨compactLipschitzGraph hl hc,hu⟩
  have hv : H01_value Ω u =ᵐ[volume] g := MemLp.coeFn_toLp (hl.continuous.memLp_of_hasCompactSupport hc)
  have hv' : H01_value Ω u =ᵐ[μ] f := by
    filter_upwards [ae_restrict_of_ae hv,ae_restrict_mem Ω.isOpen.measurableSet] with x hx hy
    exact hx.trans (he x hy).eq_of_nhds
  exact ⟨u,hv',weakGradient_eq_smoothGradient_ae_on u.val (H01_hasWeakGradientL2 Ω u.property)
    Ω.isOpen f (hf.of_le (by simp)) hv'⟩

end Polygon

end RitzPk.PlanarV5.Regular
