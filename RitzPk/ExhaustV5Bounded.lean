import RitzPk.Completion.Public.InnerDomains
import RitzPk.Completion.Public.DomainRefinements
import RitzPk.ChartLimit
import RitzPk.PreservedHost

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter Metric
open scoped Topology
variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {hd : 2 ≤ d} {C : StructuralConstants d Ω} {ell Λ ν : ℝ}
  {F : StrongFamily Ω k hd .nonnegative C ell Λ ν}

def StrictStages (F : StrongFamily Ω k hd .nonnegative C ell Λ ν) : Prop :=
  ∀ j, closure ((F.stage j).trial.D : Set (E d)) ⊆ ((F.stage (j+1)).trial.D : Set (E d))

def BoundedLimit (F : StrongFamily Ω k hd .nonnegative C ell Λ ν) : Prop :=
  F.H01Converges ∧ Tendsto (fun j => hausdorffDist
    (frontier ((F.stage j).trial.D : Set (E d))) (frontier (Ω : Set (E d)))) atTop (𝓝 0)

theorem boundedLimit (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (X : InnerExtras k hd C ell Λ ν F) : BoundedLimit F := by
  refine ⟨Geometry.H01Converges_of_gradientConverges F hΩ X.gradientConvergence,?_⟩
  have hf := bounded_open_frontier_nonempty (by omega) Ω hΩ hne
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨δ,hδ,hsmall⟩ := thicknessGauge_small hΩ hf ε hε
  obtain ⟨x,hx⟩ := hne
  have hp := interior_clearance_pos hf hx
  let t := min (δ/2) (infDist x (frontier (Ω : Set (E d)))/2)
  have ht : 0 < t := lt_min (half_pos hδ) (half_pos hp)
  have hcore : (deepInterior (Ω : Set (E d)) t).Nonempty :=
    ⟨x,hx,(min_le_right _ _).trans_lt (half_lt_self hp)⟩
  let K := closure (Ω : Set (E d)) ∩
    {z | t ≤ infDist z (frontier (Ω : Set (E d)))}
  have hc : IsCompact K := hΩ.isCompact_closure.inter_right
    (isClosed_le continuous_const (continuous_infDist_pt _))
  have hi : K ⊆ (Ω : Set (E d)) := by
    intro z hz
    by_contra hh
    have hn : z ∈ frontier (Ω : Set (E d)) :=
      ⟨hz.1,fun h => hh (interior_subset h)⟩
    exact (isClosed_frontier.notMem_iff_infDist_pos hf).mpr (ht.trans_le hz.2) hn
  obtain ⟨n,hn⟩ := eventually_atTop.mp (X.exhausts K hc hi)
  refine ⟨n,?_⟩
  intro j hj
  have hh : deepInterior (Ω : Set (E d)) t ⊆ ((F.stage j).trial.D : Set (E d)) :=
    fun _ hy => hn j hj ⟨subset_closure hy.1,hy.2.le⟩
  have he := (Geometry.hausdorffDist_le_thicknessGauge_of_deepCore hΩ hf
    (X.strictInner j) hh hcore).trans_lt (hsmall t ((min_le_left _ _).trans_lt (half_lt_self hδ)))
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg hausdorffDist_nonneg] using he

end RitzPk.Completion.Public
