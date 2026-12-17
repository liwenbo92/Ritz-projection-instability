import RitzPk.Completion.Core.Domains
import RitzPk.Completion.Core.CompactClearance

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter Metric
open scoped Topology

structure LocalStrength where
  (signal growth shape energy : ℝ)
  signal_pos : 0 < signal
  growth_gt_one : 1 < growth
  shape_pos : 0 < shape
  energy_nonneg : 0 ≤ energy

def LocalStrength.onSupport {d : ℕ} (L : LocalStrength)
    (Ω : TopologicalSpace.Opens (E d)) (K : Set (E d))
    (hc : IsCompact K) (hi : K ⊆ (Ω : Set (E d))) : StructuralConstants d Ω where
  support := K
  compact := hc
  inside := hi
  signal := L.signal
  growth := L.growth
  shape := L.shape
  sourceEnergy := L.energy
  signal_pos := L.signal_pos
  growth_gt_one := L.growth_gt_one
  shape_pos := L.shape_pos
  sourceEnergy_nonneg := L.energy_nonneg

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

structure InnerExtras (k : ℕ) (hd : 2 ≤ d) (C : StructuralConstants d Ω)
    (ell Λ ν : ℝ) (F : StrongFamily Ω k hd .nonnegative C ell Λ ν) : Prop where
  affine : F.Affine
  compactStage : ∀ J, IsCompact (closure ((F.stage J).trial.D : Set (E d)))
  strictInner : ∀ J, closure ((F.stage J).trial.D : Set (E d)) ⊆ (Ω : Set (E d))
  domainNested : F.DomainNested
  exhausts : ∀ K : Set (E d), IsCompact K → K ⊆ (Ω : Set (E d)) →
    ∀ᶠ J in atTop, K ⊆ ((F.stage J).trial.D : Set (E d))
  approximation : F.H01Approximation
  gradientConvergence : F.GradientConverges

structure BoundedInnerExtras (k : ℕ) (hd : 2 ≤ d) (C : StructuralConstants d Ω)
    (ell Λ ν : ℝ) (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
    extends InnerExtras k hd C ell Λ ν F where
  boundaryConstant : ℝ
  boundaryConstant_pos : 0 < boundaryConstant
  deep : ∀ J, 1 ≤ J → deepInterior (Ω : Set (E d))
    (boundaryConstant * (F.stage J).maximum) ⊆ (F.stage J).trial.D
  oneSidedBoundary : ∀ J, 1 ≤ J → ∀ x ∈ frontier ((F.stage J).trial.D : Set (E d)),
    infDist x (frontier (Ω : Set (E d))) ≤ boundaryConstant * (F.stage J).maximum
  twoSidedQualitative : Tendsto (fun J => hausdorffDist
    (frontier ((F.stage J).trial.D : Set (E d))) (frontier (Ω : Set (E d)))) atTop (𝓝 0)
  H01Convergence : F.H01Converges

end RitzPk.Completion.Public
