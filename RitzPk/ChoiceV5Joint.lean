import RitzPk.ChoiceV5Unit
import RitzPk.IntrinsicBankBuild
import RitzPk.IntrinsicWindows
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace RitzPk.AffineInterior
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Set MeasureTheory Filter Metric Completion Completion.Public Completion.AvailableScales
open Completion.IntrinsicApproximation
open scoped Classical ENNReal Distributions Topology
variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {κ ell : ℝ}

def JointClusters (B : IntrinsicApproximation.Sequence Ω) (k : ℕ) (hd : 2 ≤ d)
    (C : StructuralConstants d Ω) (ell Λ ν : ℝ) : Prop :=
  ∃ F : IntrinsicStrongFamily Ω hd .nonnegative C ell Λ ν,
    ∃ idx : ℕ → ℕ, Tendsto idx atTop atTop ∧
    ∃ R : ∀ j, IntrinsicOneHostReplacement (B.realization (idx j)).mesh,
      (∀ j, F.stage j = IntrinsicStage.ofMesh (R j).mesh (fun _ => k)) ∧
      (∀ j, (B.realization (idx j)).mesh.WholeMapAffine (R j).host) ∧
      (∀ j, tsupport (F.source j : E d → ℝ) ⊆
        ((B.realization (idx j)).mesh.T (R j).host).cell) ∧
      (∀ j, Λ*((B.realization (idx j)).mesh.maxDiameter)^ν ≤ (R j).mesh.minDiameter) ∧
      MeshApproximation (fun j => (R j).mesh) (fun _ _ => k) ∧
      MeshRitzConverges (fun j => (R j).mesh) (fun _ _ => k) hd ∧
      (3 ≤ d → Selection.FixedOnMeshes hd k (fun j => (R j).mesh) C ell)

theorem appendix_E2 (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (B : IntrinsicApproximation.Sequence Ω) (hne : (Ω : Set (E d)).Nonempty) (fine : IntrinsicApproximation.CatalogueFine B)
    (neighbors : IntrinsicApproximation.LocalNeighborComparability B)
    (bad : IntrinsicApproximation.VanishingBadVolume B)
    (clusters : IntrinsicApproximation.BoundedExceptionalClusters B) (hell : 0 < ell) :
    ∃ C : StructuralConstants d Ω, ∀ Λ ν a q : ℝ, 0 < Λ → 1 < ν → 0 < a → q < ν →
      Windows (clusterSupply B fine) ell a q → JointClusters B k hd C ell Λ ν := by
  obtain ⟨C,hC⟩ := cluster_windows hd k hk B hne fine neighbors bad clusters hell
  refine ⟨C,?_⟩
  intro Λ ν a q hΛ hν ha hq hw
  obtain ⟨F,idx,ht,R,he,hb,hs,hg,hm,hr⟩ := hC Λ ν a q hΛ hν ha hq hw
  exact ⟨F,idx,ht,R,he,hb,hs,hg,hm,hr,fun hd3 => Selection.unit hd3 F _ he⟩

end RitzPk.AffineInterior
