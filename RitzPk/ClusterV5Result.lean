import RitzPk.ClusterV5Assemble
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

def ClusterResult (B : IntrinsicApproximation.Sequence Ω) (k : ℕ) (hd : 2 ≤ d)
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
      MeshRitzConverges (fun j => (R j).mesh) (fun _ _ => k) hd

theorem cluster_windows (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (B : IntrinsicApproximation.Sequence Ω) (hne : (Ω : Set (E d)).Nonempty) (fine : IntrinsicApproximation.CatalogueFine B)
    (neighbors : IntrinsicApproximation.LocalNeighborComparability B)
    (bad : IntrinsicApproximation.VanishingBadVolume B)
    (clusters : IntrinsicApproximation.BoundedExceptionalClusters B) (hell : 0 < ell) :
    ∃ C : StructuralConstants d Ω, ∀ Λ ν a q : ℝ, 0 < Λ → 1 < ν → 0 < a → q < ν →
      Windows (clusterSupply B fine) ell a q → ClusterResult B k hd C ell Λ ν := by
  obtain ⟨S⟩ := enclosedSeedExists d k hd hk
  obtain ⟨P,x,r,hr,hx,hrow⟩ := clean_row hd k hk S B.shape B.shape_pos Ω hne ell
  obtain ⟨N,hn⟩ := eventually_atTop.mp (clean_hosts (by omega) B fine neighbors bad hr hx)
  have happ := IntrinsicApproximation.allLaterDensity_of_boundedClusters
    (by omega) B k hk fine neighbors bad clusters
  refine ⟨P.C,?_⟩
  intro Λ ν a q hΛ hν ha hq hw
  obtain ⟨W⟩ := exists_clock hd (clusterSupply B fine) ell Λ (1+ν-q) P.a a q P.τ P.β
    hell hΛ (by linarith) P.ha ha P.hτ P.hβ hw N
  choose i hi using fun j => hn (W.index j) (W.ready j)
  choose Q hQ hs using fun j => hrow _ (B.realization (W.index j)).faceToFace
    (B.shapes (W.index j)) (i j) (hi j) j
  obtain ⟨F,hF,he,hg⟩ := assemble_rows hd hell B fine hΛ hν W Q
  have hnew : MeshApproximation (fun j => (Q j).R.mesh) (fun _ _ => k) := by
    intro u ε hε
    filter_upwards [W.cofinal.eventually (happ u ε hε)] with j hj
    obtain ⟨v,hv⟩ := hj
    exact ⟨⟨v.val,(Q j).R.fullSpace_le k v.property⟩,hv⟩
  refine ⟨F,W.index,W.cofinal,fun j => (Q j).R,hF,fun j => (Q j).affine,
    fun j => ?_,hg,hnew,meshRitzConverges_of_approximation _ _ hd hnew⟩
  rw [he j,hQ j]
  exact hs j

end RitzPk.AffineInterior
