import RitzPk.IntrinsicClusterDensity
import RitzPk.IntrinsicBallDensity

/-!
# Two independent alternatives for intrinsic all-later Ritz convergence
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.IntrinsicApproximation
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation Set Metric MeasureTheory Filter
open Public CompatibleNodal Geometry.ExceptionalClusters
open scoped Classical BigOperators NNReal ENNReal Distributions Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- No vertex alignment, compatibility of the exceptional charts,
or uniform distortion bound. The hosts need not have controlled size. -/
theorem M13_intrinsic_balls (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (B : Sequence Ω) (hne : (Ω : Set (E d)).Nonempty)
    (fine : CatalogueFine B) (balls : ShrinkingExceptionalBalls B) :
    AllLaterDensity B k ∧ CatalogueRitzConverges B k hd ∧ Nonempty (EventualAffineHosts B) := by
  have h := allLaterDensity_of_shrinkingBalls (by omega) B k hk fine balls
  exact ⟨h,catalogueRitzConverges_of_density B k hd h,
    eventualAffineHosts_of_shrinkingBalls (by omega) B hne fine balls⟩

/-- The physical face property forces interior vertex incidence.
The cardinality bound is on each entire component touching the compact
set. There is no upper bound on the number of such components. -/
theorem M13_intrinsic_clusters (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (B : Sequence Ω) (hne : (Ω : Set (E d)).Nonempty)
    (fine : CatalogueFine B) (neighbors : LocalNeighborComparability B)
    (bad : VanishingBadVolume B)
    (clusters : BoundedExceptionalClusters B) :
    AllLaterDensity B k ∧ CatalogueRitzConverges B k hd ∧ Nonempty (EventualAffineHosts B) := by
  have h := allLaterDensity_of_boundedClusters (by omega) B k hk fine neighbors bad clusters
  exact ⟨h,catalogueRitzConverges_of_density B k hd h,
    eventualAffineHosts_of_badVolume B hne fine bad⟩

/-- Direct conversion from the intrinsic partition in the G17 interface.
The two criteria are alternatives. The same physical meshes work for
all degrees in the approximation and convergence assertions. -/
theorem M13_intrinsic (hd : 2 ≤ d) (P : ℕ → IntrinsicPartition Ω)
    (hf : ∀ j, (P j).mesh.FaceToFace) (κ : ℝ) (hκ : 0 < κ)
    (hs : ∀ j, (P j).mesh.ShapeBound κ) (hne : (Ω : Set (E d)).Nonempty)
    (fine : Tendsto (fun j => (P j).mesh.maxDiameter) atTop (𝓝 0)) :
    let B : Sequence Ω := ⟨fun j => fromPartition hd (P j) (hf j),κ,hκ,hs⟩
    (ShrinkingExceptionalBalls B ∨
      (LocalNeighborComparability B ∧ VanishingBadVolume B ∧ BoundedExceptionalClusters B)) →
    Nonempty (EventualAffineHosts B) ∧ ∀ k : ℕ, 1 ≤ k →
    (∀ u : H01 Ω, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        ∃ v : ((P j).mesh.pkStage k).V, ‖u - (show H01 Ω from v.val)‖ < ε) ∧
    ∀ u : H01 Ω, Tendsto (fun j =>
      ‖u - (show H01 Ω from ((P j).mesh.pkStage k).ritz hd u)‖) atTop (𝓝 0) := by
  intro B h
  have H (k) (hk : 1 ≤ k) : AllLaterDensity B k ∧ CatalogueRitzConverges B k hd ∧
      Nonempty (EventualAffineHosts B) := by
    rcases h with he|⟨hQ,hV,hN⟩
    · exact M13_intrinsic_balls hd k hk B hne fine he
    · exact M13_intrinsic_clusters hd k hk B hne fine hQ hV hN
  exact ⟨(H 1 le_rfl).2.2,fun k hk => ⟨(H k hk).1,(H k hk).2.1⟩⟩

end RitzPk.Completion.IntrinsicApproximation
