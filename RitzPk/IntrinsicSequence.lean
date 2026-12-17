import RitzPk.IntrinsicData

/-!
# All-later approximation and Ritz convergence in a noncompatible sequence
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.IntrinsicApproximation
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation Set Metric MeasureTheory Filter
open Public CompatibleNodal Geometry.ExceptionalClusters
open scoped Classical BigOperators NNReal ENNReal Distributions Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def CatalogueFine (B : Sequence Ω) : Prop :=
  Tendsto (fun j => (B.realization j).mesh.maxDiameter) atTop (𝓝 0)

def AllLaterDensity (B : Sequence Ω) (k : ℕ) : Prop :=
  ∀ u : H01 Ω, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
    ∃ v : ((B.realization j).mesh.pkStage k).V, ‖u-(show H01 Ω from v.val)‖ < ε

/-- The physical finite-gradient solve uses the original full space at
each j. No coordinate change is used to identify isotropic Ritz maps. -/
def CatalogueRitzConverges (B : Sequence Ω) (k : ℕ) (hd : 2 ≤ d) : Prop :=
  ∀ u : H01 Ω, Tendsto (fun j =>
    ‖u-(show H01 Ω from ((B.realization j).mesh.pkStage k).ritz hd u)‖) atTop (𝓝 0)

theorem catalogueRitzConverges_of_density (B : Sequence Ω)
    (k : ℕ) (hd : 2 ≤ d) (h : AllLaterDensity B k) : CatalogueRitzConverges B k hd := by
  obtain ⟨K,hK,hbound⟩ := exists_H01_gradient_norm_equivalence hd Ω
    (B.realization 0).mesh.bounded
  intro u
  have hg : Tendsto (fun j => ‖H01_gradient Ω
      (u-(show H01 Ω from ((B.realization j).mesh.pkStage k).ritz hd u))‖) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.2
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (h u ε hε)
    refine ⟨N,?_⟩
    intro j hj
    obtain ⟨v,hv⟩ := hN j hj
    have hb := @finiteTrialRitz_best_approximation d Ω ((B.realization j).mesh.pkStage k).V
      ((B.realization j).mesh.pkStage k).finite hd (B.realization j).mesh.bounded u v
    have he := hb.trans_lt ((Geometry.gradient_le_graph_norm Ω (u-(show H01 Ω from v.val))).trans_lt hv)
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)] using! he
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun j => (hbound (u-(show H01 Ω from ((B.realization j).mesh.pkStage k).ritz hd u))).2)
  simpa only [mul_zero] using hg.const_mul K

def VanishingBadVolume (B : Sequence Ω) : Prop :=
  ∀ K : Set (E d), IsCompact K → K ⊆ (Ω : Set (E d)) →
    Tendsto (fun j => volume (K ∩ exceptionalRegion (B.realization j).mesh))
      atTop (𝓝 0)

def ShrinkingExceptionalBalls (B : Sequence Ω) : Prop :=
  ∀ K : Set (E d), IsCompact K → K ⊆ (Ω : Set (E d)) →
    ∃ N : ℕ, ∃ radius : ℕ → ℝ,
      (∀ j, 0 < radius j) ∧ Tendsto radius atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, ∃ center : Fin N → E d,
        ∀ i ∈ exceptionalCells (B.realization j).mesh,
          (((B.realization j).mesh.T i).cell ∩ K).Nonempty →
          ∃ a, ((B.realization j).mesh.T i).cell ⊆ closedBall (center a) (radius j)

def LocalNeighborComparability (B : Sequence Ω) : Prop :=
  ∀ K : Set (E d), IsCompact K → K ⊆ (Ω : Set (E d)) →
    ∃ Q : ℝ, 1 ≤ Q ∧ ∀ᶠ j in atTop,
      ∀ i t, (((B.realization j).mesh.T i).cell ∩ K).Nonempty →
      VertexNeighbors (B.realization j).mesh i t →
      Metric.diam ((B.realization j).mesh.T i).cell/Q ≤
        Metric.diam ((B.realization j).mesh.T t).cell ∧
      Metric.diam ((B.realization j).mesh.T t).cell ≤
        Q*Metric.diam ((B.realization j).mesh.T i).cell

/-- Count the ENTIRE connected nonaffine vertex component, not merely
its intersection with K. Arbitrarily many distinct components are legal. -/
def BoundedExceptionalClusters (B : Sequence Ω) : Prop :=
  ∀ K : Set (E d), IsCompact K → K ⊆ (Ω : Set (E d)) →
    ∃ N : ℕ, ∀ᶠ j in atTop,
      ∀ a : {i : Fin (B.realization j).mesh.n // ¬ (B.realization j).mesh.WholeMapAffine i},
        (((B.realization j).mesh.T a.val).cell ∩ K).Nonempty →
          (exceptionalCluster (B.realization j).mesh a).card ≤ N

structure EventualAffineHosts (B : Sequence Ω) where
  core : Set (E d)
  compact : IsCompact core
  inside : core ⊆ (Ω : Set (E d))
  start : ℕ
  host : ∀ j, start ≤ j → Fin (B.realization j).mesh.n
  affine : ∀ j hj, (B.realization j).mesh.WholeMapAffine (host j hj)
  localized : ∀ j hj, ((B.realization j).mesh.T (host j hj)).cell ⊆ core

theorem eventualAffineHosts_of_badVolume (B : Sequence Ω)
    (hne : (Ω : Set (E d)).Nonempty) (fine : CatalogueFine B)
    (bad : VanishingBadVolume B) : Nonempty (EventualAffineHosts B) := by
  classical
  obtain ⟨c, hc⟩ := hne
  obtain ⟨R, hR, hclosed⟩ := nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hc)
  let K : Set (E d) := closedBall c R
  let U : Set (E d) := ball c (R/2)
  have hK : IsCompact K := isCompact_closedBall c R
  have hUK : U ⊆ K := by
    intro x hx
    change dist x c ≤ R
    have hx' : dist x c < R/2 := hx
    linarith
  have hUpos : 0 < volume U :=
    isOpen_ball.measure_pos volume ⟨c, mem_ball_self (half_pos hR)⟩
  have hsmall : ∀ᶠ j in atTop,
      volume (K ∩ exceptionalRegion (B.realization j).mesh) < volume U :=
    (bad K hK hclosed).eventually (Iio_mem_nhds hUpos)
  have hdiam : ∀ᶠ j in atTop, (B.realization j).mesh.maxDiameter < R/2 :=
    fine.eventually (Iio_mem_nhds (half_pos hR))
  have hhost : ∀ᶠ j in atTop, ∃ i : Fin (B.realization j).mesh.n,
      (B.realization j).mesh.WholeMapAffine i ∧
        ((B.realization j).mesh.T i).cell ⊆ K := by
    filter_upwards [hsmall, hdiam] with j hj hH
    let M := (B.realization j).mesh
    have hnot : ¬ U ⊆ exceptionalRegion M := by
      intro hcover
      have hmeasure : volume U ≤ volume (K ∩ exceptionalRegion M) :=
        measure_mono (fun x hx => ⟨hUK hx, hcover hx⟩)
      exact (not_lt_of_ge hmeasure) hj
    obtain ⟨x, hx, hxgood⟩ := Set.not_subset.mp hnot
    have hxclosure : x ∈ closure (Ω : Set (E d)) := subset_closure (hclosed (hUK hx))
    rw [M.cover] at hxclosure
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hxclosure
    have haffine : M.WholeMapAffine i := by
      by_contra hbad
      apply hxgood
      apply mem_iUnion₂.mpr
      refine ⟨i, ?_, hxi⟩
      simp only [exceptionalCells, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hbad
    refine ⟨i, haffine, ?_⟩
    intro y hy
    have hyx := dist_le_diam_of_mem (M.T i).compactCell.isBounded hy hxi
    have hcell := cell_diameter_le_actual_maximum M i
    have hxc : dist x c < R/2 := hx
    change dist y c ≤ R
    have htriangle := dist_triangle y x c
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp hhost
  exact ⟨{
    core := K, compact := hK, inside := hclosed, start := N
    host := fun j hj => Classical.choose (hN j hj)
    affine := fun j hj => (Classical.choose_spec (hN j hj)).1
    localized := fun j hj => (Classical.choose_spec (hN j hj)).2 }⟩

theorem vanishingBadVolume_of_shrinkingBalls (hd : 0 < d)
    (B : Sequence Ω) (balls : ShrinkingExceptionalBalls B) :
    VanishingBadVolume B := by
  intro K hK hKΩ
  obtain ⟨N,radius,hpositive,hradius,hcover⟩ := balls K hK hKΩ
  have hbound : ∀ᶠ j in atTop,
      volume (K ∩ exceptionalRegion (B.realization j).mesh) ≤
        (N : ℝ≥0∞)*(ENNReal.ofReal (2*radius j))^d := by
    filter_upwards [hcover] with j hj
    obtain ⟨center,hcenter⟩ := hj
    have hsub : K ∩ exceptionalRegion (B.realization j).mesh ⊆
        ⋃ a : Fin N, closedBall (center a) (radius j) := by
      rintro x ⟨hxK,hx⟩
      obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hx
      have hmeet : (((B.realization j).mesh.T i).cell ∩ K).Nonempty := ⟨x,hxi,hxK⟩
      obtain ⟨a,ha⟩ := hcenter i hi hmeet
      exact mem_iUnion.mpr ⟨a,ha hxi⟩
    calc
      _ ≤ volume (⋃ a : Fin N, closedBall (center a) (radius j)) := measure_mono hsub
      _ ≤ ∑ a : Fin N, volume (closedBall (center a) (radius j)) := by
        simpa only [tsum_fintype] using measure_iUnion_le (fun a : Fin N => closedBall (center a) (radius j))
      _ ≤ ∑ _a : Fin N, (ENNReal.ofReal (2*radius j))^d :=
        Finset.sum_le_sum (fun a _ => volume_closedBall_le_box (center a) (hpositive j).le)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hsmall : Tendsto (fun j => (N : ℝ≥0∞)*(ENNReal.ofReal (2*radius j))^d)
      atTop (𝓝 0) := by
    have h₁ : Tendsto (fun j => ENNReal.ofReal (2*radius j)) atTop (𝓝 0) := by
      simpa only [mul_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (hradius.const_mul 2)
    have h₂ := ENNReal.Tendsto.pow (n := d) h₁
    have h₃ := ENNReal.Tendsto.const_mul (a := (N : ℝ≥0∞)) h₂ (Or.inr (by simp))
    simpa only [zero_pow (Nat.ne_of_gt hd),mul_zero] using h₃
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall
    (Eventually.of_forall (fun _ => bot_le)) hbound

theorem eventualAffineHosts_of_shrinkingBalls (hd : 0 < d)
    (B : Sequence Ω) (hne : (Ω : Set (E d)).Nonempty)
    (fine : CatalogueFine B) (balls : ShrinkingExceptionalBalls B) :
    Nonempty (EventualAffineHosts B) :=
  eventualAffineHosts_of_badVolume B hne fine (vanishingBadVolume_of_shrinkingBalls hd B balls)

end RitzPk.Completion.IntrinsicApproximation
