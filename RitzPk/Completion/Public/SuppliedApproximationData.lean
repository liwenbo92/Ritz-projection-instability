import RitzPk.Completion.Public.SuppliedScheduleInterface

/-!
# Supplied approximation hypotheses and actual exceptional cells

These are the literal M13/M14 data, factored from their producers.  None
of the geometric hypotheses includes density, a Ritz-output lower bound,
or a host-existence conclusion.  Weighted costs use extended nonnegative
integrals so infinite distortion is retained.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter MeasureTheory Metric
open scoped Topology ENNReal BigOperators

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def CatalogueFine (B : MappedCatalogue Ω) : Prop :=
  Tendsto (fun j => (B.realization j).mesh.maxDiameter) atTop (𝓝 0)

def AllLaterDensity (B : MappedCatalogue Ω) (k : ℕ) : Prop :=
  ∀ u : H01 Ω, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
    ∃ v : ((B.realization j).mesh.pkStage k).V, ‖u-(show H01 Ω from v.val)‖ < ε

/-- The physical finite-gradient solve uses the original full space at
each j. No coordinate change is used to identify isotropic Ritz maps. -/
def CatalogueRitzConverges (B : MappedCatalogue Ω) (k : ℕ) (hd : 2 ≤ d) : Prop :=
  ∀ u : H01 Ω, Tendsto (fun j =>
    ‖u-(show H01 Ω from ((B.realization j).mesh.pkStage k).ritz hd u)‖) atTop (𝓝 0)

theorem catalogueRitzConverges_of_density (B : MappedCatalogue Ω)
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

def exceptionalCells {D : TopologicalSpace.Opens (E d)} (M : MappedMesh D) :
    Finset (Fin M.n) := by
  classical
  exact Finset.univ.filter (fun i => ¬ M.WholeMapAffine i)

def exceptionalRegion {D : TopologicalSpace.Opens (E d)} (M : MappedMesh D) : Set (E d) :=
  ⋃ i ∈ exceptionalCells M, (M.T i).cell

def VanishingBadVolume (B : MappedCatalogue Ω) : Prop :=
  ∀ K : Set (E d), IsCompact K → K ⊆ (Ω : Set (E d)) →
    Tendsto (fun j => volume (K ∩ exceptionalRegion (B.realization j).mesh))
      atTop (𝓝 0)

def LocalMetricControl (B : MappedCatalogue Ω) : Prop :=
  ∀ K : Set (E d), IsCompact K → K ⊆ (Ω : Set (E d)) →
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ j in atTop,
      ∀ i, (((B.realization j).mesh.T i).cell ∩ K).Nonempty →
      ∀ x ∈ ((B.realization j).mesh.T i).refCell,
      ∀ y ∈ ((B.realization j).mesh.T i).refCell,
        (Metric.diam ((B.realization j).mesh.T i).cell/L)*dist x y ≤
          dist (((B.realization j).mesh.T i).forward x) (((B.realization j).mesh.T i).forward y) ∧
        dist (((B.realization j).mesh.T i).forward x) (((B.realization j).mesh.T i).forward y) ≤
          L*Metric.diam ((B.realization j).mesh.T i).cell*dist x y

/-- Nonnegative extended integrals retain infinite distortion costs;
a nonintegrable Bochner integral must not be mistaken for zero. -/
def weightedBadVolume (B : MappedCatalogue Ω) (j : ℕ) (K : Set (E d)) : ℝ≥0∞ :=
  ∑ i ∈ exceptionalCells (B.realization j).mesh,
    ∫⁻ x in K ∩ ((B.realization j).mesh.T i).cell,
      ENNReal.ofReal (1+(Metric.diam ((B.realization j).mesh.T i).cell)^2 *
        ‖fderiv ℝ ((B.realization j).mesh.T i).inverse x‖^2)

def VanishingWeightedBadVolume (B : MappedCatalogue Ω) : Prop :=
  ∀ K : Set (E d), IsCompact K → K ⊆ (Ω : Set (E d)) →
    Tendsto (fun j => weightedBadVolume B j K) atTop (𝓝 0)

/-- Uniform reference shape/scale is the standard-reference convention.
It does not bound distortion of any exceptional physical map. -/
def UniformReferenceGeometry (B : MappedCatalogue Ω) : Prop :=
  ∃ r R : ℝ, 0 < r ∧ 0 < R ∧ ∀ j i,
    r ≤ physicalInradius ((B.realization j).mesh.T i).refCell ∧
      Metric.diam ((B.realization j).mesh.T i).refCell ≤ R

def ShrinkingExceptionalBalls (B : MappedCatalogue Ω) : Prop :=
  ∀ K : Set (E d), IsCompact K → K ⊆ (Ω : Set (E d)) →
    ∃ N : ℕ, ∃ radius : ℕ → ℝ,
      (∀ j, 0 < radius j) ∧ Tendsto radius atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, ∃ center : Fin N → E d,
        ∀ i ∈ exceptionalCells (B.realization j).mesh,
          (((B.realization j).mesh.T i).cell ∩ K).Nonempty →
          ∃ a, ((B.realization j).mesh.T i).cell ⊆ closedBall (center a) (radius j)

def VertexNeighbors {D : TopologicalSpace.Opens (E d)} (M : MappedMesh D)
    (i j : Fin M.n) : Prop :=
  ∃ a b : Fin (d+1), (M.T i).forward (M.vertices i a) =
    (M.T j).forward (M.vertices j b)

def LocalNeighborComparability (B : MappedCatalogue Ω) : Prop :=
  ∀ K : Set (E d), IsCompact K → K ⊆ (Ω : Set (E d)) →
    ∃ Q : ℝ, 1 ≤ Q ∧ ∀ᶠ j in atTop,
      ∀ i t, (((B.realization j).mesh.T i).cell ∩ K).Nonempty →
      VertexNeighbors (B.realization j).mesh i t →
      Metric.diam ((B.realization j).mesh.T i).cell/Q ≤
        Metric.diam ((B.realization j).mesh.T t).cell ∧
      Metric.diam ((B.realization j).mesh.T t).cell ≤
        Q*Metric.diam ((B.realization j).mesh.T i).cell

def exceptionalCluster {D : TopologicalSpace.Opens (E d)} (M : MappedMesh D)
    (a : {i : Fin M.n // ¬ M.WholeMapAffine i}) :
    Finset {i : Fin M.n // ¬ M.WholeMapAffine i} := by
  classical
  exact Finset.univ.filter (fun b => Relation.ReflTransGen
    (fun u v : {i : Fin M.n // ¬ M.WholeMapAffine i} => VertexNeighbors M u.val v.val) a b)

/-- Count the ENTIRE connected nonaffine vertex component, not merely
its intersection with K. Arbitrarily many distinct components are legal. -/
def BoundedExceptionalClusters (B : MappedCatalogue Ω) : Prop :=
  ∀ K : Set (E d), IsCompact K → K ⊆ (Ω : Set (E d)) →
    ∃ N : ℕ, ∀ᶠ j in atTop,
      ∀ a : {i : Fin (B.realization j).mesh.n // ¬ (B.realization j).mesh.WholeMapAffine i},
        (((B.realization j).mesh.T a.val).cell ∩ K).Nonempty →
          (exceptionalCluster (B.realization j).mesh a).card ≤ N

structure EventualAffineHosts (B : MappedCatalogue Ω) where
  core : Set (E d)
  compact : IsCompact core
  inside : core ⊆ (Ω : Set (E d))
  start : ℕ
  host : ∀ j, start ≤ j → Fin (B.realization j).mesh.n
  affine : ∀ j hj, (B.realization j).mesh.WholeMapAffine (host j hj)
  localized : ∀ j hj, ((B.realization j).mesh.T (host j hj)).cell ⊆ core

end RitzPk.Completion.Public
