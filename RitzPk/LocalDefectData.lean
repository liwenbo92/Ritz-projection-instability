import RitzPk.Completion.Public.SuppliedApproximation

/-! The coordinate diagnostic for a sequence of individually compatible
realizations. Each closed-cell chart has its own bi-Lipschitz constant.
There is no uniform physical shape bound or family-wide chart bound. -/

noncomputable section
set_option autoImplicit false

namespace RitzPk.LocalDefect
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter MeasureTheory Metric
open Completion Completion.Public
open scoped Classical Topology ENNReal BigOperators Distributions

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def Fine (B : ℕ → FixedRealization Ω) : Prop :=
  Tendsto (fun j => (B j).mesh.maxDiameter) atTop (𝓝 0)

def Density (B : ℕ → FixedRealization Ω) (k : ℕ) : Prop :=
  ∀ u : H01 Ω, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
    ∃ v : ((B j).mesh.pkStage k).V, ‖u-(show H01 Ω from v.val)‖ < ε

/-- The physical finite-gradient solve uses the original full space at
each j. No coordinate change is used to identify isotropic Ritz maps. -/
def RitzConverges (B : ℕ → FixedRealization Ω) (k : ℕ) (hd : 2 ≤ d) : Prop :=
  ∀ u : H01 Ω, Tendsto (fun j =>
    ‖u-(show H01 Ω from ((B j).mesh.pkStage k).ritz hd u)‖) atTop (𝓝 0)

theorem ritz_of_density (B : ℕ → FixedRealization Ω)
    (k : ℕ) (hd : 2 ≤ d) (h : Density B k) : RitzConverges B k hd := by
  obtain ⟨K,hK,hbound⟩ := exists_H01_gradient_norm_equivalence hd Ω
    (B 0).mesh.bounded
  intro u
  have hg : Tendsto (fun j => ‖H01_gradient Ω
      (u-(show H01 Ω from ((B j).mesh.pkStage k).ritz hd u))‖) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.2
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (h u ε hε)
    refine ⟨N,?_⟩
    intro j hj
    obtain ⟨v,hv⟩ := hN j hj
    have hb := @finiteTrialRitz_best_approximation d Ω ((B j).mesh.pkStage k).V
      ((B j).mesh.pkStage k).finite hd (B j).mesh.bounded u v
    have he := hb.trans_lt ((Geometry.gradient_le_graph_norm Ω (u-(show H01 Ω from v.val))).trans_lt hv)
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)] using! he
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun j => (hbound (u-(show H01 Ω from ((B j).mesh.pkStage k).ritz hd u))).2)
  simpa only [mul_zero] using hg.const_mul K

def MetricControl (B : ℕ → FixedRealization Ω) : Prop :=
  ∀ K : Set (E d), IsCompact K → K ⊆ (Ω : Set (E d)) →
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ j in atTop,
      ∀ i, (((B j).mesh.T i).cell ∩ K).Nonempty →
      ∀ x ∈ ((B j).mesh.T i).refCell,
      ∀ y ∈ ((B j).mesh.T i).refCell,
        (Metric.diam ((B j).mesh.T i).cell/L)*dist x y ≤
          dist (((B j).mesh.T i).forward x) (((B j).mesh.T i).forward y) ∧
        dist (((B j).mesh.T i).forward x) (((B j).mesh.T i).forward y) ≤
          L*Metric.diam ((B j).mesh.T i).cell*dist x y

/-- Uniform reference shape/scale is the standard-reference convention.
It does not bound distortion of any exceptional physical map. -/
def ReferenceGeometry (B : ℕ → FixedRealization Ω) : Prop :=
  ∃ r R : ℝ, 0 < r ∧ 0 < R ∧ ∀ j i,
    r ≤ physicalInradius ((B j).mesh.T i).refCell ∧
      Metric.diam ((B j).mesh.T i).refCell ≤ R

def NeighborControl (B : ℕ → FixedRealization Ω) : Prop :=
  ∀ K : Set (E d), IsCompact K → K ⊆ (Ω : Set (E d)) →
    ∃ Q : ℝ, 1 ≤ Q ∧ ∀ᶠ j in atTop,
      ∀ i t, (((B j).mesh.T i).cell ∩ K).Nonempty →
      VertexNeighbors (B j).mesh i t →
      Metric.diam ((B j).mesh.T i).cell/Q ≤
        Metric.diam ((B j).mesh.T t).cell ∧
      Metric.diam ((B j).mesh.T t).cell ≤
        Q*Metric.diam ((B j).mesh.T i).cell

def Consistent (B : ℕ → FixedRealization Ω) (k : ℕ)
    (I : ∀ j, CompleteNodalInterpolation (B j).mesh k) : Prop :=
  ∀ K : Set (E d), IsCompact K → K ⊆ (Ω : Set (E d)) →
    Tendsto (fun j => (I j).coordinateDefectSquared K) atTop (𝓝 0)

def InverseControl (B : ℕ → FixedRealization Ω) : Prop :=
  ∀ K : Set (E d), IsCompact K → K ⊆ (Ω : Set (E d)) →
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ j in atTop, ∀ i,
      (((B j).mesh.T i).cell ∩ K).Nonempty →
      ∀ᵐ x ∂volume.restrict (((B j).mesh.T i).cell),
        Metric.diam ((B j).mesh.T i).cell *
          ‖fderiv ℝ ((B j).mesh.T i).inverse x‖ ≤ L

def GlobalInverse (B : ℕ → FixedRealization Ω) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ j i,
    ∀ᵐ x ∂volume.restrict (((B j).mesh.T i).cell),
      Metric.diam ((B j).mesh.T i).cell *
        ‖fderiv ℝ ((B j).mesh.T i).inverse x‖ ≤ L

/-- The original local lower metric inequality gives the actual local
inverse derivative bound. The diameter is the original physical one. -/
theorem localInverseControl_of_localMetricControl (hd : 0<d)
    (B : ℕ → FixedRealization Ω) (normalized : MetricControl B) :
    InverseControl B := by
  intro K hK hKΩ
  obtain ⟨L,hL,hmetric⟩ := normalized K hK hKΩ
  refine ⟨L,hL,?_⟩
  filter_upwards [hmetric] with j hj
  intro i hmeet
  exact CompatibleNodal.ae_normalized_inverse_derivative (B j) i hL
    (Geometry.FixedChart.cell_diameter_pos hd (B j).mesh i)
    (fun x hx y hy => (hj i hmeet x hx y hy).1)

/-- The full graph-norm density is equivalent to convergence of the actual
Dirichlet projections in the same graph norm. -/
theorem density_iff_ritz (B : ℕ → FixedRealization Ω) (k : ℕ) (hd : 2 ≤ d) :
    Density B k ↔ RitzConverges B k hd := by
  refine ⟨ritz_of_density B k hd,?_⟩
  intro hg u ε hε
  filter_upwards [(hg u).eventually (gt_mem_nhds hε)] with j hj
  exact ⟨⟨_,((B j).mesh.pkStage k).ritz_mem hd u⟩,hj⟩

/-- Exact best error in the physical gradient norm on the given mesh. -/
def bestError (M : MappedMesh Ω) (k : ℕ) (u : H01 Ω) : ℝ :=
  ⨅ v : (M.pkStage k).V, ‖H01_gradient Ω (u - (show H01 Ω from v.val))‖

theorem bestError_eq (M : MappedMesh Ω) (k : ℕ) (hd : 2 ≤ d) (u : H01 Ω) :
    bestError M k u = ‖H01_gradient Ω (u - (show H01 Ω from (M.pkStage k).ritz hd u))‖ := by
  let v : (M.pkStage k).V := ⟨_,(M.pkStage k).ritz_mem hd u⟩
  refine le_antisymm (ciInf_le ?_ v) (le_ciInf ?_)
  · exact ⟨0,by rintro _ ⟨w,rfl⟩; exact norm_nonneg _⟩
  · intro w
    exact @finiteTrialRitz_best_approximation d Ω (M.pkStage k).V
      (M.pkStage k).finite hd M.bounded u w

def Approximates (B : ℕ → FixedRealization Ω) (k : ℕ) : Prop :=
  ∀ u : H01 Ω, Tendsto (fun j => bestError (B j).mesh k u) atTop (𝓝 0)

/-- The gradient-infimum formulation uses no stability assumption on
individual projections beyond energy orthogonality and Poincaré. -/
theorem approximation_iff_ritz (B : ℕ → FixedRealization Ω) (k : ℕ) (hd : 2 ≤ d) :
    Approximates B k ↔ RitzConverges B k hd := by
  obtain ⟨K,_,hbound⟩ := exists_H01_gradient_norm_equivalence hd Ω (B 0).mesh.bounded
  constructor
  · intro h u
    have hg := h u
    simp_rw [fun M => bestError_eq M k hd u] at hg
    apply squeeze_zero (fun _ => norm_nonneg _)
      (fun j => (hbound (u-(show H01 Ω from ((B j).mesh.pkStage k).ritz hd u))).2)
    simpa only [mul_zero] using hg.const_mul K
  · intro h u
    simp_rw [fun M => bestError_eq M k hd u]
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun j => Geometry.gradient_le_graph_norm Ω
        (u-(show H01 Ω from ((B j).mesh.pkStage k).ritz hd u))) (h u)

theorem approximation_iff_density (B : ℕ → FixedRealization Ω) (k : ℕ) (hd : 2 ≤ d) :
    Approximates B k ↔ Density B k :=
  (approximation_iff_ritz B k hd).trans (density_iff_ritz B k hd).symm

end RitzPk.LocalDefect
