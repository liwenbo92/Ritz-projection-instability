import RitzPk.FlowV9Metric
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace RitzPk.FitV9.Tube
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion.Geometry.P18 Completion.Public
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {A : RoughGauge Ω}

open GaugeLevel
variable {X : Base Ω} {K : ℝ≥0} (Z : Height X K)

open Completion Completion.Geometry
variable (B : GaugeLevel A)

open Presentation Completion.HighDim.SourceRelative
variable [NeZero d] {q N : ℕ} {D : Data Ω q N}

/-- The original labels survive the one-time hyperplane refinement.
The core map is the physical identity. The half-open time interval
assigns the interface to the prisms. -/
theorem mixed_prisms (hd : 2 ≤ d) (hq : 1 ≤ q) (D : Data Ω q N) :
    ∃ X : Base Ω, ∀ ε : ℝ, 0 < ε →
    ∃ (Y : (projected X D).Flattening) (R : ResolvedDomain Y.D Y.tests)
      (J : Weld X D Y),
      (∀ x, ‖Y.F.symm x - x‖ ≤ ε) ∧
      (∀ x y, dist (Y.F.symm x-x) (Y.F.symm y-y) ≤ ε * dist x y) ∧
      (∀ s ∈ R.mesh.complex.faces, convexHull ℝ (s : Set (E d)) ⊆ frontier (Y.D : Set (E d)) →
        ∃ σ ∈ D.facets, ∃ a : E d →ᵃ[ℝ] E N,
          MapsTo a (convexHull ℝ (s : Set (E d))) (face σ) ∧
          EqOn (val Y.L) a (convexHull ℝ (s : Set (E d))) ∧
          ∃ g : E d × ℝ → E d, ∀ x ∈ convexHull ℝ (s : Set (E d)), ∀ t : ℝ, |t| ≤ X.B.T →
            ContDiffAt ℝ q g (x,t) ∧ J.prismMap (actual X) (x,t) = g (x,t)) ∧
      (∀ x ∈ frontier (Y.D : Set (E d)),
        J.prismMap (actual X) (x,0) = D.β (val Y.L x)) ∧
      (∀ u ∈ carrier D.facets, J.prismMap (actual X) (val Y.P u,0) = D.β u) ∧
      ∀ K : ℝ≥0, ∀ H : Height X K,
        let layer := J.prismMap H '' (frontier (Y.D : Set (E d)) ×ˢ Ico (-(X.B.T/2)) 0)
        (∀ x ∈ frontier (Y.D : Set (E d)), J.prismMap H (x,-(X.B.T/2)) = x) ∧
        H.home '' (X.B.proxy : Set (E d)) = (Y.D : Set (E d)) ∪ layer ∧
        Disjoint (Y.D : Set (E d)) layer ∧
        J.full H '' (X.B.proxy : Set (E d)) = H.home '' (X.B.proxy : Set (E d)) := by
  obtain ⟨X⟩ := small_chart (by omega) D.bounded D.nonempty D.oneSided
  refine ⟨X,?_⟩
  intro ε hε
  let δ := min ε (min (1/2) (1/2 / price X))
  have hδ : 0 < δ := lt_min hε (lt_min (by norm_num) (div_pos (by norm_num) (price_pos X)))
  have h1 : δ ≤ ε := min_le_left _ _
  have h2 : δ ≤ 1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : δ ≤ 1/2 / price X := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨Y,hv,hl⟩ := flatten_small (projected X D) (by omega) hq δ hδ
  obtain ⟨R⟩ := Y.resolve hd
  obtain ⟨J⟩ := weld_small (Y := Y) hδ.le h2 ((le_div_iff₀ (price_pos X)).mp h3)
    (fun x => by rw [dist_eq_norm]; exact hv x) hl
  refine ⟨Y,R,J,fun x => (hv x).trans h1,
    fun x y => (hl x y).trans (mul_le_mul_of_nonneg_right h1 dist_nonneg),
    J.closed_faces R,fun _ hx => J.outer hx,?_,?_⟩
  · intro u hu
    have h : val Y.P u ∈ frontier (Y.D : Set (E d)) := by
      rw [Y.frontier_eq]
      exact mem_image_of_mem _ hu
    rw [J.outer h,Y.left hu]
  intro K H
  dsimp only
  rw [J.realizes_shell H]
  exact ⟨fun _ hx => J.inner H hx,(J.assembly H).1,(J.assembly H).2,J.domain H⟩
end RitzPk.FitV9.Tube
end
