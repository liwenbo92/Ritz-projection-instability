import RitzPk.InnerV9Compare
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RitzPk.FitV9.Tube.Fold
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter MeasureTheory
open RitzMain.Geometry.AffineInterpolation
open Completion Completion.Geometry Completion.Public Completion.Geometry.Prism
open QualitativeFlow PersistentReference PersistentFixed
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
open scoped Classical Topology NNReal ContDiff
variable {n m : ℕ} {D O : TopologicalSpace.Opens (E (n+1))}
  {M : BoundaryFittedMesh O} {L : Layer D O M m} {A : Batch D L.G}
attribute [local instance] ord
namespace Inner
open Foot Inter FullMappedNodal PolynomialNodal

open P18 GaugeLevel Presentation Steps
open PolynomialHistory PolynomialHistory.NodalImage PolynomialHistory.V09
variable {q : ℕ} {X : Base D} {R : FixedRealization (innerDomain X.B)} {V : Stage R 1}
  (J : Join X V) {M₀ : BoundaryFittedMesh V.domain} {W : Layer D V.domain M₀ m}
  {B : Batch D W.G}

open ProductError

variable {K : ℝ≥0} {Z : Height X K} {j : ℕ}

open FixedChart
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

open Fiber
variable (S : W.Start B)

theorem global_estimate (hq : 0 < q)
    (hl : HasOneSidedLipschitzBoundary (D : Set (E (n+1))))
    (hb : Bornology.IsBounded (D : Set (E (n+1)))) {b C : ℝ} (hC : 0 < C) (hb' : 0 < b) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Y : FixedRealization D) (P : E (n+1) ≃ₜ E (n+1)) (j : ℕ),
      Y.mesh.maxDiameter ≤ b * dyadic j → CellComparison Y q P C (dyadic j) →
      (∀ x ∈ closure (D : Set (E (n+1))), ‖NodalImage.nodal Y.mesh q x - P x‖ ≤ A*(dyadic j)^2) ∧
      ∀ x ∈ closure (D : Set (E (n+1))), ∀ y ∈ closure (D : Set (E (n+1))),
        dist (NodalImage.nodal Y.mesh q x - P x) (NodalImage.nodal Y.mesh q y - P y) ≤
          A*dyadic j*dist x y := by
  have hc := hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨r,M,hr,hgraphs⟩ := PieceNormal.exists_uniform_lipschitz_boundaryGraphs hl hc
  have hcharts : HasUniformLipschitzBoundary (D : Set (E (n+1))) r M := by
    refine ⟨hr,?_⟩
    intro x hx
    obtain ⟨G,hG,hg⟩ := hgraphs x hx
    exact ⟨G,hG,hg.lipschitzOnWith⟩
  let L : ℝ≥0 := ⟨C,hC.le⟩
  let B : ℝ≥0 := ⟨C*b,(mul_pos hC hb').le⟩
  obtain ⟨U,hU⟩ := Prism.uniform_lip_cover (d:=n+1) r hr M L B
  refine ⟨max (C*b) U,(mul_pos hC hb').trans_le (le_max_left _ _),?_⟩
  intro Y P j hm h
  let δ : ℝ≥0 := ⟨dyadic j,(dyadic_pos j).le⟩
  have hδ : δ ≤ 1 := show dyadic j ≤ 1 from pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hv := h.value hq hC (dyadic_pos j).le hm
  have he : LipschitzOnWith (U*δ) (fun x => NodalImage.nodal Y.mesh q x - P x)
      (closure (D : Set (E (n+1)))) := by
    refine hU hδ D.isOpen hcharts (fun i => (Y.mesh.T i).cell) _
      (fun i => (Y.mesh.T i).compactCell.isClosed) Y.mesh.cover.subset ?_ ?_
    · intro i
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      rw [NNReal.coe_mul]
      exact h.secant i x hx y hy
    intro x hx
    rw [NNReal.coe_mul,NNReal.coe_pow]
    exact hv x hx
  refine ⟨fun x hx => (hv x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),?_⟩
  intro x hx y hy
  have hxy := he.dist_le_mul x hx y hy
  rw [NNReal.coe_mul] at hxy
  exact hxy.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (dyadic_pos j).le) dist_nonneg)

end Inner
end RitzPk.FitV9.Tube.Fold
end
