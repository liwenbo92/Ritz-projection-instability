import RitzPk.Completion.Public.RegularFirstFamily
import RitzPk.Completion.Public.RegularSecondOscillation

/-!
# Scaling the physical second derivatives and first Hölder derivatives

The raw reference simplex has its own diameter, which can be much
smaller than the mesh maximum. The two powers from affine pullback
are kept on that particular simplex through the entire estimate.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularPhysical
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open RitzPk.Completion.Geometry
open PolynomialHistory.NodalImage
open scoped Classical NNReal

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {hd : 2 ≤ d} {C : StructuralConstants d Ω} {ell Λ ν a b κ D H α : ℝ}
  {R : FixedRealization Ω} {F : StrongFamily Ω k hd .nonnegative C ell Λ ν}

/-- The global affine inequality is needed even for the derivative
at a vertex. The physical diameter controls the scale of each map. -/
theorem reparametrization_bound (hd : 0 < d) (hκ : 0 < κ) (hD : 0 < D) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Ω : TopologicalSpace.Opens (E d)} (M : MappedMesh Ω),
      RefShape M κ → (∀ i, ClosedCellBiLipschitz (M.T i) D) →
      ∀ i x y, dist (toRaw M i x) (toRaw M i y) ≤ B * diam (M.T i).cell * dist x y := by
  obtain ⟨L,hL,hnorm⟩ := AffineSimplexNormalization.exists_uniform_normalization hd
    (FixedGrid.canonicalBasis d) κ hκ
  refine ⟨L*D,mul_pos hL hD,?_⟩
  intro Ω M hs hbi i x y
  have he : affineBasisHull (CompatibleNodal.referenceBasis M i) = (M.T i).refCell :=
    CompatibleNodal.referenceBasis_hull M i
  have hb := (hnorm (CompatibleNodal.referenceBasis M i)
    (by rw [he]; exact (hs i).1) (by rw [he]; exact (hs i).2) x y).2
  rw [he] at hb
  have hp := FixedChart.image_diameter_bounds (M.T i) (hbi i) (Set.Subset.refl _)
    (Host.chart_ref_compact (M.T i))
  rw [Host.chart_forward_image] at hp
  have hr : diam (M.T i).refCell ≤ D * diam (M.T i).cell := by
    rw [mul_comm]
    exact (div_le_iff₀ hD).mp hp.1
  apply hb.trans
  rw [mul_assoc L D]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hL.le) dist_nonneg

/-- Transfer an unscaled derivative seminorm through the canonical chart.
One factor comes from the chain rule and the other from the distance. -/
theorem uniform_oscillation (hd : 0 < d) (hκ : 0 < κ) (hD : 0 < D)
    (hH : 0 ≤ H) (hα : 0 ≤ α) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ {Ω : TopologicalSpace.Opens (E d)} (M : ℕ → MappedMesh Ω)
      (G : RegularGeometryConstants), W ≤ G.forward 2 →
      (∀ j, RefShape (M j) κ) →
      (∀ j i, ClosedCellBiLipschitz ((M j).T i) D) →
      (∀ j i, Osc ((M j).T i).refCell α H ((M j).T i).forward) →
      ForwardOscillation (fun j => normal (M j)) α G := by
  obtain ⟨B,hB,hscale⟩ := reparametrization_bound hd hκ hD
  refine ⟨H * B^α * B,by positivity,?_⟩
  intro Ω M G hG hs hbi ho j i x hx y hy
  let T := (M j).T i
  let r := diam T.cell
  let A := toRaw (M j) i
  have hr : 0 < r := FixedChart.cell_diameter_pos hd (M j) i
  have hA := (Host.reparametrizeCell_parent T A).1.mapsTo
  have hp := (ho j i).pull hα hH (mul_pos hB hr).le A.toAffineMap hA
    (hscale (M j) (hs j) (hbi j) i)
  apply (hp.bound x hx y hy).trans
  change H * (B*r)^α * (B*r) * dist x y^α ≤ G.forward 2 * r^((1:ℝ)+α) * dist x y^α
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg dist_nonneg _)
  calc
    _ = H * B^α * B * r^((1:ℝ)+α) := by
      rw [Real.mul_rpow hB.le hr.le,Real.rpow_add hr,Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hG (Real.rpow_nonneg hr.le _)

/-- The degree-independent derivative bounds can all be chosen before
the grading parameters. The layer constant is replaced after counting. -/
def oscillationConstants {L W : ℝ} (ha : 0 < a) (hL : 0 < L) (hW : 0 ≤ W) (α : ℝ) :
    RegularGeometryConstants where
  metric := L
  transport := 12*a
  layer := 1
  forward _ := L+W
  inverse _ := L+(L+W)*L^2*L^α
  metric_pos := hL
  transport_pos := by positivity
  layer_pos := zero_lt_one
  forward_pos _ := by positivity
  inverse_pos _ := by positivity

def Stages.second (Q : Stages R 2 F a b) (G : RegularGeometryConstants)
    (h : ∀ j, (normal (Q.mesh j)).MetricBounds G.metric)
    (hf : G.metric ≤ G.forward 1) (hg : G.metric ≤ G.inverse 1)
    (ho : ForwardOscillation (fun j => normal (Q.mesh j)) 1 G)
    (hb : G.forward 2 * G.metric^2 * G.metric ≤ G.inverse 2)
    (ht : 12*a ≤ G.transport)
    (U : StrongFamily Ω k hd .nonnegative C ell Λ ν)
    (hu : ∀ j, U.stage j = .mapped Ω (normal (Q.mesh j))) :
    LocalReconstruction R 2 U G a b := by
  let M := fun j => normal (Q.mesh j)
  let f := fun j i => normal_forward_atOrder (Q.mesh j) i (by decide : 1 ≤ 2) (Q.regular j i)
  let g := fun j i => normal_inverse_atOrder (Q.mesh j) i (Q.inverse j i)
  have hs (j : ℕ) (i : Fin (M j).n) : diam ((M j).T i).cell ≤ 1 :=
    (FixedChart.cell_diameter_bounds (Q.mesh j) i).2.trans (Q.small j)
  exact Q.normalWith G (second_bounds (by omega) M G h f g hf hg hs
    ((hessian_iff_oscillation M G f).mpr ho) hb) ht U hu

theorem second_package (hd : 2 ≤ d) (ha : 0 < a) (hκ : 0 < κ)
    (hD : 0 < D) (hH : 0 ≤ H) :
    ∃ G : RegularGeometryConstants,
      ∀ {Ω : TopologicalSpace.Opens (E d)} {k : ℕ} {C : StructuralConstants d Ω}
        {ell Λ ν : ℝ} {R : FixedRealization Ω} {b : ℝ}
        {F : StrongFamily Ω k hd .nonnegative C ell Λ ν} (Q : Stages R 2 F a b),
        (∀ j, RefShape (Q.mesh j) κ) →
        (∀ j i, ClosedCellBiLipschitz ((Q.mesh j).T i) D) →
        (∀ j i, Osc ((Q.mesh j).T i).refCell 1 H ((Q.mesh j).T i).forward) →
        ∃ U : StrongFamily Ω k hd .nonnegative C ell Λ ν,
          ∃ X : LocalReconstruction R 2 U G a b, X.changeMap = Q.changeMap := by
  have hd' : 0 < d := by omega
  obtain ⟨L,hL,hmetric⟩ := normal_metric hd' hκ hD
  obtain ⟨W,hW,hbound⟩ := uniform_oscillation hd' hκ hD hH zero_le_one
  let G := oscillationConstants ha hL hW 1
  refine ⟨G,?_⟩
  intro Ω k C ell Λ ν R b F Q hs hbi ho
  have hm (j : ℕ) := hmetric (Q.mesh j) (hs j) (hbi j)
  have hosc := hbound Q.mesh G (le_add_of_nonneg_left hL.le) hs hbi ho
  have hi : G.metric ≤ G.inverse 1 := by
    change L ≤ L + (L+W)*L^2*L^(1:ℝ)
    exact le_add_of_nonneg_right (by positivity)
  have hb : G.forward 2 * G.metric^2 * G.metric ≤ G.inverse 2 := by
    change (L+W)*L^2*L ≤ L + (L+W)*L^2*L^(1:ℝ)
    rw [Real.rpow_one]
    exact le_add_of_nonneg_left hL.le
  obtain ⟨U,hu⟩ := Q.normalStrong
  exact ⟨U,Q.second G hm (le_add_of_nonneg_right hW) hi hosc hb le_rfl U hu,rfl⟩

end RitzPk.Completion.Public.RegularPhysical
