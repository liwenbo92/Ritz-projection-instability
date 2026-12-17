import RitzPk.InnerV9Pair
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

theorem bounds {L h : ℝ} (hL : 0 < L) (i : Fin (mesh S j).n)
    (he : AffineControl (toRaw (mesh S j) i) h L)
    {x y : Elt n} (hx : x ∈ unit n) (hy : y ∈ unit n) :
    dist (source S j i x) (source S j i y) ≤ commonChartBound B.fixed * (L*h*dist x y) ∧
    h * dist x y ≤ L * (commonChartBound B.fixed * dist (source S j i x) (source S j i y)) := by
  let T := stage S.order j
  have hd := commonChartBound_pos B.fixed
  have h := (T.common_biLipschitz i).2 _
    ((change_hull T.mesh i).subset (mem_image_of_mem _ hx)) _
    ((change_hull T.mesh i).subset (mem_image_of_mem _ hy))
  refine ⟨h.2.trans (mul_le_mul_of_nonneg_left (he x y).2 hd.le),?_⟩
  rw [mul_comm L,← div_le_iff₀ hL,← div_mul_eq_mul_div]
  exact (he x y).1.trans (((div_le_iff₀ hd).mp h.1).trans_eq (mul_comm _ _))

def residual (S : W.Start B) (j q : ℕ) (Z : Height X K) (x : Elt n) :=
  NodalImage.nodal (mesh S j) q x - move J.T Z x

theorem from_unit {L h C : ℝ} (hL : 0 < L) (hh : 0 < h) (hC : 0 < C)
    (i : Fin (mesh S j).n) (he : AffineControl (toRaw (mesh S j) i) h L)
    (hf : ∀ x ∈ unit n, ∀ y ∈ unit n,
      dist (residual J S j q Z (source S j i x)) (residual J S j q Z (source S j i y))
        ≤ C * h^2 * dist x y) :
    ∀ x ∈ ((mesh S j).T i).cell, ∀ y ∈ ((mesh S j).T i).cell,
      dist (residual J S j q Z x) (residual J S j q Z y) ≤
        C * L * commonChartBound B.fixed * h * dist x y := by
  have hi : source S j i '' unit n = ((mesh S j).T i).cell := by
    rw [source,unit,image_comp,change_hull,FixedChart.forward_image]
  rw [← hi]
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  refine (hf x hx y hy).trans ?_
  have hu := (bounds S hL i he hx hy).2
  nlinarith only [mul_le_mul_of_nonneg_left hu (mul_pos hC hh).le]

theorem value_on_unit (hq : 0 < q) (hex : Exact J S Z q j) (i : Fin (mesh S j).n)
    (v : Elt n → Space n) (G : Space n → Elt n)
    (hv : ∀ x ∈ unit n, move J.T Z (source S j i x) = G (v x)) (x : Elt n) (hx : x ∈ unit n) :
    residual J S j q Z (source S j i x) =
      interp (FixedGrid.canonicalBasis (n+1)) q (G ∘ v) x - G (v x) := by
  let T := stage S.order j
  let b := FixedGrid.canonicalBasis (n+1)
  have he : interp b q (G ∘ v) = poly T.mesh q i ∘ toRaw T.mesh i := by
    refine Eq.trans ?_ (normalized T.realization hq i (move J.T Z) (hex.1 i))
    exact interp_congr _ _ _ (fun a => (hv _ (latticeNode_mem b hq a)).symm)
  unfold residual
  rw [hv x hx,he]
  exact congrArg (fun z => z - G (v x)) (nodal_chart T.realization hq i
    ((change_hull T.mesh i).subset (mem_image_of_mem _ hx)))

end Inner
end RitzPk.FitV9.Tube.Fold
end
