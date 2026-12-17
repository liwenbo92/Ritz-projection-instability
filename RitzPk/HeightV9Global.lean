import RitzPk.HeightV9Surface
import RitzPk.HeightV9Margin
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace RitzPk.FitV9.Tube.Fold
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter MeasureTheory
open RitzMain.Geometry.AffineInterpolation
open Completion Completion.Geometry Completion.Public Completion.Geometry.Prism
open QualitativeFlow.OriginalTiles
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {O Ω : TopologicalSpace.Opens (E d)}

open QualitativeFlow PersistentReference PersistentFixed
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
variable {R : FixedRealization Ω}

open PolynomialHistory
variable {n m : ℕ} {D O' : TopologicalSpace.Opens (E (n+1))}
  {M : BoundaryFittedMesh O'} {L : Layer D O' M m} {A : Batch D L.G}

open P18 GaugeLevel Presentation Steps
open PolynomialHistory PolynomialHistory.NodalImage PolynomialHistory.V09
variable {q N : ℕ}

namespace Inter
open FullMappedNodal PolynomialNodal
variable (P : Order R.mesh)

variable {f : E d → ℝ} {K : ℝ≥0}

variable [NeZero d] {X : Base Ω}
abbrev edge (X : Base Ω) := {p | X.B.g p = 0}
def chart (X : Base Ω) := (actual X).home

theorem image (X : Base Ω) : chart X '' edge X = frontier (Ω : Set (E d)) := by
  unfold chart
  rw [show edge X = frontier (X.B.proxy : Set (E d)) from (Set.ext X.B.proxy_edge).symm,
    Homeomorph.image_frontier,actual_image]

def Sampled (P : Order R.mesh) (q j : ℕ) (Z : Height X K) :=
  ∃ g : E d → ℝ, EqOn (g ∘ chart X) X.b (edge X) ∧
    Z.z = approx P q j g ∘ chart X ∧
    ∀ (i : Fin (stage P j).mesh.n) (a : BaryIndex d q) (p : E d), p ∈ edge X →
      chart X p = physicalNode (stage P j).mesh i a → Z.z p = X.b p

theorem heights (hd : 2 ≤ d) (hq : 0 < q)
    (hl : HasOneSidedLipschitzBoundary (Ω : Set (E d))) (hX : Margin X) :
    ∃ (C : ℝ) (U : ℝ≥0), 0 < C ∧ ∀ᶠ j in atTop, ∃ Z : Height X U,
      Sampled P q j Z ∧ ∀ p ∈ edge X, |Z.z p - X.b p| ≤ C * dyadic j := by
  have hf : LipschitzWith (Height.bound X X.K) (chart X) :=
    LipschitzWith.of_dist_le_mul (fun x y => ((actual X).both x y).1)
  have hi : LipschitzWith (Height.bound X X.K) (chart X).symm := (actual X).reverse
  have hm : MapsTo (chart X).symm (frontier (Ω : Set (E d))) (edge X) := by
    rw [← image X]
    rintro _ ⟨x,hx,rfl⟩
    rwa [Homeomorph.symm_apply_apply]
  obtain ⟨g,hg,hge⟩ := (X.lip.comp hi.lipschitzOnWith hm).extend_real
  have hp : MapsTo (chart X) (edge X) (frontier (Ω : Set (E d))) :=
    mapsTo_iff_image_subset.mpr (image X).subset
  have he : EqOn (g ∘ chart X) X.b (edge X) := by
    intro p h
    exact (hge (hp h)).symm.trans (congrArg X.b ((chart X).symm_apply_apply p))
  obtain ⟨C,U,hC,h⟩ := surface P hd hq hl hg
  obtain ⟨δ,hδ,hd'⟩ := hX
  refine ⟨C,U*Height.bound X X.K,hC,?_⟩
  have ht : Tendsto (fun j => C * dyadic j) atTop (𝓝 0) := by
    simpa using dyadic_tendsto_zero.const_mul C
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with j hj
  let z := approx P q j g ∘ chart X
  have err (p) (h₀ : p ∈ edge X) : |z p - X.b p| ≤ C * dyadic j := by
    rw [← he h₀,← Real.norm_eq_abs]
    exact (h j).2 _ (hp h₀)
  have sm (p) (h₀ : p ∈ edge X) :
      |z p| ≤ X.B.T/2 ∧ (X.W.L : ℝ)*|z p| ≤ 1/2 := by
    have hv : |z p| ≤ |X.b p|+δ := by
      have hdj : C * dyadic j < δ := hj
      linarith only [hdj,abs_sub_abs_le_abs_sub (z p) (X.b p),err p h₀]
    exact ⟨hv.trans (hd' p h₀).1,(mul_le_mul_of_nonneg_left hv X.W.L.coe_nonneg).trans (hd' p h₀).2⟩
  refine ⟨⟨z,(h j).1.comp hf.lipschitzOnWith hp,sm⟩,⟨g,he,rfl,?_⟩,err⟩
  intro i a p h₀ ha
  change approx P q j g (chart X p) = X.b p
  rw [← he h₀,Function.comp_apply,ha]
  exact interpolant_node (stage P j).realization q hq g i a

end Inter
end RitzPk.FitV9.Tube.Fold
end
