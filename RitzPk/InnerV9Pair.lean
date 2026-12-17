import RitzPk.InnerV9Outer
import RitzPk.InnerV9Norm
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
abbrev mesh (S : W.Start B) (j : ℕ) := (stage S.order j).mesh
abbrev source (S : W.Start B) (j : ℕ) (i : Fin (mesh S j).n) :=
  ((mesh S j).T i).forward ∘ toRaw (mesh S j) i

theorem parameter (hq : 0 < q) (hr : W.r = depth X) (hc : W.chart = J.prismMap (actual X))
    {g : E (n+1) → ℝ} (hg : ∀ w ∈ W.band, approx S.order q j g (W.chart w) = Z.z (Join.base V w.1))
    (i : Fin (mesh S j).n) {U : Steps.Tile M₀ m}
    (hi : B.nodes ((stage S.order j).parent i) = U.nodes W.r) :
    ∃ v : Elt n → Space n,
      (∀ A : Space n →L[ℝ] ℝ, (fun x => A (v x)) ∈ totalDegreeSpace (n+1) q) ∧
      ∀ x ∈ unit n, ∃ w ∈ U.cell (depth X), w ∈ W.band ∧ v x = pair V Z w ∧
        source S j i x = W.chart w ∧ move J.T Z (source S j i x) = J.prismMap Z w := by
  let T := stage S.order j
  let c := (B.chart (T.parent i)).A
  let e := toRaw T.mesh i
  let p := referencePiece T.mesh q g i
  let v := fun x => (c (e x),p.val (e x))
  refine ⟨v,graph_poly hq (c.comp e.toAffineMap) (totalDegree_comp_affine p.property e.toAffineMap),?_⟩
  intro x hx
  have hy : e x ∈ (T.mesh.T i).refCell := (change_hull T.mesh i).subset (mem_image_of_mem _ hx)
  let w := c (e x)
  obtain ⟨hw,hf⟩ := tag (Y:=S) (j:=j) (t:=i) hi rfl hy
  have he : w ∈ U.cell (depth X) := by
    rw [← hr,← W.stair,← hi,← (B.chart (T.parent i)).full]
    exact mem_image_of_mem _ (T.referenceInto i hy)
  refine ⟨w,he,hw,?_,hf,?_⟩
  · refine Prod.ext rfl ?_
    change p.val (e x) = Z.z (Join.base V w.1)
    rw [← hg w hw,← hf]
    symm
    change interpolant T.realization.mesh q g _ = _
    rw [interpolant_on_cell T.realization q hq g i ((T.mesh.T i).mapsForward hy)]
    exact congrArg p.val ((T.mesh.T i).leftInverse hy)
  change move J.T Z ((T.mesh.T i).forward (e x)) = _
  rw [hf,hc,Join.prismMap,Join.prismMap]
  exact congrArg (J.full Z) ((J.full (actual X)).symm_apply_apply _)

theorem pair_bound (Z : Height X K) {w z : E (n+1) × ℝ}
    (hw : w ∈ W.band) (hz : z ∈ W.band) :
    dist (pair V Z w) (pair V Z z) ≤ (1+4*(K:ℝ))*dist w z := by
  rw [Prod.dist_eq,add_mul,one_mul]
  refine max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_of_le dist_nonneg ?_)
  refine (Z.lip.dist_le_mul _ (Join.base_label hw.1) _ (Join.base_label hz.1)).trans ?_
  refine (mul_le_mul_of_nonneg_left ((Join.bases (Y:=V) _ _).1.trans
    (mul_le_mul_of_nonneg_left (show dist w.1 z.1 ≤ dist w z from le_max_left _ _) (by norm_num)))
    K.coe_nonneg).trans_eq ?_
  ring

end Inner
end RitzPk.FitV9.Tube.Fold
end
