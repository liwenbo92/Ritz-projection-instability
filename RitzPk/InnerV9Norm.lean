import RitzPk.InnerV9Taylor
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

theorem uniform (S : W.Start B) :
    ∃ b L : ℝ, 0 < b ∧ 0 < L ∧ ∀ j,
      let T := stage S.order j
      T.mesh.maxDiameter ≤ b * dyadic j ∧
      ∀ i : Fin T.mesh.n, let h := diam (T.mesh.T i).refCell
        0 < h ∧ h ≤ commonChartBound B.fixed * b * dyadic j ∧ AffineControl (toRaw T.mesh i) h L := by
  have hd : 0 < n+1 := by omega
  obtain ⟨_,b,_,_,hb,_,hh⟩ := (history hd S.order).bounds
  obtain ⟨a,ha,hr⟩ := radius S.order hd
  let D := commonChartBound B.fixed
  have hD : 0 < D := commonChartBound_pos _
  let κ := D*b/a
  have hκ : 0 < κ := by unfold κ; positivity
  obtain ⟨L,hL,hl⟩ := AffineSimplexNormalization.exists_uniform_normalization
    hd (FixedGrid.canonicalBasis (n+1)) κ hκ
  refine ⟨b,L,hb,hL,?_⟩
  intro j
  let T := stage S.order j
  have hm : T.mesh.maxDiameter ≤ b*dyadic j := by
    apply csSup_le T.mesh.diameterValues_nonempty
    rintro _ ⟨i,rfl⟩
    exact (hh j i).2.1
  refine ⟨hm,?_⟩
  intro i
  let c := CompatibleNodal.referenceBasis T.mesh i
  have he : affineBasisHull c = (T.mesh.T i).refCell := CompatibleNodal.referenceBasis_hull T.mesh i
  have h₀ : 0 < physicalInradius (affineBasisHull c) := by
    rw [he]
    exact (mul_pos ha (dyadic_pos j)).trans_le (hr j i)
  have h₁ : diam (T.mesh.T i).refCell ≤ D*b*dyadic j := by
    rw [mul_assoc]
    exact (shrinkage T i).trans (mul_le_mul_of_nonneg_left (hh j i).2.1 hD.le)
  have h₂ : diam (affineBasisHull c)/physicalInradius (affineBasisHull c) ≤ κ := by
    apply (div_le_iff₀ h₀).mpr
    rw [he]
    refine h₁.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (hr j i) hκ.le))
    unfold κ
    exact le_of_eq (by field_simp)
  have hd' := (AffineSimplexNormalization.physical_ball_of_shape hd c hκ h₀ h₂).1
  have hl' := hl c h₀ h₂
  rw [he] at hd' hl'
  exact ⟨hd',h₁,hl'⟩

theorem normalized (Y : FixedRealization Ω) (hq : 0 < q) (i : Fin Y.mesh.n)
    (P : E d → E d) (hf : ∀ a : BaryIndex d q, P (physicalNode Y.mesh i a) = physicalNode Y.mesh i a) :
    interp (FixedGrid.canonicalBasis d) q (P ∘ (Y.mesh.T i).forward ∘ toRaw Y.mesh i) =
      poly Y.mesh q i ∘ toRaw Y.mesh i := by
  let b := FixedGrid.canonicalBasis d
  let e := toRaw Y.mesh i
  let f := P ∘ (Y.mesh.T i).forward ∘ e
  funext x
  ext k
  let p : totalDegreeSpace d q := ⟨fun x => interp b q f x k,interp_degree b f k⟩
  have hp : VectorPolynomial q (poly Y.mesh q i) := by
    rw [← interp_mesh _ _ hq]; exact interp_degree _ _
  let r : totalDegreeSpace d q := ⟨fun x => poly Y.mesh q i (e x) k,totalDegree_comp_affine (hp k) e.toAffineMap⟩
  have he : p = r := by
    apply latticeEval_injective b hq
    funext a
    change interp b q f (latticeNode b a) k = poly Y.mesh q i (e (latticeNode b a)) k
    rw [interp_node _ _ hq]
    have hv : e (latticeNode b a) = latticeNode (CompatibleNodal.referenceBasis Y.mesh i) a :=
      CoordinateNecessity.basisEquiv_latticeNode _ _ hq a
    simp only [f,Function.comp_apply,hv,poly_node _ hq]
    exact congrArg (fun u : E d => u k) (hf a)
  exact congrArg (fun z : totalDegreeSpace d q => z.val x) he

end Inner
end RitzPk.FitV9.Tube.Fold
end
