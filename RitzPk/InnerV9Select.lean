import RitzPk.ProductV9Main
import RitzPk.Completion.Public.IntrinsicFixed
import RitzPk.Completion.Public.PolynomialC1Lift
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

def Smooth (R : FixedRealization (innerDomain X.B)) :=
  ∀ i, ∀ x ∈ (R.mesh.T i).refCell, ContDiffAt ℝ 2 (R.mesh.T i).forward x

theorem select (hd : 2 ≤ n+1) (hb : Bornology.IsBounded (D : Set (E (n+1))))
    (hn : (D : Set (E (n+1))).Nonempty) (X : Base D) :
    ∃ (U : FixedRealization (innerDomain X.B)) (Y : Stage U 1), Smooth (X:=X) U ∧ Nonempty (Join X Y) := by
  have hd' : 0 < n+1 := by omega
  have reg : HasOneSidedRegularBoundary (innerDomain X.B : Set (E (n+1))) 2 :=
    inner_regular X.B _ _ 2
  have hb' : Bornology.IsBounded (innerDomain X.B : Set (E (n+1))) :=
    (cut_lip X.B).isBounded_image (hb.subset X.B.proxy_subset)
  have hn' : (innerDomain X.B : Set (E (n+1))).Nonempty :=
    (X.B.proxy_nonempty hd' hb hn).image (cut X.B)
  obtain ⟨F,_,hF,_⟩ := intrinsic_regular_initialization hd (by decide : 1 ≤ 2) hb' hn' reg
  let U := F.toRegularRealization.toFixedRealization
  have hr : Smooth (X:=X) U := by
    intro i x hx
    obtain ⟨G⟩ := (hF i).1
    exact G.regular.contDiffAt (G.neighborhood_open.mem_nhds (G.contains hx))
  obtain ⟨a,b,_,ha,hb'',_,hsize⟩ := FixedGrid.raw_uniform_bounds hd' U
  obtain ⟨_,κ,_,hκ,hshape⟩ := FixedGrid.raw_reference_bounds hd' U
  obtain ⟨O,_,_,buf⟩ := buffer_exists hb'
  have hl := P18.regular_lipschitz (Ω:=innerDomain X.B) (by decide : 1 ≤ 2) reg
  obtain ⟨G,m₀,β,_,ht,h⟩ := uniform_c1_lift hd (le_refl 1) U hl
    (fun i x hx => (hr i x hx).of_le (by norm_num)) buf hκ ha hb''
  let δ := min ((1:ℝ)/2) (1/2 / price X)
  have hp : 0 < δ := lt_min (by norm_num) (div_pos (by norm_num) (price_pos X))
  have ht' : Tendsto (fun j => G.comparison * (2 * (b * dyadic j))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((dyadic_tendsto_zero.const_mul b).const_mul 2).const_mul G.comparison
  obtain ⟨j,hj,hs,hv⟩ := ((eventually_ge_atTop m₀).and
    ((ht.eventually (gt_mem_nhds hp)).and (ht'.eventually (gt_mem_nhds hp)))).exists
  let S := FaceJet.preparation U j
  have hN : 0 < (2:ℕ)^j := by positivity
  obtain ⟨h₁,h₂,_⟩ := hsize _ hN
  rw [show (↑(2^j : ℕ):ℝ)⁻¹ = dyadic j by simp [dyadic,inv_pow]] at h₁ h₂
  obtain ⟨Y,hY⟩ := h j hj S (fun i => (hshape _ hN i).2)
    (h₁.trans S.mesh.minDiameter_le_maxDiameter) h₂
  refine ⟨S.realization,Y,?_,join_small hp.le (min_le_left _ _)
    ((le_div_iff₀ (price_pos X)).mp (min_le_right _ _)) ?_
    (fun x y => (hY.secant x y).trans (mul_le_mul_of_nonneg_right hs.le dist_nonneg))⟩
  · intro i x hx
    change ContDiffAt ℝ 2 (S.mesh.T i).forward x
    rw [S.forward_eq]
    exact hr _ x (S.referenceInto i hx)
  intro x
  have hu : Y.mesh.maxDiameter ≤ 2 * S.mesh.maxDiameter := Y.maximum.2
  exact (hY.value x).trans ((mul_le_mul_of_nonneg_left
    (hu.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))) G.comparison_pos.le).trans hv.le)

end Inner
end RitzPk.FitV9.Tube.Fold
end
