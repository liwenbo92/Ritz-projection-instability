import RitzPk.InnerV9Ambient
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

theorem stage_exists (K : ℝ≥0) [NeZero K] :
    ∃ κ R : ℝ, 0 < κ ∧ 0 < R ∧ ∀ j (P : Motion (stage S.order j).realization q K),
      ∃ Y : Stage (stage S.order j).realization q K,
        Y.home = P.home ∧ Y.mesh.MetricBounds R ∧ Y.mesh.ShapeBound κ := by
  have hd : 0 < n+1 := by omega
  obtain ⟨a,ha,hr⟩ := radius S.order hd
  obtain ⟨b,_,hb,_,h⟩ := uniform S
  let A := commonChartBound B.fixed
  have hA : 0 < A := commonChartBound_pos _
  let κ := A*b/a
  have hκ : 0 < κ := by unfold κ; positivity
  obtain ⟨R,hR,hmet⟩ := subdivision_metric_with K hd B.fixed hκ
  have hk : 0 < (K:ℝ) := by exact_mod_cast (NeZero.pos K)
  refine ⟨2*((K:ℝ)*A)^2*κ,R,by positivity,hR,?_⟩
  intro j P
  have hs : RefShape (stage S.order j).mesh κ := by
    intro i
    have h₀ := (mul_pos ha (dyadic_pos j)).trans_le (hr j i)
    refine ⟨h₀,(div_le_iff₀ h₀).mpr (((h j).2 i).2.1.trans ?_)⟩
    calc
      _ = κ*(a*dyadic j) := by change A*b*dyadic j = _; unfold κ; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hr j i) hκ.le
  have hm := hmet _ hs P
  exact ⟨P.stage hd hm,rfl,hm,P.shape hd hκ hs hA
    (fun i => chartBound_le_common B.fixed ((stage S.order j).parent i))⟩

theorem motion (hq : 0 < q) (hc : W.chart = J.prismMap (actual X))
    {C : ℝ} {L : ℝ≥0} (e : Repair (stage S.order j).realization q (move J.T Z) C j L) :
    ∃ P : Motion (stage S.order j).realization q (2*cost X K),
      P.home = (move J.T Z).trans e.map := by
  have h := (join_motion J S hc Z).1
  have f : LipschitzWith 2 e.map := LipschitzWith.of_dist_le_mul fun x y => by simpa using e.forward x y
  have g : LipschitzWith 2 e.map.symm := LipschitzWith.of_dist_le_mul fun x y => by simpa using e.backward x y
  have l : LipschitzWith (cost X K) (move J.T Z) :=
    h.upper.weaken ((le_max_left _ _).trans le_add_self)
  have r : LipschitzWith (cost X K) (move J.T Z).symm :=
    h.lower.weaken ((le_max_right _ _).trans le_add_self)
  refine ⟨⟨hq,(move J.T Z).trans e.map,f.comp l,?_,?_⟩,rfl⟩
  · exact (r.comp g).weaken (le_of_eq (mul_comm _ _))
  intro x hx
  have hy : move J.T Z x ∈ closure (move J.T Z '' (D : Set (E (n+1)))) := by
    rw [← Homeomorph.image_closure]; exact mem_image_of_mem _ hx
  have ht := e.agrees hy
  simp only [Homeomorph.symm_apply_apply] at ht
  exact ht

end Inner
end RitzPk.FitV9.Tube.Fold
end
