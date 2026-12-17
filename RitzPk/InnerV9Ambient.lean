import RitzPk.InnerV9Global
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

theorem moved (Z : Height X K) {a : ℝ} (ha : 0 < a)
    (hz : ∀ p ∈ Inter.edge X, |Z.z p-X.b p| ≤ a) (x : E (n+1)) :
    dist (move J.T Z x) x ≤ a * X.A.L := by
  obtain ⟨y,rfl⟩ := (J.full (actual X)).surjective x
  have h : move J.T Z (J.full (actual X) y) = J.full Z y :=
    congrArg (J.full Z) ((J.full (actual X)).symm_apply_apply y)
  rw [h]
  by_cases hy : y ∈ band X.B
  · obtain ⟨p,hp,s,hs,rfl⟩ := hy
    rw [J.prism Z hp hs,J.prism (actual X) hp hs,dist_add_right]
    apply (X.A.ray_dist_time _ _ _).trans
    apply mul_le_mul_of_nonneg_right _ X.A.L_pos.le
    change |s+X.W.χ s*Z.z p-(s+X.W.χ s*X.b p)| ≤ a
    rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (X.W.range s)).trans (hz p hp)
  change dist (J.T (Z.lift y)) (J.T ((actual X).lift y)) ≤ _
  rw [Z.off hy,(actual X).off hy,dist_self]
  exact (mul_pos ha X.A.L_pos).le

def Repair (U : FixedRealization D) (q : ℕ) (P : E (n+1) ≃ₜ E (n+1)) (C : ℝ) (j : ℕ) (L : ℝ≥0) :=
  SecantAmbient.Extension (closure (P '' (D : Set (E (n+1)))))
    (fun x => NodalImage.nodal U.mesh q (P.symm x)) C (dyadic j) L

theorem repair (hq : 0 < q)
    (hl : HasOneSidedLipschitzBoundary (D : Set (E (n+1))))
    (hb : Bornology.IsBounded (D : Set (E (n+1)))) {b C : ℝ} (hC : 0 < C) (hb' : 0 < b)
    (T L : ℝ≥0) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ j in atTop, ∀ (U : FixedRealization D) (P : E (n+1) ≃ₜ E (n+1)),
      U.mesh.maxDiameter ≤ b * dyadic j → CellComparison U q P C (dyadic j) →
      LipschitzWith T P.symm → Nonempty (Repair U q P A j L) := by
  obtain ⟨A,hA,h⟩ := global_estimate hq hl hb hC hb'
  obtain ⟨B,δ,hB,hδ,hx⟩ := SecantAmbient.exists_uniform (d:=n+1) (by omega)
    (A*(1+T)) (by positivity) L
  refine ⟨B,hB,?_⟩
  filter_upwards [dyadic_tendsto_zero.eventually (gt_mem_nhds hδ)] with j hj
  intro U P hs hd hi
  obtain ⟨hv,hf⟩ := h U P j hs hd
  refine hx _ (dyadic_pos j).le hj.le _ _ ?_ ?_
  · rw [← P.image_closure]
    rintro _ ⟨x,hx,rfl⟩
    rw [P.symm_apply_apply,dist_eq_norm]
    exact (hv _ hx).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hA.le (le_add_of_nonneg_right T.coe_nonneg)) (sq_nonneg _))
  rw [← P.image_closure]
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [P.symm_apply_apply,P.symm_apply_apply]
  have he := hi.dist_le_mul (P x) (P y)
  rw [P.symm_apply_apply,P.symm_apply_apply] at he
  have hj' := dyadic_pos j
  refine (hf _ hx _ hy).trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans ?_)
  have hh : 0 ≤ A*dyadic j*dist (P x) (P y) := by positivity
  nlinarith only [hh]

end Inner
end RitzPk.FitV9.Tube.Fold
end
