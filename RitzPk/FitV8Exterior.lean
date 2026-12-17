import RitzPk.FitV8Truncate
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8
open RitzMain.Analysis.Sobolev Completion Completion.Public Set Metric Filter
open scoped NNReal Topology
variable {d k q : ℕ} {Ω B : TopologicalSpace.Opens (E d)}
    {hd : 2 ≤ d} {C : StructuralConstants d B} {ell Λ ν : ℝ}
    {F : StrongFamily B k hd .nonnegative C ell Λ ν}
    {G : PolynomialGeometryConstants}

def CompactStage (X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F)
    (b M : ℝ) (j : ℕ) : Prop :=
  ∃ W : E d ≃ₜ E d, EqOn W id (ball 0 b)ᶜ ∧
    EqOn W (X.globalHomeomorphism j) (closure (Ω : Set (E d))) ∧
    EqOn W.symm (X.globalHomeomorphism j).symm
      (closure ((F.stage j).trial.D : Set (E d))) ∧
    W '' (Ω : Set (E d)) = ((F.stage j).trial.D : Set (E d)) ∧
    LipschitzWith 2 W ∧ LipschitzWith 2 W.symm ∧
    (∀ x, dist (W x) x ≤ M*(F.stage j).maximum^(q+1)) ∧
    ∀ x y, dist (W x-x) (W y-y) ≤ M*(F.stage j).maximum^q*dist x y

theorem compact_sharp (hq : 1 ≤ q) (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hd : 2 ≤ d) (G : PolynomialGeometryConstants) :
    ∃ b M : ℝ, 0 < M ∧ ∀ {B : TopologicalSpace.Opens (E d)}
      {k : ℕ} {C : StructuralConstants d B} {ell Λ ν : ℝ}
      {F : StrongFamily B k hd .nonnegative C ell Λ ν}
      (X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F),
      SharpPolynomialRates X G → ∀ᶠ j in atTop, CompactStage X b M j := by
  obtain ⟨b,hb⟩ := (isBounded_iff_subset_closedBall (0 : E d)).mp hΩ.closure
  obtain ⟨a,M,ha,hM,ht⟩ := truncate (d := d) (by omega) G.comparison_pos
  refine ⟨b+1,M,hM,?_⟩
  intro B k C ell Λ ν F X S
  have hv : Tendsto (fun j => (F.stage j).maximum^q) atTop (𝓝 0) := by
    simpa only [zero_pow (by omega : q ≠ 0)] using F.maximumTendsToZero.pow q
  filter_upwards [eventually_ge_atTop 1,hv.eventually (ge_mem_nhds ha),
    F.maximumTendsToZero.eventually (ge_mem_nhds zero_lt_one)] with j hj hj' hj''
  have hp := PolynomialHistory.Twin.thin_maximum_pos X j hj
  obtain ⟨W,ho,he,hl,hi,hm,hr⟩ := ht _ ((F.stage j).maximum^(q+1)) (pow_nonneg hp.le _) hj'
    (pow_nonneg hp.le _) _ (X.transport j).forward (fun x _ => S.displacement j x)
    (fun x _ y _ => S.lipschitz j x y) b 1 hb zero_lt_one
    (by rw [pow_succ]; exact mul_le_mul_of_nonneg_left hj'' (pow_nonneg hp.le _))
  rw [← X.globalMap j] at he
  refine ⟨W,ho,he,?_,?_,hl,hi,hm,hr⟩
  · rw [← X.domainImage j,← Homeomorph.image_closure]
    rintro _ ⟨x,hx,rfl⟩
    rw [Homeomorph.symm_apply_apply,← he hx,Homeomorph.symm_apply_apply]
  · exact (he.mono subset_closure).image_eq.trans (X.domainImage j)

end RitzPk.FitV8
