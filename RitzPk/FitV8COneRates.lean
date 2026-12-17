import RitzPk.FitV8COneNode
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.NodalImage
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentFixed FaithfulLift Set Metric MeasureTheory Filter
open scoped Classical NNReal Topology

variable {d q k : ℕ} {Ω B : TopologicalSpace.Opens (E d)} {hd : 2 ≤ d}
    {C : StructuralConstants d B} {ell Λ ν : ℝ} {F : StrongFamily B k hd .nonnegative C ell Λ ν}
    (X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F)

def SmallPosition : Prop :=
  ∃ R : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
    let h := (F.stage j).maximum
    let D := ((F.stage j).trial.D : Set (E d))
    hausdorffDist (frontier D) (frontier (Ω : Set (E d))) ≤ ε*h ∧
    hausdorffDist (closure D) (closure (Ω : Set (E d))) ≤ ε*h ∧
    ∃ W : E d ≃ₜ E d, EqOn W id (ball 0 R)ᶜ ∧
      EqOn W (X.globalHomeomorphism j) (closure (Ω : Set (E d))) ∧
      EqOn W.symm (X.globalHomeomorphism j).symm (closure D) ∧
      W '' (Ω : Set (E d)) = D ∧ LipschitzWith 2 W ∧ LipschitzWith 2 W.symm ∧
      (∀ x, dist (W x) x ≤ ε*h) ∧ ∀ x y, dist (W x-x) (W y-y) ≤ ε*dist x y

theorem position_limit (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (b : ℕ → ℝ≥0) (hb : Tendsto (fun j => (b j:ℝ)) atTop (𝓝 0))
    (hp : ∀ j x, x ∈ closure (Ω : Set (E d)) →
      dist (X.globalHomeomorphism j x) x ≤ 2*(b j:ℝ)*(F.stage j).maximum)
    (hr : ∀ j x y, dist (X.globalHomeomorphism j x-x) (X.globalHomeomorphism j y-y) ≤
      (b j:ℝ)*dist x y) : SmallPosition X := by
  obtain ⟨r,hr'⟩ := (isBounded_iff_subset_closedBall (0 : E d)).mp hΩ.closure
  obtain ⟨a,M,ha,hM,ht⟩ := FitV8.truncate (d := d) (by omega) (show (0:ℝ)<2 by norm_num)
  refine ⟨r+1,?_⟩
  intro ε he
  have hl : Tendsto (fun j => M*(b j:ℝ)) atTop (𝓝 0) := by simpa using hb.const_mul M
  filter_upwards [eventually_ge_atTop 1,hb.eventually (ge_mem_nhds ha),
    hl.eventually (ge_mem_nhds he),F.maximumTendsToZero.eventually (ge_mem_nhds zero_lt_one)]
    with j hj hj' he' hm
  have hpos := (Twin.thin_maximum_pos X j hj).le
  have hn := (b j).coe_nonneg
  obtain ⟨W,ho,hw,hlim,hback,hv,hs⟩ := ht _ ((b j:ℝ)*(F.stage j).maximum)
    hn hj' (mul_nonneg hn hpos) _ _ (fun x hx => (hp j x hx).trans_eq (mul_assoc _ _ _))
    (fun x _ y _ => (hr j x y).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hn]) dist_nonneg))
    r 1 hr' zero_lt_one (mul_le_mul_of_nonneg_left hm hn)
  have hi := (hw.mono subset_closure).image_eq.trans (X.domainImage j)
  have hv' (x) : dist (W x) x ≤ ε*(F.stage j).maximum := by
    apply (hv x).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right he' hpos
  obtain ⟨h₁,h₂⟩ := boundary_closure_rates W hi (mul_nonneg he.le hpos) hv'
  refine ⟨h₁,h₂,W,ho,hw,?_,hi,hlim,hback,hv',fun x y =>
    (hs x y).trans (mul_le_mul_of_nonneg_right he' dist_nonneg)⟩
  rw [← X.domainImage j,← Homeomorph.image_closure]
  rintro _ ⟨x,hx,rfl⟩
  rw [Homeomorph.symm_apply_apply,← hw hx,Homeomorph.symm_apply_apply]

end RitzPk.Completion.Public.PolynomialHistory.NodalImage
