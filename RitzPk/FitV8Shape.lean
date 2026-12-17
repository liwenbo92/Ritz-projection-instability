import RitzPk.FitV8Address
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8.Step
open RitzMain.Geometry RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
open RitzMain.Analysis.ScaleSelection Completion.Geometry Completion.Geometry.Chamber
open Completion.Geometry.Transition (Mesh Cell)
open Set Metric
open scoped NNReal Classical
variable {d a b : ℕ} {K : Mesh d} {s t : Finset (Point d)}

theorem distortion [NeZero d] {g : Point d → Point d} (hg : LipschitzWith (1/2) g)
    (s : Finset (Point d)) (hn : (hull s).Nonempty) :
    let S := hull s
    let T := move g '' S
    diam T ≤ 2 * diam S ∧ diam S ≤ 2 * diam T ∧
      physicalInradius S ≤ 2 * physicalInradius T := by
  let S := hull s
  let T := move g '' S
  have hb : Bornology.IsBounded S := (s.finite_toSet.isCompact_convexHull ℝ).isBounded
  have ht : Bornology.IsBounded T :=
    ((s.finite_toSet.isCompact_convexHull ℝ).image (continuous_id.add hg.continuous)).isBounded
  refine ⟨?_,?_,?_⟩
  · apply diam_le_of_forall_dist_le (mul_nonneg (by norm_num) diam_nonneg)
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact (stretch hg x y).1.trans (mul_le_mul_of_nonneg_left
      (dist_le_diam_of_mem hb hx hy) (by norm_num))
  · apply diam_le_of_forall_dist_le (mul_nonneg (by norm_num) diam_nonneg)
    intro x hx y hy
    exact (stretch hg x y).2.trans (mul_le_mul_of_nonneg_left
      (dist_le_diam_of_mem ht (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)) (by norm_num))
  · apply csSup_le ⟨0,zero_mem_inscribedRadii hn⟩
    rintro r ⟨hr,x,hx⟩
    have hi : closedBall (move g x) (r/2) ⊆ T := by
      intro z hz
      obtain ⟨y,rfl⟩ := move_onto hg z
      exact ⟨y,hx (mem_closedBall.mpr (by linarith [mem_closedBall.mp hz,(stretch hg y x).2])),rfl⟩
    change r ≤ 2 * physicalInradius T
    linarith [le_physicalInradius_of_closedBall ht (show 0 ≤ r/2 by positivity) hi]

def Bound (a b : ℕ) (M : ℝ) (K : Mesh d) : Prop :=
  ∀ s ∈ full K, dyadic b * M⁻¹ ≤ physicalInradius (hull s) ∧
    dyadic b * M⁻¹ ≤ diam (hull s) ∧ diam (hull s) ≤ dyadic a * M ∧
    diam (hull s) / physicalInradius (hull s) ≤ M^2

theorem initial_shape (d : ℕ) [NeZero d] :
    ∃ M : ℝ, 0 < M ∧ ∀ a b (K : Mesh d), Filling a b K → Bound a b M K := by
  obtain ⟨M,hM,h⟩ := uniform_bounds (ContinuousLinearEquiv.refl ℝ (Point d))
  refine ⟨M,hM,?_⟩
  intro a b K H s hs
  simpa [Transition.carrier,hull] using h a b K H s hs.1 hs.2

theorem push_shape [NeZero d] {g : Point d → Point d} (hg : LipschitzWith (1/2) g)
    (H : OnCells K g) {M : ℝ} (hm : 0 < M) (hb : Bound a b M K) :
    Bound a b (2*M) (deform hg H) := by
  rintro _ ⟨⟨s,hs,rfl⟩,hc⟩
  change (s.image (move g)).card = d+1 at hc
  rw [Finset.card_image_of_injective _ (move_inj hg)] at hc
  obtain ⟨hr,hl,hu,hq⟩ := hb s ⟨hs,hc⟩
  have hn : (hull s).Nonempty :=
    (show (s : Cell d).Nonempty from K.nonempty_of_mem_faces hs).mono (subset_convexHull ℝ _)
  obtain ⟨hx,hy,hz⟩ := distortion hg s hn
  have hp : 0 < physicalInradius (hull s) :=
    lt_of_lt_of_le (mul_pos (dyadic_pos b) (inv_pos.mpr hm)) hr
  have ht : 0 < physicalInradius (move g '' hull s) := by linarith
  dsimp only
  rw [(H.image hs).1,show dyadic b * (2*M)⁻¹ = dyadic b * M⁻¹ / 2 by ring]
  refine ⟨by linarith,by linarith,by linarith,?_⟩
  rw [div_le_iff₀ ht]
  linarith [(div_le_iff₀ hp).mp hq,mul_le_mul_of_nonneg_left hz (sq_nonneg M)]

end RitzPk.FitV8.Step
