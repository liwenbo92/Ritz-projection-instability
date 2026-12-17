import RitzPk.Completion.Core.Domains

/-!
# Uniform distance below a Lipschitz graph in flow coordinates

A vertical deficit controls the distance to every graph point, including
points on other components of the base. Only the lower metric estimate
for the flow enters the bound. The core has its own positive separation.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev Set Metric
open scoped NNReal

variable {d : ℕ} {K : Set (E d)} {F : E d × ℝ → E d} {f : E d → ℝ}
  {a R L δ : ℝ} {C : ℝ≥0}

theorem height_gap_distance (hK : K.Nonempty) (hL : 0 < L)
    (hF : ∀ x ∈ K ×ˢ Icc (-a) R, ∀ y ∈ K ×ˢ Icc (-a) R,
      dist x y / L ≤ dist (F x) (F y))
    (hf : LipschitzOnWith C f K) (hr : ∀ p ∈ K, f p ∈ Icc (-a) R)
    {y : E d × ℝ} (hy : y ∈ K ×ˢ Icc (-a) R) (hgap : y.2 ≤ f y.1 - δ) :
    δ / ((1+(C:ℝ))*L) ≤ infDist (F y) ((fun z => F (z,f z)) '' K) := by
  have hne : ((fun z => F (z,f z)) '' K).Nonempty := hK.image _
  apply (le_infDist hne).mpr
  rintro _ ⟨z,hz,rfl⟩
  have hp : dist y.1 z ≤ dist y (z,f z) := by
    rw [Prod.dist_eq]
    exact le_max_left _ _
  have ht : f z - y.2 ≤ dist y (z,f z) := by
    calc
      _ ≤ |f z - y.2| := le_abs_self _
      _ = dist y.2 (f z) := by rw [dist_comm,Real.dist_eq]
      _ ≤ _ := by rw [Prod.dist_eq]; exact le_max_right _ _
  have hdiff : f y.1 - f z ≤ (C:ℝ)*dist y (z,f z) := by
    have h := (hf.dist_le_mul y.1 hy.1 z hz).trans
      (mul_le_mul_of_nonneg_left hp C.coe_nonneg)
    rw [Real.dist_eq] at h
    exact (le_abs_self _).trans h
  rw [← div_div]
  apply le_trans _ (hF y hy (z,f z) ⟨hz,hr z hz⟩)
  apply div_le_div_of_nonneg_right _ hL.le
  apply (div_le_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one C.coe_nonneg)).mpr
  calc
    δ ≤ (f z - y.2) + (f y.1 - f z) := by linarith only [hgap]
    _ ≤ dist y (z,f z) + (C:ℝ)*dist y (z,f z) := add_le_add ht hdiff
    _ = _ := by ring

/-- A compact core disjoint from a nonempty closed boundary has a
positive uniform distance even if the core is empty. -/
theorem height_core_separation {U B : Set (E d)} (hU : IsCompact U)
    (hB : IsClosed B) (hne : B.Nonempty) (hsep : ∀ x ∈ U, x ∉ B) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ U, r ≤ infDist x B := by
  obtain ⟨r,hr,hmin⟩ := hU.exists_forall_le'
    (continuous_infDist_pt B).continuousOn
    (fun x hx => (hB.notMem_iff_infDist_pos hne).mp (hsep x hx))
  exact ⟨r,hr,hmin⟩

/-- Use the same distance function on the core and the closed trimmed
flow cylinder. This also applies when a point has both descriptions. -/
theorem height_gap_with_core (hK : K.Nonempty) (hL : 0 < L)
    (hF : ∀ x ∈ K ×ˢ Icc (-a) R, ∀ y ∈ K ×ˢ Icc (-a) R,
      dist x y / L ≤ dist (F x) (F y))
    (hf : LipschitzOnWith C f K) (hr : ∀ p ∈ K, f p ∈ Icc (-a) R)
    {U : Set (E d)} {r : ℝ}
    (hcore : ∀ x ∈ U, r ≤ infDist x ((fun z => F (z,f z)) '' K))
    {x : E d} (hx : x ∈ U ∪ F '' {y | y ∈ K ×ˢ Icc (-a) R ∧ y.2 ≤ f y.1 - δ}) :
    min r (δ / ((1+(C:ℝ))*L)) ≤ infDist x ((fun z => F (z,f z)) '' K) := by
  rcases hx with hx | ⟨y,hy,rfl⟩
  · exact (min_le_left _ _).trans (hcore x hx)
  · exact (min_le_right _ _).trans (height_gap_distance hK hL hF hf hr hy.1 hy.2)

end RitzPk.Completion.Geometry
