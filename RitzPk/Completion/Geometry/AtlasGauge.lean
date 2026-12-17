import RitzPk.Completion.Geometry.AtlasField
import RitzPk.Completion.Geometry.SignedGauge

/-!
# Uniform finite differences in one smooth transverse field

All coefficients are evaluated at x. The evaluation point y may differ
from x. During the telescope the active axes are tested at partial sums
starting at y, with room in both the ambient ball and the signed strip.
This works at corners and on either side of the actual frontier.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.P18
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open scoped NNReal Topology Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

namespace FiniteAtlas
variable (A : FiniteAtlas Ω)

include A in
theorem complement_nonempty : ((Ω : Set (E d))ᶜ).Nonempty := by
  obtain ⟨q,_⟩ := A.centers_nonempty
  exact ⟨q.val, fun h => q.property.2 (mem_interior_iff_mem_nhds.mpr (Ω.isOpen.mem_nhds h))⟩

/-- At a partial sum the signed strip bound is still valid. -/
theorem strip_bound (hl : LipschitzWith 2 (signed Ω))
    {x p : E d} (hx : |signed Ω x| ≤ A.margin) (hp : dist p x ≤ A.radius/64) :
    |signed Ω p| ≤ A.radius/16 := by
  have hd : |signed Ω p - signed Ω x| ≤ 2 * dist p x := by
    simpa only [Real.dist_eq,NNReal.coe_ofNat] using hl.dist_le_mul p x
  have htri : |signed Ω p| ≤ |signed Ω p - signed Ω x| + |signed Ω x| := by
    simpa only [sub_add_cancel] using abs_add_le (signed Ω p - signed Ω x) (signed Ω x)
  linarith [A.margin_le,A.radius_pos]

/-- An inactive chart contributes zero, even when the partial sum lies
outside its chart ball. -/
theorem axis_step (hl : LipschitzWith 2 (signed Ω))
    {x p : E d} (hx : |signed Ω x| ≤ A.margin) (hp : dist p x ≤ A.radius/64)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ A.margin) (i : A.Index) :
    coneAperture A.slope * (t * A.weight i x) ≤
      signed Ω (p + (t * A.weight i x) • A.direction i) - signed Ω p := by
  by_cases h : A.weight i x = 0
  · simp [h]
  have hb : dist p i.val.val ≤ (A.chart i.val i.property).radius/2 := by
    rw [A.chart_radius]
    linarith [A.weight_support i h,dist_triangle p x i.val.val,A.radius_pos]
  have hs : |signed Ω p| ≤ (A.chart i.val i.property).radius/16 := by
    rw [A.chart_radius]
    exact A.strip_bound hl hx hp
  have ht₀ : 0 ≤ t * A.weight i x := mul_nonneg ht (A.weight i).nonneg
  have ht₁ : t * A.weight i x ≤ (A.chart i.val i.property).radius/16 := by
    rw [A.chart_radius]
    exact (mul_le_of_le_one_right ht (A.weight i).le_one).trans
      (by linarith [A.margin_le,A.radius_pos])
  exact signed_increase (A.chart i.val i.property) (A.chart_lipschitz i.val i.property)
    p hb hs (t * A.weight i x) ht₀ ht₁

/-- The same fixed margin controls all finite partial sums, for every
order of insertion. The total number of fixed charts is sufficient. -/
theorem partial_gain (hl : LipschitzWith 2 (signed Ω))
    {x y : E d} (hx : |signed Ω x| ≤ A.margin) (hy : dist y x ≤ A.margin)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ A.margin) (s : Finset A.Index) :
    coneAperture A.slope * t * (∑ i ∈ s, A.weight i x) ≤
      signed Ω (y + t • A.axisSum s x) - signed Ω y := by
  induction s using Finset.induction_on with
  | empty => simp [axisSum]
  | @insert i s hi ih =>
    let p := y + t • A.axisSum s x
    have hp : dist p x ≤ A.radius/64 := A.partial_near hy ht ht' s
    have step := A.axis_step hl hx hp ht ht' i
    have hs : A.axisSum (insert i s) x = A.term i x + A.axisSum s x := by
      simp only [axisSum,Finset.sum_insert hi]
    have he : y + t • A.axisSum (insert i s) x = p + (t * A.weight i x) • A.direction i := by
      rw [hs,term,smul_add,smul_smul]
      dsimp only [p]
      abel
    rw [he,Finset.sum_insert hi]
    calc
      _ = coneAperture A.slope * (t * A.weight i x) +
          coneAperture A.slope * t * (∑ j ∈ s, A.weight j x) := by ring
      _ ≤ (signed Ω (p + (t * A.weight i x) • A.direction i) - signed Ω p) +
          (signed Ω p - signed Ω y) := add_le_add step ih
      _ = _ := by ring

theorem field_increase (hne : (Ω : Set (E d)).Nonempty)
    (hl : LipschitzWith 2 (signed Ω))
    (x : E d) (hx : |signed Ω x| ≤ A.margin) (y : E d) (hy : dist y x ≤ A.margin)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ A.margin) :
    coneAperture A.slope * t ≤ signed Ω (y + t • A.vectorField x) - signed Ω y := by
  obtain ⟨z,hz,hxz⟩ := signed_small_near hne A.complement_nonempty x
  have hmass := A.weight_mass hz (show dist x z ≤ A.radius/16 by
    linarith [A.margin_le,A.radius_pos])
  exact (le_mul_of_one_le_right (mul_nonneg (coneAperture_pos A.slope).le ht) hmass).trans
    (A.partial_gain hl hx hy ht ht' Finset.univ)

end FiniteAtlas

/-- All constants and both maps come from the fixed domain. The scalar
map is the actual signed distance difference, including off the strip. -/
theorem roughGauge_signed_exists (hd : 0 < d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (hLip : HasOneSidedLipschitzBoundary (Ω : Set (E d))) :
    ∃ G : RoughGauge Ω, G.f = signed Ω := by
  obtain ⟨A⟩ := finiteAtlas_exists hd hΩ hne hLip
  obtain ⟨hl,hi,he⟩ := signed_datum Ω hne A.complement_nonempty
  obtain ⟨L,hL,hv,hb⟩ := A.field_bounds
  exact ⟨{
    f := signed Ω
    lip := hl
    inside := hi
    edge := he
    V := A.vectorField
    smooth := A.field_smooth
    L := L
    L_one := hL
    vector_lip := hv
    size := hb
    c := coneAperture A.slope
    c_pos := coneAperture_pos A.slope
    c_le := coneAperture_le_one A.slope
    r := A.margin
    r_pos := A.margin_pos
    increase := A.field_increase hne hl },rfl⟩

theorem roughGauge_exists (hd : 0 < d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (hLip : HasOneSidedLipschitzBoundary (Ω : Set (E d))) :
    Nonempty (RoughGauge Ω) := by
  obtain ⟨G,_⟩ := roughGauge_signed_exists hd hΩ hne hLip
  exact ⟨G⟩

end RitzPk.Completion.Geometry.P18
