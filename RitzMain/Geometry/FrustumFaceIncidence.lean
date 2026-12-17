import RitzMain.Geometry.ExposedFaceFrustum

/-!
Actual exposed end faces and shared radial faces of the constructed frusta.

Normalized supports of the original proper exposed faces are constructed by
the checked geometric theorem. Their difference exposes a common radial face;
the positive radial factor makes its zero set exactly the common-face frustum.
The two signs of a normalized support expose the literal prescribed ends.
Empty shared faces and coincident end radii are included. No incidence,
gluing, polyhedral realization, or triangulation is assumed as an input.
-/

set_option autoImplicit false
open Set
open scoped Pointwise

namespace RitzMain.Geometry.Collar
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bounded functional exposes its top level, including an empty level. -/
theorem isExposed_level_of_le (S : Set E) (l : E →L[ℝ] ℝ) (c : ℝ)
    (hbound : ∀ x ∈ S, l x ≤ c) : IsExposed ℝ S {x ∈ S | l x = c} := by
  intro hne
  obtain ⟨w, hwS, hwc⟩ := hne
  refine ⟨l, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hxc⟩
    refine ⟨hx, ?_⟩
    intro y hy
    rw [hxc]
    exact hbound y hy
  · rintro ⟨hx, hmax⟩
    refine ⟨hx, le_antisymm (hbound x hx) ?_⟩
    rw [← hwc]
    exact hmax w hwS

/-- A support equal to one on the original face gives exact bounds and exact
level-set descriptions for both prescribed ends. Equal end radii are allowed. -/
theorem radialFrustum_end_support {G : Set E} (l : E →L[ℝ] ℝ)
    (hlevel : ∀ x ∈ G, l x = 1) {a b : ℝ} (hab : a ≤ b) :
    (∀ z ∈ radialFrustum a b G, (-l) z ≤ -a) ∧
      (∀ z ∈ radialFrustum a b G, l z ≤ b) ∧
      a • G = {z ∈ radialFrustum a b G | (-l) z = -a} ∧
      b • G = {z ∈ radialFrustum a b G | l z = b} := by
  have hlr (r : ℝ) (x : E) (hx : x ∈ G) : l (r • x) = r := by
    rw [map_smul, hlevel x hx, smul_eq_mul, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨r, hr, x, hx, rfl⟩
    change -l (r • x) ≤ -a
    rw [hlr r x hx]
    exact neg_le_neg hr.1
  · rintro _ ⟨r, hr, x, hx, rfl⟩
    rw [hlr r x hx]
    exact hr.2
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨a, ⟨le_rfl, hab⟩, x, hx, rfl⟩, ?_⟩
      change -l (a • x) = -a
      rw [hlr a x hx]
    · rintro ⟨⟨r, _hr, x, hx, rfl⟩, heq⟩
      change -l (r • x) = -a at heq
      rw [hlr r x hx] at heq
      have hra : r = a := neg_injective heq
      subst r
      exact ⟨x, hx, rfl⟩
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨b, ⟨hab, le_rfl⟩, x, hx, rfl⟩, hlr b x hx⟩
    · rintro ⟨⟨r, _hr, x, hx, rfl⟩, heq⟩
      rw [hlr r x hx] at heq
      subst r
      exact ⟨x, hx, rfl⟩

/-- The difference of normalized original supports is nonpositive on the
first frustum and vanishes exactly on the actual common-face frustum. -/
theorem radialFrustum_common_support {P G H : Set E} (lG lH : E →L[ℝ] ℝ)
    (hG : G = {x ∈ P | lG x = 1}) (hH : H = {x ∈ P | lH x = 1})
    (hHbound : ∀ x ∈ P, lH x ≤ 1) {a b : ℝ} (ha : 0 < a) :
    (∀ z ∈ radialFrustum a b G, (lH - lG) z ≤ 0) ∧
      radialFrustum a b (G ∩ H) = {z ∈ radialFrustum a b G | (lH - lG) z = 0} := by
  have hGdata (x : E) (hx : x ∈ G) : x ∈ P ∧ lG x = 1 := by
    rw [hG] at hx
    exact hx
  have hHdata (x : E) (hx : x ∈ H) : x ∈ P ∧ lH x = 1 := by
    rw [hH] at hx
    exact hx
  have hvalue (r : ℝ) (x : E) (hx : x ∈ G) :
      (lH - lG) (r • x) = r * (lH x - 1) := by
    change lH (r • x) - lG (r • x) = _
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, (hGdata x hx).2]
    ring
  constructor
  · rintro _ ⟨r, hr, x, hx, rfl⟩
    rw [hvalue r x hx]
    exact mul_nonpos_of_nonneg_of_nonpos (ha.le.trans hr.1)
      (sub_nonpos.mpr (hHbound x (hGdata x hx).1))
  · ext z
    constructor
    · rintro ⟨r, hr, x, hx, rfl⟩
      refine ⟨⟨r, hr, x, hx.1, rfl⟩, ?_⟩
      rw [hvalue r x hx.1, (hHdata x hx.2).2, sub_self, mul_zero]
    · rintro ⟨⟨r, hr, x, hx, rfl⟩, heq⟩
      rw [hvalue r x hx] at heq
      have hrpos : 0 < r := ha.trans_le hr.1
      have hlHx : lH x = 1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hrpos.ne')
      have hxH : x ∈ H := by
        rw [hH]
        exact ⟨(hGdata x hx).1, hlHx⟩
      exact ⟨r, hr, x, ⟨hx, hxH⟩, rfl⟩

/-- The shared radial face is actually exposed in the first frustum; its
support is constructed from the original two proper exposed faces. -/
theorem proper_exposed_radialFrustum_inter_isExposed_left {P G H : Set E}
    (h0 : (0 : E) ∈ interior P) (hG : IsExposed ℝ P G)
    (hGne : G.Nonempty) (hGproper : G ≠ P) (hH : IsExposed ℝ P H)
    (hHne : H.Nonempty) (hHproper : H ≠ P) {a b : ℝ} (ha : 0 < a) :
    IsExposed ℝ (radialFrustum a b G) (radialFrustum a b (G ∩ H)) := by
  obtain ⟨lG, _hlGne, _hlGbound, hGl⟩ := exists_normalized_exposing_functional h0 hG hGne hGproper
  obtain ⟨lH, _hlHne, hlHbound, hHl⟩ := exists_normalized_exposing_functional h0 hH hHne hHproper
  obtain ⟨hbound, hlevel⟩ := radialFrustum_common_support lG lH hGl hHl hlHbound ha
  rw [hlevel]
  exact isExposed_level_of_le _ (lH - lG) 0 hbound

theorem proper_exposed_radialFrustum_inter_isExposed_right {P G H : Set E}
    (h0 : (0 : E) ∈ interior P) (hG : IsExposed ℝ P G)
    (hGne : G.Nonempty) (hGproper : G ≠ P) (hH : IsExposed ℝ P H)
    (hHne : H.Nonempty) (hHproper : H ≠ P) {a b : ℝ} (ha : 0 < a) :
    IsExposed ℝ (radialFrustum a b H) (radialFrustum a b (G ∩ H)) := by
  have h := proper_exposed_radialFrustum_inter_isExposed_left h0 hH hHne hHproper hG hGne hGproper
    (b := b) ha
  rw [Set.inter_comm] at h
  exact h

theorem proper_exposed_radialFrustum_inter_isExposed {P G H : Set E}
    (h0 : (0 : E) ∈ interior P) (hG : IsExposed ℝ P G)
    (hGne : G.Nonempty) (hGproper : G ≠ P) (hH : IsExposed ℝ P H)
    (hHne : H.Nonempty) (hHproper : H ≠ P) {a b : ℝ} (ha : 0 < a) :
    IsExposed ℝ (radialFrustum a b G) (radialFrustum a b (G ∩ H)) ∧
      IsExposed ℝ (radialFrustum a b H) (radialFrustum a b (G ∩ H)) :=
  ⟨proper_exposed_radialFrustum_inter_isExposed_left h0 hG hGne hGproper hH hHne hHproper ha,
    proper_exposed_radialFrustum_inter_isExposed_right h0 hG hGne hGproper hH hHne hHproper ha⟩

/-- The literal prescribed end sets are exposed; no end subdivision or
end-face incidence witness is supplied. -/
theorem proper_exposed_radialFrustum_ends_isExposed {P G : Set E}
    (h0 : (0 : E) ∈ interior P) (hG : IsExposed ℝ P G)
    (hne : G.Nonempty) (hproper : G ≠ P) {a b : ℝ} (hab : a ≤ b) :
    IsExposed ℝ (radialFrustum a b G) (a • G) ∧
      IsExposed ℝ (radialFrustum a b G) (b • G) := by
  obtain ⟨l, _hlne, _hlbound, hl⟩ := exists_normalized_exposing_functional h0 hG hne hproper
  have hlevel : ∀ x ∈ G, l x = 1 := by
    intro x hx
    rw [hl] at hx
    exact hx.2
  obtain ⟨hinner, houter, hinnerSet, houterSet⟩ := radialFrustum_end_support l hlevel hab
  constructor
  · rw [hinnerSet]
    exact isExposed_level_of_le _ (-l) (-a) hinner
  · rw [houterSet]
    exact isExposed_level_of_le _ l b houter

theorem proper_exposed_radialFrustum_inner_end_isExposed {P G : Set E}
    (h0 : (0 : E) ∈ interior P) (hG : IsExposed ℝ P G)
    (hne : G.Nonempty) (hproper : G ≠ P) {a b : ℝ} (hab : a ≤ b) :
    IsExposed ℝ (radialFrustum a b G) (a • G) :=
  (proper_exposed_radialFrustum_ends_isExposed h0 hG hne hproper hab).1

theorem proper_exposed_radialFrustum_outer_end_isExposed {P G : Set E}
    (h0 : (0 : E) ∈ interior P) (hG : IsExposed ℝ P G)
    (hne : G.Nonempty) (hproper : G ≠ P) {a b : ℝ} (hab : a ≤ b) :
    IsExposed ℝ (radialFrustum a b G) (b • G) :=
  (proper_exposed_radialFrustum_ends_isExposed h0 hG hne hproper hab).2

/-- The actual geometric intersection of the two frusta is an exposed face
of each of them, with the empty-intersection case included. -/
theorem proper_exposed_frustum_intersection_isExposed {P G H : Set E}
    (hP : Convex ℝ P) (h0 : (0 : E) ∈ interior P) (hG : IsExposed ℝ P G)
    (hGne : G.Nonempty) (hGproper : G ≠ P) (hH : IsExposed ℝ P H)
    (hHne : H.Nonempty) (hHproper : H ≠ P) {a b : ℝ} (ha : 0 < a) :
    IsExposed ℝ (radialFrustum a b G) (radialFrustum a b G ∩ radialFrustum a b H) ∧
      IsExposed ℝ (radialFrustum a b H) (radialFrustum a b G ∩ radialFrustum a b H) := by
  simpa only [proper_exposed_radialFrustum_inter hP h0 hG hH hGproper hHproper ha] using
    proper_exposed_radialFrustum_inter_isExposed h0 hG hGne hGproper hH hHne hHproper (b := b) ha

end
end RitzMain.Geometry.Collar
