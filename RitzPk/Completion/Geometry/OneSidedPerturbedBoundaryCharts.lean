import RitzPk.Completion.Geometry.PieceNormalBoundaryPaths

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.OneSided
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric InnerProductSpace
open scoped Topology NNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- The inherited continuous-graph proof applies before any metric or
triangulation construction.  The actual open set is retained. -/
theorem regular_open
    (hLip : HasOneSidedLipschitzBoundary (Ω : Set (E d))) :
    interior (closure (Ω : Set (E d))) = (Ω : Set (E d)) := by
  apply regular_open_of_boundaryGraphs Ω.isOpen
  intro z hz
  obtain ⟨G, _, _⟩ := hLip z hz
  exact ⟨G⟩

/-- Constants are selected before the displacement and its whole isotopy.
Both the one-sided membership test and the actual frontier equality hold
on a fixed cylinder at every image-boundary point.  No derivative of the
original boundary height, finite mesh, or global parametrization is an
input. -/
theorem exists_uniform_ambientHomeomorph_boundaryCharts
    [Nontrivial (E d)]
    (hLip : HasOneSidedLipschitzBoundary (Ω : Set (E d)))
    (hcompact : IsCompact (closure (Ω : Set (E d)))) :
    ∃ (R : ℝ) (M κ : ℝ≥0), 0 < R ∧ 0 < κ ∧ κ < 1 ∧
      ∀ {e : E d → E d} {k : ℝ≥0} (he : LipschitzWith k e) (hk : k < 1),
        k ≤ κ → ∀ θ : IsotopyTime,
          let F := ambientHomeomorph he hk θ
          ∀ y ∈ frontier (F '' (Ω : Set (E d))),
            ∃ H : BoundaryGraph (F '' (Ω : Set (E d))) y,
              H.radius = R ∧ LipschitzWith M H.height ∧
                ∀ x : E d,
                  ‖tangentProjection H.axis H.axis_unit (x - y)‖ < R / 2 →
                  |inner ℝ H.axis (x - y)| < R / 2 →
                  (x ∈ F '' (Ω : Set (E d)) ↔
                    inner ℝ H.axis (x - y) < H.height (tangentPart H.axis (x - y))) ∧
                  (x ∈ frontier (F '' (Ω : Set (E d))) ↔
                    inner ℝ H.axis (x - y) = H.height (tangentPart H.axis (x - y))) := by
  have hfront : IsCompact (frontier (Ω : Set (E d))) :=
    hcompact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨R₀, M₀, hR₀, hCharts⟩ :=
    PieceNormal.exists_uniform_lipschitz_boundaryGraphs hLip hfront
  let C := graphParameterFactor M₀
  let κ : ℝ≥0 := (2 * C)⁻¹
  have hC : (1 : ℝ) ≤ (C : ℝ) := one_le_graphParameterFactor M₀
  have hCpos : 0 < (C : ℝ) := zero_lt_one.trans_le hC
  have hκ : (κ : ℝ) = 1 / (2 * (C : ℝ)) := by
    simp [κ, one_div]
  have hκpos : 0 < κ := by
    change 0 < (κ : ℝ)
    rw [hκ]
    positivity
  have hκhalf : (κ : ℝ) ≤ 1 / 2 := by
    rw [hκ]
    apply (div_le_iff₀ (mul_pos (by norm_num) hCpos)).mpr
    linarith
  have hκlt : κ < 1 := show (κ : ℝ) < 1 from hκhalf.trans_lt (by norm_num)
  refine ⟨R₀ / 2, 4 * C, κ, half_pos hR₀, hκpos, hκlt, ?_⟩
  intro e k he hk hkκ θ F y hy
  change y ∈ frontier (F '' (Ω : Set (E d))) at hy
  rw [← F.image_frontier] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  have hkhalf : (k : ℝ) ≤ 1 / 2 :=
    (show (k : ℝ) ≤ (κ : ℝ) from hkκ).trans hκhalf
  have hkChalf : (k : ℝ) * (C : ℝ) ≤ 1 / 2 := calc
    _ ≤ (κ : ℝ) * (C : ℝ) := mul_le_mul_of_nonneg_right hkκ hCpos.le
    _ = _ := by rw [hκ]; field_simp [hCpos.ne']
  have hsmall : k * C < 1 := by
    exact_mod_cast hkChalf.trans_lt (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨G, hGR, hGM⟩ := hCharts z hz
  obtain ⟨H, _, hHR, hHM⟩ := G.exists_ambientHomeomorph_chart hGM he hk hsmall θ
  have hRadius : R₀ / 2 ≤ H.radius := by
    rw [hHR, hGR]
    calc
      R₀ / 2 = (1 / 2 : ℝ) * R₀ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hR₀.le
  have hK : ((1 + k) * C) * (1 - k * C)⁻¹ ≤ 4 * C := by
    change (↑(((1 + k) * C) * (1 - k * C)⁻¹) : ℝ) ≤ (↑(4 * C) : ℝ)
    simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, NNReal.coe_inv,
      NNReal.coe_sub hsmall.le, NNReal.coe_ofNat]
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (by linarith : 0 < 1 - (k : ℝ) * (C : ℝ))).mpr
    calc
      _ ≤ 2 * (C : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hCpos.le
      _ = (4 * (C : ℝ)) * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  let H' := H.restrictRadius (R₀ / 2) (half_pos hR₀) hRadius
  have hHLip : LipschitzWith (4 * C) H'.height := hHM.weaken hK
  refine ⟨H', rfl, hHLip, fun x ht hv => ?_⟩
  have hImage : IsOpen (F '' (Ω : Set (E d))) := F.isOpenMap _ Ω.isOpen
  exact H'.mem_frontier_iff_small_cylinder hImage hHLip ht hv

/-- A small-displacement stability consequence with the exact original
one-sided Lipschitz predicate.  The quantitative chart theorem above
also retains a common radius and slope, which this corollary forgets. -/
theorem exists_ambientHomeomorph_preserves_oneSided
    [Nontrivial (E d)]
    (hLip : HasOneSidedLipschitzBoundary (Ω : Set (E d)))
    (hcompact : IsCompact (closure (Ω : Set (E d)))) :
    ∃ κ : ℝ≥0, 0 < κ ∧ κ < 1 ∧
      ∀ {e : E d → E d} {k : ℝ≥0} (he : LipschitzWith k e) (hk : k < 1),
        k ≤ κ → ∀ θ : IsotopyTime,
          HasOneSidedLipschitzBoundary
            (ambientHomeomorph he hk θ '' (Ω : Set (E d))) := by
  obtain ⟨R, M, κ, hR, hκ, hκ1, hcharts⟩ :=
    exists_uniform_ambientHomeomorph_boundaryCharts hLip hcompact
  refine ⟨κ, hκ, hκ1, ?_⟩
  intro e k he hk hkκ θ y hy
  obtain ⟨H, _, hH, _⟩ := hcharts he hk hkκ θ y hy
  exact ⟨H, M, hH.lipschitzOnWith⟩

end RitzPk.Completion.Geometry.OneSided
