import RitzMain.Realization.PerturbedBoundaryGraph
import RitzMain.Realization.BoundaryChartRecentering

/-! Compactness gives uniform chart data before the small ambient displacement
and its time are chosen. The output charts are for the actual image domain. -/

set_option autoImplicit false
noncomputable section
open Set Metric InnerProductSpace
open scoped NNReal

namespace RitzMain.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Set E}

def BoundaryGraph.restrictRadius {z : E} (G : BoundaryGraph Ω z)
    (r : ℝ) (hr : 0 < r) (hR : r ≤ G.radius) : BoundaryGraph Ω z :=
  { G with
    radius := r
    radius_pos := hr
    mem_iff := fun x hx => G.mem_iff x (ball_subset_ball hR hx) }

theorem BoundaryGraph.mem_frontier_iff_small_cylinder {z : E} (G : BoundaryGraph Ω z)
    (hΩ : IsOpen Ω) {M : ℝ≥0} (hG : LipschitzWith M G.height) {x : E}
    (ht : ‖tangentProjection G.axis G.axis_unit (x - z)‖ < G.radius / 2)
    (hv : |inner ℝ G.axis (x - z)| < G.radius / 2) :
    (x ∈ Ω ↔ inner ℝ G.axis (x - z) < G.height (tangentPart G.axis (x - z))) ∧
    (x ∈ frontier Ω ↔ inner ℝ G.axis (x - z) = G.height (tangentPart G.axis (x - z))) := by
  have hnorm := norm_add_le (tangentProjection G.axis G.axis_unit (x - z) : E)
    ((inner ℝ G.axis (x - z)) • G.axis)
  rw [tangentProjection_add_normal] at hnorm
  have hsum : ‖x - z‖ ≤ ‖tangentProjection G.axis G.axis_unit (x - z)‖ +
      |inner ℝ G.axis (x - z)| := by
    change ‖x - z‖ ≤ ‖(tangentProjection G.axis G.axis_unit (x - z) : E)‖ +
      |inner ℝ G.axis (x - z)|
    simpa only [norm_smul, Real.norm_eq_abs, G.axis_unit, mul_one] using hnorm
  have hx : x ∈ ball z G.radius := by
    rw [mem_ball, dist_eq_norm]
    linarith
  exact ⟨G.mem_iff x hx, G.frontier_iff_eq hΩ hG hx⟩

theorem HasOneSidedC2Boundary.exists_uniform_lipschitz_boundaryGraphs
    (hC2 : HasOneSidedC2Boundary Ω) (hΩ : IsOpen Ω)
    (hcompact : IsCompact (frontier Ω)) :
    ∃ (R : ℝ) (M : ℝ≥0), 0 < R ∧ ∀ z ∈ frontier Ω,
      ∃ G : BoundaryGraph Ω z, G.radius = R ∧ LipschitzWith M G.height := by
  classical
  rcases eq_empty_or_nonempty (frontier Ω) with hEmpty | hNonempty
  · refine ⟨1, 0, zero_lt_one, fun z hz => ?_⟩
    rw [hEmpty] at hz
    exact (notMem_empty _ hz).elim
  choose G K hK using fun z : frontier Ω => hC2.exists_lipschitz_boundaryGraph z.property
  let U (z : frontier Ω) := ball (z : E) ((G z).radius / 2)
  have hcover : frontier Ω ⊆ ⋃ z, U z := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (G ⟨x, hx⟩).radius_pos)⟩
  obtain ⟨s, hs⟩ := hcompact.elim_finite_subcover U (fun _ => isOpen_ball) hcover
  have hsN : s.Nonempty := by
    obtain ⟨x, hx⟩ := hNonempty
    obtain ⟨z, hz⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨hzs, _⟩ := mem_iUnion.mp hz
    exact ⟨z, hzs⟩
  let R := s.inf' hsN (fun z => (G z).radius / 2)
  have hR : 0 < R :=
    (Finset.lt_inf'_iff hsN (f := fun z => (G z).radius / 2)).mpr (fun z _ => half_pos (G z).radius_pos)
  refine ⟨R, s.sup K, hR, fun x hx => ?_⟩
  obtain ⟨z, hz⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨hzs, hUx⟩ := mem_iUnion.mp hz
  obtain ⟨H, _, hHr, hH⟩ := (G z).exists_lipschitz_recentered hΩ (hK z) hx hUx
  have hRle : R ≤ H.radius := by
    rw [hHr]
    exact Finset.inf'_le (fun z => (G z).radius / 2) hzs
  exact ⟨H.restrictRadius R hR hRle, rfl, hH.weaken (Finset.le_sup hzs)⟩

variable [CompleteSpace E] [Nontrivial E]

/-- Both the subgraph relation and the frontier equality hold on a fixed
cylinder at every boundary point of the actual image. Compactness enters
before the displacement and the whole isotopy are quantified. -/
theorem HasOneSidedC2Boundary.exists_uniform_ambientHomeomorph_boundaryCharts
    (hC2 : HasOneSidedC2Boundary Ω) (hΩ : IsOpen Ω)
    (hcompact : IsCompact (closure Ω)) :
    ∃ (R : ℝ) (M κ : ℝ≥0), 0 < R ∧ 0 < κ ∧ κ < 1 ∧
      ∀ {e : E → E} {k : ℝ≥0} (he : LipschitzWith k e) (hk : k < 1), k ≤ κ →
        ∀ θ : IsotopyTime,
          let F := ambientHomeomorph he hk θ
          ∀ y ∈ frontier (F '' Ω), ∃ H : BoundaryGraph (F '' Ω) y,
            H.radius = R ∧ LipschitzWith M H.height ∧
              ∀ x : E, ‖tangentProjection H.axis H.axis_unit (x - y)‖ < R / 2 →
                |inner ℝ H.axis (x - y)| < R / 2 →
                (x ∈ F '' Ω ↔ inner ℝ H.axis (x - y) < H.height (tangentPart H.axis (x - y))) ∧
                (x ∈ frontier (F '' Ω) ↔
                  inner ℝ H.axis (x - y) = H.height (tangentPart H.axis (x - y))) := by
  have hfront : IsCompact (frontier Ω) :=
    hcompact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨R₀, M₀, hR₀, hCharts⟩ := hC2.exists_uniform_lipschitz_boundaryGraphs hΩ hfront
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
  change y ∈ frontier (F '' Ω) at hy
  rw [← F.image_frontier] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  have hkhalf : (k : ℝ) ≤ 1 / 2 := (show (k : ℝ) ≤ (κ : ℝ) from hkκ).trans hκhalf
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
  have hLip : LipschitzWith (4 * C) H'.height := hHM.weaken hK
  refine ⟨H', rfl, hLip, fun x ht hv => ?_⟩
  have hImage : IsOpen (F '' Ω) := F.isOpenMap _ hΩ
  exact H'.mem_frontier_iff_small_cylinder hImage hLip ht hv

end RitzMain.Geometry
