import RitzPk.LabelExtensionSeparation
import RitzMain.Realization.EnclosingDyadicGrid

/-! A finite list of affine minorants. Slopes are cut from one polytope
depending only on the ambient dimension. The intercept is fixed by
contact with a vertex of the graph piece. -/

noncomputable section
set_option autoImplicit false

namespace RitzPk.LabelExtension

open RitzMain.Analysis.Sobolev RitzMain.Geometry.Collar Set Metric InnerProductSpace
open AffineExpressions
open scoped RealInnerProductSpace NNReal Classical

variable {d : ℕ}

/-- The slope polytope is fixed without any information about the graph. -/
theorem slope_polytope (d : ℕ) :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∃ Q : Finset (E d),
      (∀ a : E d, ‖a‖ ≤ 1 → a ∈ convexHull ℝ (Q : Set (E d))) ∧
      ∀ a ∈ convexHull ℝ (Q : Set (E d)), ‖a‖ ≤ (C : ℝ) := by
  obtain ⟨b, hb⟩ := exists_simplex_enclosing_bounded (closedBall (0 : E d) 1) isBounded_closedBall
  obtain ⟨R, hR⟩ := (affineBasisHull_isCompact b).exists_bound_of_continuousOn
    (continuousOn_id (s := affineBasisHull b))
  let C : ℝ≥0 := ⟨max 1 R, zero_le_one.trans (le_max_left _ _)⟩
  refine ⟨C, le_max_left (1 : ℝ) R, (finite_range b).toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  exact ⟨fun _ ha => interior_subset (hb (mem_closedBall_zero_iff.mpr ha)),
    fun _ ha => (hR _ ha).trans (le_max_right _ _)⟩

/-- The affine form with gradient L a and prescribed value at v. -/
def plane (L : ℝ≥0) (v : E d × ℝ) (a : E d) : Form (E d) :=
  ⟨(L : ℝ) • toDual ℝ (E d) a, v.2 - (L : ℝ) * ⟪a, v.1⟫⟩

theorem plane_eval (L : ℝ≥0) (v : E d × ℝ) (a x : E d) :
    (plane L v a).eval x = v.2 + (L : ℝ) * ⟪a, x - v.1⟫ := by
  simp only [plane, Form.eval, smul_apply, smul_eq_mul, toDual_apply_apply,
    inner_sub_right]
  ring

theorem plane_lipschitz {C : ℝ≥0} (L : ℝ≥0) (v : E d × ℝ) {a : E d}
    (ha : ‖a‖ ≤ (C : ℝ)) : LipschitzWith (C*L) (plane L v a).eval := by
  have hn : ‖(plane L v a).lin‖ ≤ ((C * L : ℝ≥0) : ℝ) := by
    rw [plane, norm_smul, Real.norm_eq_abs, abs_of_nonneg L.coe_nonneg,
      LinearIsometryEquiv.norm_map, NNReal.coe_mul, mul_comm (C : ℝ)]
    exact mul_le_mul_of_nonneg_left ha L.coe_nonneg
  have h : LipschitzWith (C*L) (plane L v a).lin :=
    (plane L v a).lin.lipschitz.weaken hn
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Form.eval, Form.eval, dist_add_right]
  exact h.dist_le_mul x y

private theorem below_on_hull (V : Finset (E d × ℝ)) (φ : Form (E d))
    (h : ∀ v ∈ V, φ.eval v.1 ≤ v.2) :
    ∀ z ∈ convexHull ℝ (V : Set (E d × ℝ)), φ.eval z.1 ≤ z.2 := by
  let g : E d × ℝ →ₗ[ℝ] ℝ := φ.lin.toLinearMap.comp (LinearMap.fst _ _ _) - LinearMap.snd _ _ _
  have he (z : E d × ℝ) : φ.eval z.1 ≤ z.2 ↔ g z ≤ -φ.c := by
    change φ.lin z.1 + φ.c ≤ z.2 ↔ φ.lin z.1 - z.2 ≤ -φ.c
    constructor <;> intro ht <;> linarith
  have hh : (V : Set (E d × ℝ)) ⊆ {z | g z ≤ -φ.c} :=
    fun v hv => (he v).mp (h v hv)
  intro z hz
  exact (he z).mpr (convexHull_min hh (convex_halfSpace_le g.isLinear _) hz)

/-- Linear evaluation of a slope at a fixed displacement. -/
def test (L : ℝ≥0) (u : E d) : E d →L[ℝ] ℝ := (L : ℝ) • toDual ℝ (E d) u

theorem test_eval (L : ℝ≥0) (u a : E d) : test L u a = (L : ℝ) * ⟪a, u⟫ := by
  rw [test, smul_apply, smul_eq_mul, toDual_apply_apply, real_inner_comm]

private theorem vertex_ge (W : Finset (E d)) (L : ℝ≥0) (u : E d) (r : ℝ)
    {a : E d} (ha : a ∈ convexHull ℝ (W : Set (E d))) (h : r ≤ test L u a) :
    ∃ b ∈ W, r ≤ test L u b := by
  by_contra! hb
  have hi : (W : Set (E d)) ⊆ {b | test L u b < r} := fun b hmem => hb b hmem
  exact (not_lt_of_ge h)
    (convexHull_min hi (convex_halfSpace_lt (test L u).toLinearMap.isLinear _) ha)

/-- Every retained affine function is below the piece. For each evaluation
point of the whole graph at least one member attains the required lower bound. -/
theorem finite_planes {C L : ℝ≥0} (Q : Finset (E d))
    (hin : ∀ a : E d, ‖a‖ ≤ 1 → a ∈ convexHull ℝ (Q : Set (E d)))
    (hout : ∀ a ∈ convexHull ℝ (Q : Set (E d)), ‖a‖ ≤ (C : ℝ))
    {S : Set (E d)} {f : E d → ℝ} (hL : 0 < L) (hf : LipschitzOnWith L f S)
    (V : Finset (E d × ℝ)) (hne : V.Nonempty)
    (hg : convexHull ℝ (V : Set (E d × ℝ)) ⊆ (fun x => (x, f x)) '' S) :
    ∃ A : Finset (Form (E d)),
      (∀ φ ∈ A, LipschitzWith (C*L) φ.eval) ∧
      (∀ φ ∈ A, ∀ z ∈ convexHull ℝ (V : Set (E d × ℝ)), φ.eval z.1 ≤ z.2) ∧
      ∀ y ∈ S, ∃ φ ∈ A, f y ≤ φ.eval y := by
  have hcut (v : E d × ℝ) := finite_vertex_hull_finite_halfspaces V
    (fun w => test L (w.1 - v.1)) (fun w => w.2 - v.2) ⟨Q, rfl⟩
  choose W hW using hcut
  let A := V.biUnion (fun v => (W v).image (plane L v))
  have hmem (φ : Form (E d)) (hφ : φ ∈ A) :
      ∃ v ∈ V, ∃ a ∈ convexHull ℝ (Q : Set (E d)),
        φ = plane L v a ∧ (∀ w ∈ V, test L (w.1 - v.1) a ≤ w.2 - v.2) := by
    obtain ⟨v, hv, ht⟩ := Finset.mem_biUnion.mp hφ
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    have hw := subset_convexHull ℝ (W v : Set (E d)) ha
    rw [hW v] at hw
    exact ⟨v, hv, a, hw.1, rfl, hw.2⟩
  refine ⟨A, ?_, ?_, ?_⟩
  · intro φ hφ
    obtain ⟨v, _, a, ha, rfl, _⟩ := hmem φ hφ
    exact plane_lipschitz L v (hout a ha)
  · intro φ hφ
    obtain ⟨v, _, a, _, rfl, h⟩ := hmem φ hφ
    apply below_on_hull
    intro w hw
    have hle := h w hw
    rw [test_eval] at hle
    rw [plane_eval]
    linarith
  · intro y hy
    have hne' : (convexHull ℝ (V : Set (E d × ℝ))).Nonempty :=
      convexHull_nonempty_iff.mpr hne
    obtain ⟨a, ha, hu⟩ := unit_slope hL hf _ (convex_convexHull ℝ _) hne' hg hy
    obtain ⟨v, hv, hmin⟩ := V.exists_min_image
      (fun w => w.2 - (L : ℝ) * ⟪a, w.1⟫) hne
    have hw : a ∈ convexHull ℝ (W v : Set (E d)) := by
      rw [hW v]
      refine ⟨hin a ha, ?_⟩
      intro w h
      rw [test_eval, inner_sub_right]
      linarith only [hmin w h]
    have hl : f y - v.2 ≤ test L (y - v.1) a := by
      have hh := hu v (subset_convexHull ℝ _ hv)
      rw [inner_sub_right] at hh
      rw [test_eval, inner_sub_right]
      linarith
    obtain ⟨b, hb, hb'⟩ := vertex_ge (W v) L _ _ hw hl
    refine ⟨plane L v b, Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image_of_mem _ hb⟩, ?_⟩
    rw [test_eval] at hb'
    rw [plane_eval]
    linarith

end RitzPk.LabelExtension
