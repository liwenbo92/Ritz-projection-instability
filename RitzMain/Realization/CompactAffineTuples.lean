import RitzMain.Geometry.NormalizedHostCompactness
import Mathlib.Topology.Order.Compact

/-!
Uniform physical inradius for a compact family of full affine simplex
vertex tuples. Minimize the norm of the zero-sum vertex combination over
unit barycentric differences. Affine independence excludes a zero limit.
-/

noncomputable section
set_option autoImplicit false
open Set Metric Finset
open scoped BigOperators Classical

namespace RitzMain.Geometry.SmoothCut
open RitzMain.Geometry RitzMain.Geometry.Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniformly separate zero-sum barycentric coefficient vectors from the
kernel of all actual vertex tuples in a compact affine-independent family. -/
theorem compact_affine_tuple_weight_lower {ι : Type*} [Fintype ι]
    (K : Set (ι → E)) (hK : IsCompact K) (hInd : ∀ p ∈ K, AffineIndependent ℝ p) :
    ∃ η : ℝ, 0 < η ∧ ∀ p ∈ K, ∀ w : ι → ℝ, (∑ i, w i) = 0 →
      η * ‖w‖ ≤ ‖∑ i, w i • p i‖ := by
  let W : Set (ι → ℝ) := {w | (∑ i, w i) = 0 ∧ ‖w‖ = 1}
  have hWclosed : IsClosed W :=
    (isClosed_eq (by fun_prop : Continuous (fun w : ι → ℝ => ∑ i, w i)) continuous_const).inter
      (isClosed_eq continuous_norm continuous_const)
  have hWcompact : IsCompact W := by
    apply IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ι → ℝ) 1) hWclosed
    intro w hw
    rw [mem_closedBall, dist_zero_right]
    exact hw.2.le
  let f : (ι → E) × (ι → ℝ) → ℝ := fun q => ‖∑ i, q.2 i • q.1 i‖
  have hf : Continuous f := by unfold f; fun_prop
  have hpos (q : (ι → E) × (ι → ℝ)) (hq : q ∈ K ×ˢ W) : 0 < f q := by
    apply norm_pos_iff.mpr
    intro hz
    have hw : q.2 = 0 := by
      funext i
      exact (hInd q.1 hq.1).eq_zero_of_sum_eq_zero hq.2.1 hz i (Finset.mem_univ i)
    have hbad : ‖(0 : ι → ℝ)‖ = 1 := hw ▸ hq.2.2
    simp at hbad
  have hmin : ∃ η : ℝ, 0 < η ∧ ∀ q ∈ K ×ˢ W, η ≤ f q := by
    by_cases hne : (K ×ˢ W).Nonempty
    · obtain ⟨q, hq, hmin⟩ := (hK.prod hWcompact).exists_isMinOn hne hf.continuousOn
      exact ⟨f q, hpos q hq, fun q' hq' => hmin hq'⟩
    · exact ⟨1, zero_lt_one, fun q hq => (hne ⟨q, hq⟩).elim⟩
  obtain ⟨η, hη, hLower⟩ := hmin
  refine ⟨η, hη, ?_⟩
  intro p hp w hw
  by_cases hw0 : w = 0
  · simp [hw0]
  let u : ι → ℝ := ‖w‖⁻¹ • w
  have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hu0 : ∑ i, u i = 0 := by
    simp only [u, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hw, mul_zero]
  have hu1 : ‖u‖ = 1 := by
    rw [show u = ‖w‖⁻¹ • w from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hwp.le), inv_mul_cancel₀ hwp.ne']
  have hu : η ≤ ‖∑ i, u i • p i‖ := hLower (p, u) ⟨hp, hu0, hu1⟩
  have hSum : (∑ i, u i • p i) = ‖w‖⁻¹ • (∑ i, w i • p i) := by
    simp only [u, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  rw [hSum, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hwp.le), ← div_eq_inv_mul] at hu
  exact (le_div_iff₀ hwp).mp hu

/-- One actual ball about the centroid works for every member of a compact
full-dimensional affinely independent family. Its diameter and inradius
bounds are for the actual physical hull. -/
theorem compact_full_affine_tuple_uniform_geometry
    [FiniteDimensional ℝ E] [Nontrivial E] {d : ℕ} (hd : Module.finrank ℝ E = d)
    (K : Set (Fin (d + 1) → E)) (hK : IsCompact K)
    (hInd : ∀ p ∈ K, AffineIndependent ℝ p) (B : ℝ) (hB : 0 < B)
    (hDiam : ∀ p ∈ K, diam (convexHull ℝ (range p)) ≤ B) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ K,
      closedBall (Finset.univ.centroid ℝ p) r ⊆ convexHull ℝ (range p) ∧
      2 * r ≤ diam (convexHull ℝ (range p)) ∧ diam (convexHull ℝ (range p)) ≤ B ∧
      r ≤ physicalInradius (convexHull ℝ (range p)) ∧
      diam (convexHull ℝ (range p)) / physicalInradius (convexHull ℝ (range p)) ≤ B / r := by
  obtain ⟨η, hη, hWeights⟩ := compact_affine_tuple_weight_lower K hK hInd
  let r := η / (d + 1 : ℝ)
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨r, hr, ?_⟩
  intro p hp
  have hind := hInd p hp
  let b : AffineBasis (Fin (d + 1)) ℝ E :=
    ⟨p, hind, hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [hd])⟩
  have hb : (b : Fin (d + 1) → E) = p := rfl
  let c := Finset.univ.centroid ℝ p
  have hball : closedBall c r ⊆ convexHull ℝ (range p) := by
    intro x hx
    let w : Fin (d + 1) → ℝ := fun i => b.coord i x - (d + 1 : ℝ)⁻¹
    have hN : (d + 1 : ℝ) ≠ 0 := by positivity
    have hw : (∑ i, w i) = 0 := by
      simp only [w, Finset.sum_sub_distrib, b.sum_coord_apply_eq_one, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      rw [mul_inv_cancel₀ hN, sub_self]
    have hcentroid : c = ∑ i, (d + 1 : ℝ)⁻¹ • p i := by
      rw [show c = Finset.univ.centroid ℝ p from rfl, tuple_centroid_eq_average, Finset.smul_sum]
      simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    have hRep : (∑ i, w i • p i) = x - c := by
      simp only [w, sub_smul, Finset.sum_sub_distrib, ← hcentroid]
      rw [← hb, b.linear_combination_coord_eq_self]
    have hW := hWeights p hp w hw
    rw [hRep] at hW
    have hxD : ‖x - c‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hx
    have hWnorm : ‖w‖ ≤ (d + 1 : ℝ)⁻¹ := by
      apply (mul_le_mul_iff_right₀ hη).mp
      simpa only [r, div_eq_mul_inv] using hW.trans hxD
    rw [← hb, b.convexHull_eq_nonneg_coord]
    intro i
    have habs : |w i| ≤ (d + 1 : ℝ)⁻¹ :=
      (show ‖w i‖ ≤ ‖w‖ from norm_le_pi_norm w i).trans hWnorm
    have hi := (neg_le_abs (w i)).trans habs
    dsimp [w] at hi
    linarith
  have hBounded := ((finite_range p).isCompact_convexHull ℝ).isBounded
  have hRadius := le_physicalInradius_of_closedBall hBounded hr.le hball
  have hRatio : diam (convexHull ℝ (range p)) / physicalInradius (convexHull ℝ (range p)) ≤ B / r :=
    (div_le_div_of_nonneg_right (hDiam p hp) (hr.trans_le hRadius).le).trans
      (div_le_div_of_nonneg_left hB.le hr hRadius)
  exact ⟨hball, two_mul_radius_le_diam hBounded ⟨hr.le, c, hball⟩, hDiam p hp, hRadius, hRatio⟩

end RitzMain.Geometry.SmoothCut
