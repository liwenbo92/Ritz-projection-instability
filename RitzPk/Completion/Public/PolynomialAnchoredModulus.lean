import RitzPk.Completion.Public.PolynomialVolumeTransfer

/-! Original closed-facet modulus. A small change in a barycentric
ratio costs no derivative and needs no power majorant. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Anchored
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped Topology

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  (P : BoundaryPresentation Ω q)

local notation "ω" => commonBoundaryModulus P

theorem face_pair (i : Fin P.count)
    {x y : E d} (hx : x ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i))
    (hy : y ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i))
    {s : ℝ} (hs : dist x y ≤ s) :
    ‖iteratedFDeriv ℝ q (P.extension i).map x -
      iteratedFDeriv ℝ q (P.extension i).map y‖ ≤ ω s - s := by
  rw [le_sub_iff_add_le, add_comm]
  unfold commonBoundaryModulus
  apply add_le_add (le_abs_self _)
  apply le_csSup (commonBoundaryModulus_oscillation_bddAbove P s)
  exact ⟨i, x, hx, y, hy, hs.trans (le_abs_self s), rfl⟩

theorem modulus_zero : ω 0 = 0 := by
  refine le_antisymm ?_ (commonBoundaryModulus_nonneg P _)
  unfold commonBoundaryModulus
  rw [abs_zero, zero_add]
  apply Real.sSup_le
  · rintro _ ⟨i, x, _, y, _, h, rfl⟩
    have hxy : dist x y ≤ 0 := by simpa only [abs_zero] using h
    have he : x = y := dist_eq_zero.mp (le_antisymm hxy dist_nonneg)
    simp [he]
  · exact le_rfl

/-- Move along the same closed reference facet. There is no comparison
between the normal extensions of two different facets. -/
theorem modulus_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ω (s+t) ≤ ω s + ω t := by
  have h1 := Geometry.PieceNormal.commonBoundaryModulus_ge_radius P hs
  have h2 := Geometry.PieceNormal.commonBoundaryModulus_ge_radius P ht
  rcases (add_nonneg hs ht).eq_or_lt with h | h
  · rw [← h, modulus_zero]
    linarith
  let a := s / (s+t)
  have ha : 0 ≤ a := div_nonneg hs h.le
  have ha1 : a ≤ 1 := (div_le_iff₀ h).mpr (by linarith)
  have ha' : a * (s+t) = s := div_mul_cancel₀ s h.ne'
  conv_lhs => unfold commonBoundaryModulus
  rw [abs_of_nonneg h.le, add_comm (s+t), ← le_sub_iff_add_le]
  apply Real.sSup_le
  · rintro _ ⟨i, x, hx, y, hy, hxy, rfl⟩
    have hdist : dist x y ≤ s+t := by simpa only [abs_of_nonneg h.le] using hxy
    let z := (1-a) • x + a • y
    have hz : z ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i) :=
      (convex_convexHull ℝ _) hx hy (sub_nonneg.mpr ha1) ha (by ring)
    have hleft : x-z = a • (x-y) := by
      unfold z
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hright : z-y = (1-a) • (x-y) := by
      unfold z
      rw [smul_sub, sub_smul (1 : ℝ) a y, one_smul]
      abel
    have hxs : dist x z ≤ s := by
      rw [dist_eq_norm, hleft, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, ← dist_eq_norm]
      exact (mul_le_mul_of_nonneg_left hdist ha).trans ha'.le
    have hyt : dist z y ≤ t := by
      rw [dist_eq_norm, hright, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ha1), ← dist_eq_norm]
      exact (mul_le_mul_of_nonneg_left hdist (sub_nonneg.mpr ha1)).trans (by nlinarith)
    have htri := dist_triangle
      (iteratedFDeriv ℝ q (P.extension i).map x)
      (iteratedFDeriv ℝ q (P.extension i).map z)
      (iteratedFDeriv ℝ q (P.extension i).map y)
    simp only [dist_eq_norm] at htri
    linarith [face_pair P i hx hz hxs, face_pair P i hz hy hyt]
  · linarith

theorem modulus_nat (m : ℕ) {t : ℝ} (ht : 0 ≤ t) : ω (m*t) ≤ m * ω t := by
  induction m with
  | zero => simp [modulus_zero P]
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul]
    exact (modulus_add P (mul_nonneg (Nat.cast_nonneg m) ht) ht).trans
      (add_le_add ih le_rfl)

/-- The change of either weight is at most one. Its product with
the second radial mass is at most twice the separation. -/
theorem attenuate {c v t : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hv : 0 ≤ v) (ht : 0 < t) (hcv : c*v ≤ 2*t) :
    c * ω v ≤ 3 * ω t := by
  let m := ⌈v/t⌉₊
  have hm : v ≤ (m:ℝ)*t := (div_le_iff₀ ht).mp (Nat.le_ceil _)
  have hu : (m:ℝ) ≤ v/t+1 := (Nat.ceil_lt_add_one (div_nonneg hv ht.le)).le
  have hm3 : c * (m:ℝ) ≤ 3 := by
    refine (mul_le_mul_of_nonneg_left hu hc).trans ?_
    rw [mul_add, mul_one, ← mul_div_assoc]
    linarith [(div_le_iff₀ ht).mpr hcv]
  have h := (commonBoundaryModulus_monotoneOn P hv (hv.trans hm) hm).trans
    (modulus_nat P m ht.le)
  refine (mul_le_mul_of_nonneg_left h hc).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hm3 (commonBoundaryModulus_nonneg P t)

theorem weight {a u : ℝ} (ha : 0 ≤ a) (hu : a ≤ u) :
    0 ≤ a/u ∧ a/u ≤ 1 ∧ a/u*u = a := by
  rcases (ha.trans hu).eq_or_lt with h | h
  · have he : a = 0 := by linarith
    simp [he, ← h]
  exact ⟨div_nonneg ha h.le, (div_le_iff₀ h).mpr (by linarith),
    div_mul_cancel₀ _ h.ne'⟩

theorem weight_change {a b u v t : ℝ} (ha : 0 ≤ a) (hu : a ≤ u)
    (hb : 0 ≤ b) (hv : b ≤ v) (hab : |a-b| ≤ t) (huv : |u-v| ≤ t) :
    |a/u-b/v| ≤ 1 ∧ |a/u-b/v| *v ≤ 2*t := by
  obtain ⟨h₁,h₂,h₃⟩ := weight ha hu
  obtain ⟨h₄,h₅,h₆⟩ := weight hb hv
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
  have hid : (a/u-b/v)*v = (a-b) + a/u*(v-u) := by
    rw [sub_mul, h₆, mul_sub, h₃]
    ring
  calc
    _ = |(a/u-b/v)*v| := by rw [abs_mul, abs_of_nonneg (hb.trans hv)]
    _ ≤ |a-b| + |a/u*(v-u)| := by rw [hid]; exact abs_add_le _ _
    _ ≤ t + t := by
      rw [abs_mul, abs_of_nonneg h₁, abs_sub_comm v u]
      exact add_le_add hab ((mul_le_of_le_one_left (abs_nonneg _) h₂).trans huv)
    _ = 2*t := by ring

end RitzPk.Completion.Public.PolynomialHistory.Anchored
