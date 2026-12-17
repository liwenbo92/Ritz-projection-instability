import RitzPk.LabelExtensionGraph
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual

/-! A supporting affine minorant with controlled slope. The open cone under
the Lipschitz bound is separated from one convex part of the graph. -/

noncomputable section
set_option autoImplicit false

namespace RitzPk.LabelExtension

open RitzMain.Analysis.Sobolev Set InnerProductSpace
open scoped RealInnerProductSpace NNReal

variable {d : ℕ}

private def below (d : ℕ) (L : ℝ) : Set (E d × ℝ) :=
  {p | p.2 + L * ‖p.1‖ < 0}

private theorem below_convex {L : ℝ} (hL : 0 < L) :
    Convex ℝ (below d L) := by
  intro p hp q hq a b ha hb hab
  have h : a * (p.2 + L * ‖p.1‖) + b * (q.2 + L * ‖q.1‖) < 0 :=
    (convex_Iio (𝕜 := ℝ) (0 : ℝ)) hp hq ha hb hab
  change a * p.2 + b * q.2 + L * ‖a • p.1 + b • q.1‖ < 0
  have hh := norm_add_le (a • p.1) (b • q.1)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ha, abs_of_nonneg hb] at hh
  linarith only [h, mul_le_mul_of_nonneg_left hh hL.le]

/-- Strict separation on the open cone forces the vertical coefficient to be
positive, so division does not impose any orientation assumption. -/
private theorem cone_separator {L : ℝ} (hL : 0 < L) (T : Set (E d × ℝ))
    (hc : Convex ℝ T) (hne : T.Nonempty) (hdis : Disjoint (below d L) T) :
    ∃ (g : E d →L[ℝ] ℝ) (b : ℝ), 0 < b ∧ ‖g‖ ≤ b * L ∧
      ∀ p ∈ T, 0 ≤ g p.1 + b * p.2 := by
  have ho : IsOpen (below d L) := isOpen_lt
    (continuous_snd.add (continuous_const.mul continuous_fst.norm)) continuous_const
  obtain ⟨A, c, hlow, hhigh⟩ :=
    geometric_hahn_banach_open (below_convex hL) ho hc hdis
  let g := A.comp (ContinuousLinearMap.inl ℝ (E d) ℝ)
  let b := A (0, 1)
  have hA (x : E d) (t : ℝ) : A (x, t) = g x + b * t := by
    calc
      A (x, t) = A ((x, 0) + t • (0, 1)) := by simp
      _ = _ := by rw [map_add, map_smul, smul_eq_mul, mul_comm t]; rfl
  have hb : 0 < b := by
    obtain ⟨⟨x, t⟩, hx⟩ := hne
    let s := -L * ‖x‖ - |t| - 1
    have hs : s + L * ‖x‖ < 0 := by unfold s; linarith [abs_nonneg t]
    have hst : s < t := by
      unfold s
      linarith [neg_le_abs t, mul_nonneg hL.le (norm_nonneg x)]
    have h := (hlow (x, s) hs).trans_le (hhigh (x, t) hx)
    rw [hA, hA] at h
    by_contra! hbn
    exact (not_le.mpr h) (add_le_add le_rfl (mul_le_mul_of_nonpos_left hst.le hbn))
  have hc0 : 0 ≤ c := by
    by_contra! hc'
    have ht : c/b < 0 := div_neg_of_neg_of_pos hc' hb
    have h := hlow (0, c/b) (by change c/b + L * ‖(0 : E d)‖ < 0; simpa using ht)
    rw [hA, map_zero, zero_add, mul_div_cancel₀ _ hb.ne'] at h
    exact h.false
  have hnegative (x : E d) (t : ℝ) (ht : t + L * ‖x‖ < 0) :
      g x + b * t ≤ 0 := by
    by_contra! hpos
    let r := (c + 1)/(g x + b*t)
    have hr : 0 < r := div_pos (by linarith) hpos
    have hmem : r • (x, t) ∈ below d L := by
      change r*t + L * ‖r • x‖ < 0
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      linarith only [mul_neg_of_pos_of_neg hr ht]
    have h := hlow _ hmem
    rw [map_smul, smul_eq_mul, hA] at h
    unfold r at h
    rw [div_mul_cancel₀ _ hpos.ne'] at h
    linarith
  have hupper (x : E d) : g x ≤ b * L * ‖x‖ := by
    by_contra! hx
    have hl : L * ‖x‖ < g x / b := (lt_div_iff₀ hb).mpr (by linarith)
    obtain ⟨u, hu, hv⟩ := exists_between hl
    linarith only [hnegative x (-u) (by linarith), (lt_div_iff₀ hb).mp hv]
  refine ⟨g, b, hb, g.opNorm_le_bound (mul_pos hb hL).le ?_, ?_⟩
  · intro x
    have h := hupper (-x)
    rw [map_neg, norm_neg] at h
    exact (Real.norm_eq_abs _).trans_le (abs_le.mpr ⟨by linarith, hupper x⟩)
  · rintro ⟨x,t⟩ hp
    rw [← hA]
    exact hc0.trans (hhigh _ hp)

/-- A single unit slope suffices for the entire convex piece, including a
lower-dimensional piece or a singleton. -/
theorem unit_slope {S : Set (E d)} {f : E d → ℝ} {L : ℝ≥0} (hL : 0 < L)
    (hf : LipschitzOnWith L f S) (T : Set (E d × ℝ)) (hc : Convex ℝ T)
    (hne : T.Nonempty) (hg : T ⊆ (fun x => (x, f x)) '' S) {y : E d} (hy : y ∈ S) :
    ∃ a : E d, ‖a‖ ≤ 1 ∧ ∀ z ∈ T, f y + (L : ℝ) * ⟪a, z.1 - y⟫ ≤ z.2 := by
  let τ := fun p : E d × ℝ => -(y, f y) + p
  have hdis : Disjoint (below d (L : ℝ)) (τ '' T) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hg hz
    change -f y + f x + (L : ℝ) * ‖-y + x‖ < 0 at h
    have he := hf.dist_le_mul y hy x hx
    rw [Real.dist_eq, dist_comm y x, dist_eq_norm] at he
    rw [add_comm (-y), ← sub_eq_add_neg] at h
    linarith [le_trans (le_abs_self _) he]
  have hl : 0 < (L : ℝ) := hL
  obtain ⟨g, b, hb, hnorm, hhigh⟩ :=
    cone_separator hl _ (hc.translate _) (hne.image τ) hdis
  let a := (toDual ℝ (E d)).symm g
  let r : ℝ := b * L
  have hr : 0 < r := mul_pos hb hl
  refine ⟨-(r⁻¹ • a), ?_, ?_⟩
  · rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    have ha : ‖a‖ = ‖g‖ := (toDual ℝ (E d)).symm.norm_map _
    rw [ha]
    exact (mul_le_mul_of_nonneg_left hnorm (inv_pos.mpr hr).le).trans_eq (inv_mul_cancel₀ hr.ne')
  · intro z hz
    have h := hhigh _ (mem_image_of_mem τ hz)
    change 0 ≤ g (-y + z.1) + b * (-f y + z.2) at h
    rw [add_comm (-y), ← sub_eq_add_neg] at h
    have ha : ⟪a, z.1 - y⟫ = g (z.1 - y) := toDual_symm_apply
    rw [inner_neg_left, real_inner_smul_left, ha]
    apply le_of_mul_le_mul_left _ hb
    have he : b * (L : ℝ) * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
    linarith only [h, congrArg (fun t : ℝ => t * g (z.1 - y)) he]

end RitzPk.LabelExtension
