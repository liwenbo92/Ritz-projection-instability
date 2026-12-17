import RitzPk.CornerV5Physical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace RitzPk.CornerV5
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Completion
open scoped Classical ENNReal Distributions
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  (hd : 2 ≤ d) (hΩ : Bornology.IsBounded (Ω : Set (E d))) (M : BoundaryFittedMesh Ω)
local notation "F" => simplicialFullPk Ω 1 M.complex

theorem root_value (v φ : F) {α B x : ℝ} (ha : α ≠ 0) (hb : 0 < B)
    (hφ : H01_dirichlet Ω φ.val φ.val ≤ B)
    (he : H01_dirichlet Ω v.val φ.val = α)
    (hv : H01_dirichlet Ω v.val v.val = α*x) :
    |α|/B ≤ |x| := by
  have h := real_inner_mul_inner_self_le (H01_gradient Ω v.val) (H01_gradient Ω φ.val)
  change H01_dirichlet Ω v.val φ.val * H01_dirichlet Ω v.val φ.val ≤
    H01_dirichlet Ω v.val v.val * H01_dirichlet Ω φ.val φ.val at h
  have hn : 0 ≤ H01_dirichlet Ω v.val v.val := real_inner_self_nonneg
  have hh := h.trans (mul_le_mul_of_nonneg_left hφ hn)
  rw [he,hv] at hh
  rw [div_le_iff₀ hb]
  apply le_of_mul_le_mul_left _ (abs_pos.mpr ha)
  rw [← sq,sq_abs,← mul_assoc,← abs_mul,sq]
  exact hh.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hb.le)

/-- Transfer from the shell replacement identity on the full space.
    The competitor may change the corner but must preserve the outer value. -/
theorem ritz_lower (f : TestFunction Ω ℝ ⊤) (X : ℕ → E d) (n : ℕ)
    (φ : F) {α B : ℝ} (ha : α ≠ 0) (hb : 0 < B)
    (hφ : H01_dirichlet Ω φ.val φ.val ≤ B) (hroot : rep hΩ M φ (X 0) = 1)
    (hf : f (X n) = 0)
    (hload : ∀ w : F, H01_dirichlet Ω (H01_test Ω f) w.val = α * rep hΩ M w (X 0))
    {q : Form} {r z p C s : ℝ} (hr : 0 < r) (hr' : 4*r < 1) (hz : 0 ≤ z)
    (hp : 0 < p) (hl : ∀ x y, p*(2*x+y)^2 ≤ q.Q x y) (ht : q.Q 1 (-2) ≤ C)
    (hs : 4*max z (C/(1-4*r)) ≤ p) (hs' : 0 < s)
    (hreplace : ∀ (v : F) (a : ℕ → ℝ), a 0 = rep hΩ M v (X 0) →
      ∃ w : F, rep hΩ M w (X 0) = a 0 ∧
        H01_dirichlet Ω w.val w.val - H01_dirichlet Ω v.val v.val =
          s*(q.chain r z n a - q.chain r z n (fun i => rep hΩ M v (X i)))) :
    ENNReal.ofReal ((3/2:ℝ)^n*(|α|/B)) ≤
      physicalEssentialSup Ω (H01_test Ω f - meshRitz hd Ω hΩ 1 M (H01_test Ω f)) := by
  obtain ⟨hv,hv'⟩ := meshRitz_variational hd Ω hΩ 1 M (H01_test Ω f)
  let v : F := ⟨_,hv⟩
  have htest (w : F) : H01_dirichlet Ω v.val w.val = α * rep hΩ M w (X 0) :=
    (hv' w).trans (hload w)
  have hstart := root_value M v φ ha hb hφ (by rw [htest,hroot,mul_one]) (htest v)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (terminal hΩ M v f _ hf)
  refine (mul_le_mul_of_nonneg_left hstart (by positivity : 0 ≤ (3/2:ℝ)^n)).trans ?_
  apply Form.amplify hr hr' hz hp hl ht hs n (fun i => rep hΩ M v (X i))
  intro a he
  obtain ⟨w,hw,heq⟩ := hreplace v a he
  have hle := minimum M v w (by rw [htest,htest,hw,he])
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (heq ▸ sub_nonneg.mpr hle) hs')

end RitzPk.CornerV5
