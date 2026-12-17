import RitzPk.LabelExtensionEnvelope

/-! Quantitative extension of scalar polyhedral labels to actual finite
piecewise-affine expressions on the entire ambient Euclidean space. -/

noncomputable section
set_option autoImplicit false

namespace RitzPk.LabelExtension

open RitzMain.Analysis.Sobolev Set AffineExpressions
open scoped NNReal

variable {d : ℕ}

def constant (d : ℕ) (c : ℝ) : Expr (E d) := .leaf ⟨0, c⟩

@[simp] theorem constant_eval (d : ℕ) (c : ℝ) (x : E d) : (constant d c).eval x = c := by
  simp [constant, Expr.eval, Form.eval]

theorem constant_lipschitz (d : ℕ) (c : ℝ) (L : ℝ≥0) :
    LipschitzWith L (constant d c).eval := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [constant_eval, constant_eval, dist_self]
  exact mul_nonneg L.coe_nonneg dist_nonneg

/-- A dimension-only multiplicative loss. Empty sets and a zero bound
are allowed. Values of the datum outside S are immaterial. -/
theorem extend (d : ℕ) :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ (S : Set (E d)) (f : E d → ℝ) (L : ℝ≥0),
      Polyhedral S f → LipschitzOnWith L f S →
      ∃ e : Expr (E d), EqOn e.eval f S ∧ LipschitzWith (C*L) e.eval := by
  obtain ⟨C, hC, Q, hin, hout⟩ := slope_polytope d
  refine ⟨C, hC, ?_⟩
  intro S f L hg hf
  rcases S.eq_empty_or_nonempty with rfl | hs
  · exact ⟨_, fun _ h => h.elim, constant_lipschitz d 0 _⟩
  rcases eq_or_ne L 0 with rfl | hL
  · obtain ⟨y, hy⟩ := hs
    refine ⟨_, ?_, constant_lipschitz d (f y) _⟩
    intro x hx
    rw [constant_eval]
    apply dist_le_zero.mp
    simpa using hf.dist_le_mul y hy x hx
  exact extend_of_polytope Q hin hout hs (pos_iff_ne_zero.mpr hL) hg hf

def clamp (e : Expr (E d)) : Expr (E d) :=
  .minimum (constant d 1) (.maximum (constant d 0) e)

theorem clamp_eval (e : Expr (E d)) (x : E d) :
    (clamp e).eval x = min 1 (max 0 (e.eval x)) := by
  simp only [clamp, Expr.eval, constant_eval]

theorem clamp_lipschitz {e : Expr (E d)} {L : ℝ≥0} (h : LipschitzWith L e.eval) :
    LipschitzWith L (clamp e).eval := by
  simpa only [clamp, Expr.eval, max_self] using
    (constant_lipschitz d 1 L).min ((constant_lipschitz d 0 L).max h)

/-- Labels in the closed unit interval can be retained there everywhere
with the same dimension-only loss and the same finite tests interface. -/
theorem extend_unit (d : ℕ) :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ (S : Set (E d)) (f : E d → ℝ) (L : ℝ≥0),
      Polyhedral S f → LipschitzOnWith L f S → MapsTo f S (Icc 0 1) →
      ∃ e : Expr (E d), EqOn e.eval f S ∧ LipschitzWith (C*L) e.eval ∧
        ∀ x, e.eval x ∈ Icc 0 1 := by
  obtain ⟨C, hC, he⟩ := extend d
  refine ⟨C, hC, ?_⟩
  intro S f L hg hf hI
  obtain ⟨e, heq, hL⟩ := he S f L hg hf
  refine ⟨clamp e, ?_, clamp_lipschitz hL, ?_⟩
  · intro x hx
    rw [clamp_eval, heq hx, max_eq_right (hI hx).1, min_eq_right (hI hx).2]
  · intro x
    rw [clamp_eval]
    exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

end RitzPk.LabelExtension
