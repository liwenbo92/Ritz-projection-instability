import RitzPk.FitV8Diagonal
import Mathlib.Analysis.Calculus.Deriv.Abs
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8.Edge.Global
open Polynomial Set Filter Completion Metric
open scoped Topology BigOperators RealInnerProductSpace Classical
variable {q N : ℕ} {a h x : ℝ} {f g : ℝ → ℝ}

def Wedge (hf : Continuous f) : TopologicalSpace.Opens Space :=
  ⟨{X | X 0 ∈ Ioo (0:ℝ) (1/2) ∧ |X 1 - f (X 0)| < X 2 ∧ X 2 < 1},
    (isOpen_Ioo.preimage (by fun_prop : Continuous fun X : Space => X 0)).inter
    ((isOpen_lt (by fun_prop : Continuous fun X : Space => |X 1 - f (X 0)|)
      (by fun_prop : Continuous fun X : Space => X 2)).inter (isOpen_lt (by fun_prop : Continuous fun X : Space => X 2) (continuous_const (y := (1:ℝ)))))⟩

def band (f : ℝ → ℝ) := {X : Space | X 0 ∈ Icc (0:ℝ) (1/2) ∧
    |X 1 - f (X 0)| ≤ X 2 ∧ X 2 ≤ 1}

def fill (f : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : Space :=
  vec p.1 (f p.1 + p.2.1) (|p.2.1| + (1-|p.2.1|)*p.2.2)

theorem continuous_vec {A : Type} [TopologicalSpace A] {u v w : A → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun p => vec (u p) (v p) (w p)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi (f := fun p => ![u p,v p,w p]) ?_)
  intro i
  fin_cases i
  · exact hu
  · exact hv
  · exact hw

theorem filled (hf : Continuous f) :
    closure (Wedge hf : Set Space) = band f ∧ IsCompact (band f) := by
  let A := Ioo (0:ℝ) (1/2) ×ˢ Ioo (-1:ℝ) 1 ×ˢ Ioo (0:ℝ) 1
  have hc : Continuous (fill f) := by unfold fill; apply continuous_vec <;> fun_prop
  have he : closure A = Icc (0:ℝ) (1/2) ×ˢ Icc (-1:ℝ) 1 ×ˢ Icc (0:ℝ) 1 := by
    unfold A
    rw [closure_prod_eq,closure_prod_eq,closure_Ioo (by norm_num : (0:ℝ) ≠ 1/2),
      closure_Ioo (by norm_num : (-1:ℝ) ≠ 1),closure_Ioo zero_ne_one]
  have h₁ : closure (Wedge hf : Set Space) ⊆ band f := by
    have hb : IsClosed (band f) :=
      (isClosed_Icc.preimage (by fun_prop : Continuous fun X : Space => X 0)).inter
      ((isClosed_le (by fun_prop : Continuous fun X : Space => |X 1-f (X 0)|)
        (by fun_prop : Continuous fun X : Space => X 2)).inter (isClosed_le (by fun_prop : Continuous fun X : Space => X 2) (continuous_const (y := (1:ℝ)))))
    exact closure_minimal (fun X h => ⟨Ioo_subset_Icc_self h.1,h.2.1.le,h.2.2.le⟩) hb
  have h₂ : band f ⊆ fill f '' closure A := by
    rw [he]
    intro X h
    let t := X 1 - f (X 0)
    have ht : |t| ≤ X 2 := h.2.1
    have hl := ht.trans h.2.2
    let z := (X 2 - |t|)/(1-|t|)
    have hz : z ∈ Icc (0:ℝ) 1 ∧ |t|+(1-|t|)*z = X 2 := by
      unfold z
      rcases hl.eq_or_lt with e|e
      · have h2 := h.2.2
        rw [e,show X 2 = 1 by linarith]
        norm_num
      have hp := sub_pos.mpr e
      rw [mul_div_cancel₀ _ hp.ne']
      exact ⟨⟨div_nonneg (sub_nonneg.mpr ht) hp.le,(div_le_one hp).mpr
        (by linarith [h.2.2])⟩,by ring⟩
    refine ⟨(X 0,t,z),⟨h.1,abs_le.mp hl,hz.1⟩,?_⟩
    ext i
    fin_cases i
    · rfl
    · exact add_sub_cancel _ _
    · exact hz.2
  have h₃ : fill f '' closure A ⊆ closure (Wedge hf : Set Space) := by
    refine (image_closure_subset_closure_image hc).trans (closure_mono ?_)
    rintro _ ⟨⟨x,t,z⟩,⟨hx,ht,hz⟩,rfl⟩
    change x ∈ Ioo (0:ℝ) (1/2) ∧ |f x + t - f x| < |t|+(1-|t|)*z ∧ |t|+(1-|t|)*z < 1
    rw [add_sub_cancel_left]
    have hp := sub_pos.mpr (abs_lt.mpr (show t ∈ Ioo (-1:ℝ) 1 from ht))
    change z ∈ Ioo (0:ℝ) 1 at hz
    exact ⟨hx,lt_add_of_pos_right _ (mul_pos hp hz.1),by nlinarith [hz.2]⟩
  refine ⟨Subset.antisymm h₁ (h₂.trans h₃),?_⟩
  rw [Subset.antisymm h₂ (h₃.trans h₁),he]
  exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image hc

theorem side (hf : Continuous f) {Y : ℝ × ℝ} (hy : Y ∈ Icc (0:ℝ) (1/2) ×ˢ Icc (-1:ℝ) 1) :
    patch f Y ∈ frontier (Wedge hf : Set Space) := by
  rw [(Wedge hf).isOpen.frontier_eq,(filled hf).1]
  have he : |f Y.1 + Y.2 - f Y.1| = |Y.2| := by rw [add_sub_cancel_left]
  exact ⟨⟨hy.1,he.le,abs_le.mpr hy.2⟩,fun h => (not_lt_of_ge he.ge) h.2.1⟩
end RitzPk.FitV8.Edge.Global
