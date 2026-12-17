import RitzPk.ShellV5Energy
import RitzPk.V05Transfer
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace RitzPk.CornerV5
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open Set MeasureTheory Filter Completion.Geometry.Cut
open scoped Classical NNReal ENNReal Distributions Topology ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

variable (hΩ : Bornology.IsBounded (Ω : Set (E d))) (M : BoundaryFittedMesh Ω)
local notation "F" => simplicialFullPk Ω 1 M.complex
local notation "T" => simplicialTopCells M.complex
local notation "cell" => simplicialTopCellHull M.complex

theorem chain_congr (q : Form) (r z : ℝ) (n : ℕ) (a b : ℕ → ℝ)
    (he : ∀ j, j ≤ n → a j = b j) : q.chain r z n a = q.chain r z n b := by
  induction n generalizing a b with
  | zero => rw [Form.chain,Form.chain,he 0 le_rfl]
  | succ n ih =>
    rw [Form.chain,Form.chain,he 0 (by omega),he 1 (by omega)]
    rw [ih _ (fun j => b (j+1)) (fun j hj => he (j+1) (by omega))]

theorem region_chain (u : H01 Ω) (q : Form) (r z c : ℝ) (n : ℕ) (a : ℕ → ℝ)
    (U : ℕ → Set (E d))
    (hm : ∀ i, i ≤ n → MeasurableSet (U i))
    (hs : ∀ i, i < n → U (i+1) ⊆ U i)
    (he : ∀ i, i < n → region u (U i \ U (i+1)) = c*r^i*q.Q (a i) (a (i+1)))
    (hc : region u (U n) = c*r^n*z*(a n)^2) :
    region u (U 0) = c*q.chain r z n a := by
  induction n generalizing a U c with
  | zero => rw [Form.chain]; simpa [mul_assoc] using hc
  | succ n ih =>
    have h := ih (c*r) (fun j => a (j+1)) (fun j => U (j+1))
      (fun j hj => hm _ (by omega)) (fun j hj => hs _ (by omega))
      (fun j hj => by
        rw [he _ (by omega),pow_succ]
        ring)
      (by rw [hc,pow_succ]; ring)
    have h0 := he 0 (by omega)
    rw [region_sub _ (hm _ (by omega)) (hs 0 (by omega)),pow_zero,mul_one] at h0
    rw [Form.chain]
    linarith only [h,h0]

end RitzPk.CornerV5
