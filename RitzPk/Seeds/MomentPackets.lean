import Mathlib
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! Higher-dimensional binary moment packets. The finite-difference sum
is indexed recursively, so no atom is silently removed. The univariate
translation-degree lemma is the only remaining algebraic producer here;
physical packing, routing and compression are separate. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open scoped BigOperators

def forwardDifference (a : ℝ) (p : ℝ → ℝ) : ℝ → ℝ := fun x => p (x+a)-p x

def binarySignedSum (p : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0,x => p x
  | n+1,x => binarySignedSum p n (x+(2:ℝ)^n)-binarySignedSum p n x

theorem binarySignedSum_eq_difference (p : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    binarySignedSum p (n+1) x = forwardDifference ((2:ℝ)^n) (binarySignedSum p n) x := rfl

/-- Exact signed sums of the two parity classes; each node has multiplicity
one by binary encoding. `degreeDrop` is the standard polynomial identity
Δ_a lowers degree by one, including vanishing constants. It is exposed
explicitly until its Mathlib polynomial API is connected. -/
def PacketDegreeDrop : Prop := ∀ (k : ℕ) (p : Polynomial ℝ) (a : ℝ), p.natDegree ≤ k →
  ∃ q : Polynomial ℝ, (k=0 → q=0) ∧ q.natDegree ≤ k-1 ∧
    ∀ x, q.eval x = forwardDifference a p.eval x

theorem binarySignedSum_difference_comm (f : ℝ → ℝ) (a : ℝ) (j : ℕ) (x : ℝ) :
    binarySignedSum (forwardDifference a f) j x = forwardDifference a (binarySignedSum f j) x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    simp only [binarySignedSum,ih,forwardDifference]
    rw [show x+a+(2:ℝ)^j = x+(2:ℝ)^j+a by ring]
    ring

theorem binary_packet_vanishes (drop : PacketDegreeDrop) (k : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ k) :
    ∀ x, binarySignedSum p.eval (k+1) x = 0 := by
  induction k generalizing p with
  | zero =>
    obtain ⟨r,hr,_,heval⟩ := drop 0 p 1 hp
    intro x
    simpa [binarySignedSum,forwardDifference,hr rfl] using (heval x).symm
  | succ m ih =>
    obtain ⟨r,_,hr,heval⟩ := drop (m+1) p ((2:ℝ)^(m+1)) hp
    have hr' : r.natDegree ≤ m := by simpa using hr
    intro x
    have hzero := ih r hr' x
    rw [show r.eval = forwardDifference ((2:ℝ)^(m+1)) p.eval from funext heval,binarySignedSum_difference_comm] at hzero
    exact hzero

/-- The numerical balance used in the physical construction. These
weights are real after the actual child count and ratio are fixed. -/
theorem packet_total_weight (d M : ℕ) (hd : 2 ≤ d) (hM : 0 < M) :
    (3*(M:ℝ)^(d-2)) * ((M:ℝ)⁻¹)^(d-2) = 3 := by
  rw [inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (by exact_mod_cast (Nat.ne_of_gt hM))),mul_one]

-- Remaining d≥3 producer: actual parity-node enumeration (and drop lemma),
-- packet placement, three separated networks with full entrance bases,
-- positive junctions and d=3 detour, complete root trial on all cut faces,
-- compression conjugacy and final frozen shear, kernel separation and
-- determinant estimate in the varying S_h norm; actual complex roots.
end RitzPk
