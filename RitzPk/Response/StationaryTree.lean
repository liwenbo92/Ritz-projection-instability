import RitzPk.Response.FiniteTree

/-! Whole stationary tree storage and actual product-cap comparison.
The physical gluing and cap-minimizing lift theorem must identify the
recursive fields and quadratic energies with the complete physical mesh. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open scoped BigOperators
variable {H X ι : Type*} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
  [AddCommGroup X] [Module ℝ X] [Fintype ι]
namespace ResponseFrame
variable (F : ResponseFrame H X ι) (S : F.FixedResponse)

def stationaryTree : (n : ℕ) → X → TreeField H X ι n
  | 0,x => .terminal x
  | n+1,x => .frame (F.lift S.S S.psd x) (fun i => stationaryTree n (F.transfer S i x))

theorem stationaryTree_root (n : ℕ) (x : X) : F.treeRoot (F.stationaryTree S n x) = x := by
  cases n with
  | zero => rfl
  | succ n => exact F.lift_trace _ _ x

theorem stationaryTree_legal (n : ℕ) (x : X) : F.treeLegal (F.stationaryTree S n x) := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    intro i
    exact ⟨ih _, F.stationaryTree_root S n _⟩

theorem stationaryTree_energy (n : ℕ) (x : X) : F.treeEnergy S.S (F.stationaryTree S n x) = S.S x x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [stationaryTree,treeEnergy,ih]
    exact (F.fixed_energy S x).symm

theorem stationaryTree_leaf (n : ℕ) (x : X) :
    F.treeLeafEnergy S.S (F.stationaryTree S n x) = leafMass (F.transfer S) F.weight (fun y => S.S y y) n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [stationaryTree,treeLeafEnergy,leafMass,ih]

theorem stationaryTree_leaf_decay (θ : ℝ) (hθ : 0 ≤ θ) (hfloor : ∀ x, (1-θ)*S.S x x ≤ F.lower x x)
    (n : ℕ) (x : X) : F.treeLeafEnergy S.S (F.stationaryTree S n x) ≤ θ^n*S.S x x := by
  rw [F.stationaryTree_leaf S]
  exact F.fixed_leaf_decay S θ hθ hfloor n x

/-- H (3.6) stationary competitor upper bound for product PSD cap C.
The normalized c≥1 matters in multiplying the leaf-storage estimate. -/
theorem stationaryTree_loaded_upper (θ c : ℝ) (hθ : 0 ≤ θ) (hc : 1 ≤ c)
    (hfloor : ∀ x, (1-θ)*S.S x x ≤ F.lower x x) (C : RealAction X)
    (hdom : ∀ x, C x x ≤ c*S.S x x) (n : ℕ) (x : X) :
    F.treeEnergy C (F.stationaryTree S n x) ≤ (1+(c-1)*θ^n)*S.S x x := by
  rw [F.treeEnergy_terminal_change S.S C,F.stationaryTree_energy]
  have hΔ : actionLE (C-S.S) ((c-1) • S.S) := by
    intro y
    change C y y-S.S y y ≤ (c-1)*S.S y y
    linarith [hdom y]
  have h := F.treeLeafEnergy_mono hΔ (F.stationaryTree S n x)
  rw [F.treeLeafEnergy_smul] at h
  have h' := mul_le_mul_of_nonneg_left (F.stationaryTree_leaf_decay S θ hθ hfloor n x) (sub_nonneg.mpr hc)
  nlinarith

/-- Energy comparison of actual stationary competitor and actual tree
minimizer, prior to identifying the difference with a physical field. -/
theorem stationaryTree_energy_gap (θ c : ℝ) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hc : 1 ≤ c)
    (hfloor : ∀ x, (1-θ)*S.S x x ≤ F.lower x x) (C : RealAction X) (hC : actionPSD C) (hs : actionSymmetric C)
    (hdom : ∀ x, C x x ≤ c*S.S x x) (n : ℕ) (x : X) :
    F.treeEnergy C (F.stationaryTree S n x) - F.treeEnergy C (F.treeMinimizer C hC n x) ≤ c*θ^n*S.S x x := by
  have hu := F.stationaryTree_loaded_upper S θ c hθ hc hfloor C hdom n x
  have hv := (F.responseIter_bracket S θ c hθ hθ1 hc hfloor C hC hs hdom n x).1
  rw [F.treeMinimizer_energy]
  linarith
end ResponseFrame
end RitzPk
