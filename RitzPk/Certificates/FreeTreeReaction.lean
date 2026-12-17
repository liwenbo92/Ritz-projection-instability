import RitzPk.Certificates.TreePhysicalBridge
import RitzPk.Interface.PatchEnergyAction

/-! Complete free outer-trace reaction. The Dirichlet trial-space bound
in PhysicalTreeDepth is sufficient for a Ritz estimate on that domain,
but does not imply H §10's canonical all-free-probe premise. This file
requires the actual matched free fields on the whole enclosing patch.
It derives their reaction from the core response and full collar term.
The geometry must produce the splitPairing and finite trace/collar bounds
for this entire space, including nonzero outer traces. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set
variable {d : ℕ} {H X ι τ : Type*} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
  [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] [Fintype ι] [Fintype τ]

structure FreeTreeReaction (F : ResponseFrame H X ι) (C : RealAction X) (hC : actionPSD C)
    (n : ℕ) (degree : τ → ℕ) (cells : τ → Set (E d)) (Br Bc : ℝ) where
  dual : X →ₗ[ℝ] matchedLocalPk degree cells
  read : matchedLocalPk degree cells → TreeField H X ι n
  legal : ∀ p, F.treeLegal (read p)
  collar : X → matchedLocalPk degree cells → ℝ
  splitPairing : ∀ x p, matchedEnergy (dual x) p =
    F.treePair C (F.treeMinimizer C hC n x) (read p)+collar x p
  rootBound : ∀ p M, 0 ≤ M → (∀ i y, y ∈ cells i → |(p.val i).val y| ≤ M) →
    F.upper (F.treeRoot (read p)) (F.treeRoot (read p)) ≤ (Br*M)^2
  collarBound : ∀ x p M, 0 ≤ M → (∀ i y, y ∈ cells i → |(p.val i).val y| ≤ M) →
    |collar x p| ≤ Bc*Real.sqrt (F.upper x x)*M

/-- The complete free-probe bound, in precisely the form used by
fullAffineP_localReaction_lower_bound and the canonical host input.
No boundary condition on p is introduced by this lemma. -/
theorem FreeTreeReaction.bound {F : ResponseFrame H X ι} {C : RealAction X} {hC : actionPSD C}
    {n : ℕ} {degree : τ → ℕ} {cells : τ → Set (E d)} {Br Bc : ℝ}
    (P : FreeTreeReaction F C hC n degree cells Br Bc) (hs : actionSymmetric C)
    (hn : 0 < n) (hBr : 0 ≤ Br) (x : X) (p : matchedLocalPk degree cells) (M : ℝ) (hM : 0 ≤ M)
    (hp : ∀ i y, y ∈ cells i → |(p.val i).val y| ≤ M) :
    |matchedEnergy p (P.dual x)| ≤ (Br+Bc)*Real.sqrt (F.upper x x)*M := by
  let A := (F.responseIter C hC n).val
  let y := F.treeRoot (P.read p)
  have hupper (z : X) : A z z ≤ F.upper z z := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    dsimp [A]; rw [hm]
    exact (F.response_bounds _ (F.responseIter_symm C hC hs m) _).2 z
  have hAx : 0 ≤ A x x := (F.responseIter C hC n).property x
  have hAy : 0 ≤ A y y := (F.responseIter C hC n).property y
  have hUx := hAx.trans (hupper x)
  have hcs := action_cauchy_sq A (F.responseIter_symm C hC hs n) (F.responseIter C hC n).property x y
  have hq := hcs.trans (mul_le_mul (hupper x) ((hupper y).trans (P.rootBound p M hM hp)) hAy hUx)
  have hsq : (Br*Real.sqrt (F.upper x x)*M)^2 = F.upper x x*(Br*M)^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hUx]; ring
  rw [← hsq,← sq_abs (A x y)] at hq
  have hpos : 0 ≤ Br*Real.sqrt (F.upper x x)*M := by positivity
  have hbound : |A x y| ≤ Br*Real.sqrt (F.upper x x)*M := by
    nlinarith [abs_nonneg (A x y)]
  rw [matchedEnergy_symm,P.splitPairing,F.treeMinimizer_pairing C hC hs x _ (P.legal p)]
  change |A x y+P.collar x p| ≤ _
  calc
    _ ≤ |A x y|+|P.collar x p| := abs_add_le _ _
    _ ≤ Br*Real.sqrt (F.upper x x)*M+Bc*Real.sqrt (F.upper x x)*M := add_le_add hbound (P.collarBound x p M hM hp)
    _ = _ := by ring
end RitzPk
