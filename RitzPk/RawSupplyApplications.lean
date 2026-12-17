import RitzPk.RawSupplyInverse
import RitzPk.RawSupplyEndpoints

/-!
# Applying the uniform jet estimates to the original and completed rows

The budget for every order can be chosen from the data and the two
completion constants alone, before a grading is supplied.
-/

noncomputable section
set_option autoImplicit false

namespace RitzPk.RawSupply
open RitzMain.Analysis.Sobolev Completion Completion.Public Completion.Inputs
open Set Filter Metric
open scoped Topology

variable {d k : ℕ} {O : TopologicalSpace.Opens (E d)}

namespace Data
variable (S : Data O)

theorem jets (hd : 0 < d) (m : ℕ) :
    Jets (S.mesh ((S.plan hd).shift + m)) S.q (S.plan hd).L S.C where
  metric := (S.plan hd).normalized m
  small := (S.plan hd).small m
  polynomial := ((S.plan hd).level m).onReference
  higher j hj hjq i x hx := ((S.plan hd).level m).higher j hj hjq i x (interior_subset hx)

def originalBudget (hd : 0 < d) {m : ℕ} (hm : 1 ≤ m) :
    Budget hd S.q m (S.plan hd).L S.C :=
  Classical.choice (budget_exists hd S.q hm (S.plan hd).L_pos S.C)

def coefficients (G : P27CompletionConstants) (j : ℕ) : ℝ := G.derivativeFactor * S.C j

def completedBudget (hd : 0 < d) (G : P27CompletionConstants) {m : ℕ} (hm : 1 ≤ m) :
    Budget hd S.q m G.normalized (S.coefficients G) :=
  Classical.choice (budget_exists hd S.q hm G.normalized_pos (S.coefficients G))

/-- A direct application to the I06 replacement, with the original
solution degree, profile, energy and stage identities unaffected. -/
theorem I06_jets {hd : 2 ≤ d} {ε : ℝ} {U : CommonInput O ε}
    {G : P27CompletionConstants} {C : StructuralConstants d S.ambient}
    {Λ ν : ℝ} {F : StrongFamily S.ambient k hd .nonnegative C S.ell Λ ν}
    (X : PrescribedEntryExtras (S.entry (by omega)) U G k hd C Λ ν F) (J : ℕ) :
    Jets (X.replace J).mesh S.q G.normalized (S.coefficients G) where
  metric := X.normalized J
  small := (X.replace J).maximumUpper.trans
    ((S.plan (by omega)).small (linearLevel X.offset X.slope J))
  polynomial := X.polynomial_geometry J
  higher := by
    intro j hj hjq i x hx
    unfold coefficients
    rw [← S.forward_eq (by omega) hj hjq]
    exact X.higherForward j hj hjq J i x (interior_subset hx)

/-- The closed-cell inverse estimate for the I06 row. The representative
is produced from the mesh and independent of the chosen order. -/
theorem I06_inverse {hd : 2 ≤ d} {ε : ℝ} {U : CommonInput O ε}
    {G : P27CompletionConstants} {C : StructuralConstants d S.ambient}
    {Λ ν : ℝ} {F : StrongFamily S.ambient k hd .nonnegative C S.ell Λ ν}
    (X : PrescribedEntryExtras (S.entry (by omega)) U G k hd C Λ ν F)
    (J r : ℕ) (hr : 1 ≤ r) (hrq : r ≤ S.q+1) (i : Fin (X.replace J).mesh.n)
    (x : E d) (hx : x ∈ ((X.replace J).mesh.T i).cell) :
    ‖iteratedFDeriv ℝ r (((S.I06_jets X J).mesh (by omega)).T i).inverse x‖ ≤
      (S.completedBudget (by omega) G (Nat.succ_pos S.q)).constants.inverse r *
        diam ((X.replace J).mesh.T i).cell ^ (-(r : ℝ)) :=
  (S.completedBudget (by omega) G (Nat.succ_pos S.q)).inverse_bound
    (S.I06_jets X J) r hr hrq i x hx

end Data

end RitzPk.RawSupply
