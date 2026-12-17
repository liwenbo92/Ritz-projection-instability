import RitzPk.Response.TreePairing
import RitzPk.Certificates.StageFinish

/-! Boundary between complete recursive minimization and actual physical
finite elements. The geometry producer must construct the two fields,
read every probe (including terminal cap variations), and identify the
physical pairings. The collar is not deleted. Its estimates depend on
one fixed finite collar, not on the depth. Here we derive the full
reaction and field error from those identities, not from an assumed
Ritz lower bound. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped ENNReal BigOperators
variable {d : ℕ} {H X ι : Type*} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
  [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] [Fintype ι]

structure PhysicalTreeDepth (F : ResponseFrame H X ι) (S : F.FixedResponse)
    (C : RealAction X) (hC : actionPSD C) (n : ℕ) (T : TrialStage d) (Broot Bcollar : ℝ) where
  actual : X →ₗ[ℝ] T.V
  stationary : X →ₗ[ℝ] H01 T.D
  -- Restrict the *complete* global probe, and retain its arbitrary outer
  -- trace. The actual cap minimizer is paired against its full cap probe,
  -- not against a chosen cap-minimizing subspace of probes.
  read : T.V → TreeField H X ι n
  legal : ∀ v, F.treeLegal (read v)
  collarPair : X → T.V → ℝ
  splitPairing : ∀ x (v : T.V), H01_dirichlet T.D (actual x : H01 T.D) v =
    F.treePair C (F.treeMinimizer C hC n x) (read v)+collarPair x v
  -- Both fields use the *same* collar for the same root value. The
  -- stationary terminal values use actual C-minimizing cap lifts.
  differenceEnergy : ∀ x, ‖H01_gradient T.D (stationary x-(actual x : H01 T.D))‖^2 =
    F.treeEnergy C (ResponseFrame.treeDifference (F.stationaryTree S n x) (F.treeMinimizer C hC n x))
  rootBound : ∀ v, F.upper (F.treeRoot (read v)) (F.treeRoot (read v)) ≤
    (Broot*(physicalEssentialSup T.D v).toReal)^2
  collarBound : ∀ x v, |collarPair x v| ≤ Bcollar*Real.sqrt (F.upper x x)*(physicalEssentialSup T.D v).toReal

namespace PhysicalTreeDepth
variable {F : ResponseFrame H X ι} {S : F.FixedResponse} {C : RealAction X} {hC : actionPSD C}
  {n : ℕ} {T : TrialStage d} {Broot Bcollar : ℝ}
variable (P : PhysicalTreeDepth F S C hC n T Broot Bcollar)

include P in
theorem response_upper (hs : actionSymmetric C) (hn : 0 < n) (x : X) :
    (F.responseIter C hC n).val x x ≤ F.upper x x := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact (F.response_bounds _ (F.responseIter_symm C hC hs m) _).2 x

/-- Uniform all-probe bound for the actual supported dual. It is not
obtained by setting the outer trace of a probe to zero. -/
theorem allProbe_bound (hs : actionSymmetric C) (hn : 0 < n) (hBr : 0 ≤ Broot) (x : X) (v : T.V) :
    |H01_dirichlet T.D (v : H01 T.D) (P.actual x)| ≤
      (Broot+Bcollar)*Real.sqrt (F.upper x x)*(physicalEssentialSup T.D v).toReal := by
  let A := (F.responseIter C hC n).val
  let y := F.treeRoot (P.read v)
  let m := (physicalEssentialSup T.D v).toReal
  have hcs := action_cauchy_sq A (F.responseIter_symm C hC hs n) (F.responseIter C hC n).property x y
  have hAx : 0 ≤ A x x := (F.responseIter C hC n).property x
  have hAy : 0 ≤ A y y := (F.responseIter C hC n).property y
  have hUx : 0 ≤ F.upper x x := hAx.trans (P.response_upper hs hn x)
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hbound : (A x y)^2 ≤ F.upper x x*(Broot*m)^2 := hcs.trans
    (mul_le_mul (P.response_upper hs hn x) ((P.response_upper hs hn y).trans (P.rootBound v)) hAy hUx)
  have hsq : (Broot*Real.sqrt (F.upper x x)*m)^2 = F.upper x x*(Broot*m)^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hUx]; ring
  have hpos : 0 ≤ Broot*Real.sqrt (F.upper x x)*m := by positivity
  have habs : |A x y| ≤ Broot*Real.sqrt (F.upper x x)*m := by
    rw [← hsq,← sq_abs (A x y)] at hbound
    nlinarith [abs_nonneg (A x y)]
  rw [show H01_dirichlet T.D (v : H01 T.D) (P.actual x) = H01_dirichlet T.D (P.actual x : H01 T.D) v by
    exact real_inner_comm _ _,P.splitPairing,F.treeMinimizer_pairing C hC hs x _ (P.legal v)]
  change |A x y+P.collarPair x v| ≤ _
  calc
    _ ≤ |A x y|+|P.collarPair x v| := abs_add_le _ _
    _ ≤ Broot*Real.sqrt (F.upper x x)*m+Bcollar*Real.sqrt (F.upper x x)*m := add_le_add habs (P.collarBound x v)
    _ = _ := by ring

/-- Tree Pythagoras now supplies a physical L² gradient-difference bound
when the genuine cap-lift and physical gluing identities are discharged. -/
theorem physical_difference_bound (hs : actionSymmetric C) (θ c : ℝ) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hc : 1 ≤ c)
    (hfloor : ∀ x, (1-θ)*S.S x x ≤ F.lower x x) (hdom : ∀ x, C x x ≤ c*S.S x x) (x : X) :
    ‖H01_gradient T.D (P.stationary x-(P.actual x : H01 T.D))‖^2 ≤ c*θ^n*S.S x x := by
  rw [P.differenceEnergy]
  exact F.stationaryTree_difference_bound S θ c hθ hθ1 hc hfloor C hC hs hdom n x

/-- Physical signal error by Cauchy in the actual ambient gradient L².
This uses the full field difference, not only a condensed response. -/
theorem signal_error (w : H01 T.D) (x : X) :
    |H01_dirichlet T.D w (P.stationary x)-H01_dirichlet T.D w (P.actual x)| ≤
      ‖H01_gradient T.D w‖*‖H01_gradient T.D (P.stationary x-(P.actual x : H01 T.D))‖ := by
  unfold H01_dirichlet
  rw [← inner_sub_right, map_sub]
  exact abs_real_inner_le_norm _ _
end PhysicalTreeDepth
end RitzPk
