import RitzPk.Completion.Planar.Geometry
import RitzPk.Completion.Planar.Rows
import RitzPk.Seeds.TraceSpectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Trace selection on the actual complete quotient

The characteristic-polynomial trace identity reuses Mathlib's complete
root-multiset theorem. The remainder uses the recovered actual complex
eigenvector and real-pair adapters. No real eigenvalue, simplicity,
dominance, normality or detector premise is introduced.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar
open Filter
open scoped BigOperators Topology

private theorem roots_real_sum_le_card (r : Multiset ℂ)
    (h : ∀ z ∈ r, ‖z‖ ≤ 1) : (r.map Complex.re).sum ≤ (r.card : ℝ) := by
  revert h
  induction r using Multiset.induction_on with
  | empty => intro h; simp
  | @cons z r ih =>
    intro h
    have hz : z.re ≤ 1 := (Complex.re_le_norm z).trans (h z (by simp))
    have hr : ∀ v ∈ r, ‖v‖ ≤ 1 := fun v hv => h v (by simp [hv])
    simpa [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,add_comm]
      using add_le_add hz (ih hr)

/-- The complete root multiset, with algebraic multiplicities. This is a
real-complex compatibility adapter for the standard Mathlib theorem; no
root list or eigenbasis is assumed. -/
theorem real_charpoly_roots_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    (((A.map Complex.ofReal).charpoly.roots.map Complex.re).sum) = Matrix.trace A := by
  classical
  have hreal (s : Multiset ℂ) : (s.map Complex.re).sum = s.sum.re := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons z s ih => simp [Multiset.map_cons,Multiset.sum_cons,ih]
  rw [hreal,← Matrix.trace_eq_sum_roots_charpoly]
  have hsum (s : Finset ι) :
      (∑ i ∈ s,(A i i : ℂ)).re = ∑ i ∈ s,A i i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp [Finset.sum_insert,hi,ih]
  simpa only [Matrix.trace,Matrix.diag,Matrix.map_apply] using hsum Finset.univ

theorem real_matrix_expanding_of_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (htrace : (Fintype.card ι : ℝ) < Matrix.trace A) :
    ∃ z : ℂ, ∃ v : ι → ℂ, v ≠ 0 ∧
      (A.map Complex.ofReal).mulVec v = z • v ∧ 1 < ‖z‖ := by
  classical
  let P := (A.map Complex.ofReal).charpoly
  have hex : ∃ z ∈ P.roots, 1 < ‖z‖ := by
    by_contra hn
    push Not at hn
    have hs := roots_real_sum_le_card P.roots hn
    rw [IsAlgClosed.card_roots_eq_natDegree] at hs
    change (((A.map Complex.ofReal).charpoly.roots.map Complex.re).sum) ≤
      ((A.map Complex.ofReal).charpoly.natDegree : ℝ) at hs
    rw [real_charpoly_roots_trace,Matrix.charpoly_natDegree_eq_dim] at hs
    exact (not_lt_of_ge hs) htrace
  obtain ⟨z,hz,hgain⟩ := hex
  have hroot : (A.map Complex.ofReal).charpoly.IsRoot z :=
    (Polynomial.mem_roots (A.map Complex.ofReal).charpoly_monic.ne_zero).mp hz
  obtain ⟨v,hv,hMv⟩ := matrix_eigenvector_of_charpoly_root (A.map Complex.ofReal) z hroot
  exact ⟨z,v,hv,hMv,hgain⟩

theorem expandingPair_of_trace {X : Type*} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] (M : Module.End ℝ X)
    (htrace : (Module.finrank ℝ X : ℝ) < coefficientTrace M) :
    Nonempty (ExpandingPair M) := by
  exact RitzPk.expandingPair_of_full_matrix_trace M (Module.finBasis ℝ X) htrace

/-- A negative scaled defect at a positive member implies trace expansion.
This elementary step is where finite positive widths replace the singular
limit; no degenerate zero-width mesh enters the final seed. -/
theorem trace_gt_of_negative_defect {k : ℕ} {alpha : ℝ} {p : Parameters}
    (R : PhysicalModel alpha p) (hk : 0 < k)
    (h : p.u*physicalTraceDefect R hk < 0) :
    (Module.finrank ℝ (PlanarState k alpha) : ℝ) <
      coefficientTrace (X := PlanarState k alpha) (coordinateAggregate R hk) := by
  by_contra hn
  have he : coefficientTrace (X := PlanarState k alpha) (coordinateAggregate R hk) ≤
      (Module.finrank ℝ (PlanarState k alpha) : ℝ) := le_of_not_gt hn
  have hnonneg : 0 ≤ p.u*physicalTraceDefect R hk := by
    apply mul_nonneg R.positive.u_pos.le
    exact div_nonneg (sub_nonneg.mpr he) R.positive.epsilon_pos.le
  exact (not_lt_of_ge hnonneg) h

/-- The full physical construction has now selected one genuine finite tuple.
All constants of this tuple are fixed before tree depth and global grading. -/
theorem positiveExpandingMember_exists (k : ℕ) (hk : 0 < k) :
    ∃ alpha : ℝ, ∃ p : Parameters, ∃ R : PhysicalModel alpha p,
      Nonempty (ExpandingPair (X := R.geometry.Trace R.traceGeometry k) (R.aggregate k hk)) := by
  obtain ⟨C⟩ := endpointCalibration_exists k hk
  obtain ⟨A, hA, hgeometry⟩ := geometryWindow_exists
  obtain ⟨alpha, ha, haA, ha', hb⟩ := positive_center_below k hk C A hA
  obtain ⟨L,hA⟩ := physicalRows_exists k hk alpha ha ha' (hgeometry alpha ha haA) C
  obtain ⟨A⟩ := hA
  have hdelta : 0 < 1-alpha := by linarith
  have hneg := eventual_negative_trace_defect
    (fun j => (L.sequence.parameters j).u*physicalTraceDefect (L.sequence.model j) hk)
    (endpointSign k*mixedFunctional alpha (characteristicSource C alpha).val)
    (1-alpha) hb hdelta (scaled_trace_defect_tendsto hk C L A)
  obtain ⟨j,hj⟩ := hneg.exists
  let R := L.sequence.model j
  have hex : Nonempty (ExpandingPair (X := PlanarState k alpha) (coordinateAggregate R hk)) :=
    expandingPair_of_trace (X := PlanarState k alpha) _ (trace_gt_of_negative_defect R hk hj)
  exact ⟨alpha,L.sequence.parameters j,R,actual_expanding_of_coordinate R hk hex⟩

end RitzPk.Completion.Planar
