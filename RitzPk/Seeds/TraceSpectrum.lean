import RitzPk.Seeds.DeterminantSpectrum
import RitzPk.Seeds.PlanarTraceLinear
import Mathlib.RingTheory.Polynomial.Vieta

noncomputable section
set_option autoImplicit false
namespace RitzPk
open scoped BigOperators

private theorem multiset_sum_re_le_card (s : Multiset ℂ)
    (h : ∀ z ∈ s, ‖z‖ ≤ 1) : (s.map Complex.re).sum ≤ (s.card : ℝ) := by
  revert h
  induction s using Multiset.induction_on with
  | empty => intro h; simp
  | @cons z s ih =>
    intro h
    have hz := (Complex.re_le_norm z).trans (h z (by simp))
    have hs : ∀ w ∈ s, ‖w‖ ≤ 1 := fun w hw => h w (by simp [hw])
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    linarith [ih hs]

/-- The standard Vieta coefficient identity is used for a nonconstant
monic polynomial over the algebraically closed complex field. -/
theorem monic_roots_sum_topCoeff (p : Polynomial ℂ) (hp : p.Monic)
    (hn : 0 < p.natDegree) : p.roots.sum = -p.coeff (p.natDegree-1) := by
  have h := Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits p)
    (k := p.natDegree-1) (Nat.sub_le _ _)
  have hindex : p.natDegree-(p.natDegree-1) = 1 := by omega
  rw [hindex,hp.leadingCoeff,one_mul,pow_one] at h
  have he : p.roots.esymm 1 = p.roots.sum := by
    simp [Multiset.esymm,Multiset.powersetCard_one,Multiset.map_map,Function.comp_def]
  rw [he] at h
  linear_combination h

section Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem charpoly_roots_sum_trace (A : Matrix ι ι ℂ) (hn : 0 < Fintype.card ι) :
    A.charpoly.roots.sum = A.trace := by
  have hp : 0 < A.charpoly.natDegree := by simpa only [Matrix.charpoly_natDegree_eq_dim] using hn
  rw [monic_roots_sum_topCoeff A.charpoly A.charpoly_monic hp,
    Matrix.charpoly_natDegree_eq_dim]
  letI : Nonempty ι := Fintype.card_pos_iff.mp hn
  exact (Matrix.trace_eq_neg_charpoly_coeff A).symm

/-- No diagonalizability or normality assumption. -/
theorem matrix_expanding_of_real_trace (A : Matrix ι ι ℂ)
    (htrace : (Fintype.card ι : ℝ) < A.trace.re) :
    ∃ z : ℂ, ∃ v : ι → ℂ, v ≠ 0 ∧ A.mulVec v = z • v ∧ 1 < ‖z‖ := by
  classical
  have hn : 0 < Fintype.card ι := by
    by_contra! h
    have hz : Fintype.card ι = 0 := Nat.eq_zero_of_le_zero h
    letI : IsEmpty ι := Fintype.card_eq_zero_iff.mp hz
    simpa [Matrix.trace,hz] using htrace
  have hex : ∃ z ∈ A.charpoly.roots, 1 < ‖z‖ := by
    by_contra! h
    have hb := multiset_sum_re_le_card A.charpoly.roots h
    have hre : (A.charpoly.roots.map Complex.re).sum = A.trace.re := by
      rw [← charpoly_roots_sum_trace A hn]
      induction A.charpoly.roots using Multiset.induction_on with
      | empty => simp
      | cons z s ih => simp [ih,Complex.add_re]
    rw [hre,IsAlgClosed.card_roots_eq_natDegree,Matrix.charpoly_natDegree_eq_dim] at hb
    exact (not_lt_of_ge hb) htrace
  obtain ⟨z,hz,hγ⟩ := hex
  obtain ⟨v,hv,he⟩ := matrix_eigenvector_of_charpoly_root A z
    ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mp hz)
  exact ⟨z,v,hv,he,hγ⟩

theorem real_matrix_expanding_of_trace (A : Matrix ι ι ℝ)
    (htrace : (Fintype.card ι : ℝ) < A.trace) :
    ∃ z : ℂ, ∃ v : ι → ℂ, v ≠ 0 ∧
      (A.map Complex.ofReal).mulVec v = z • v ∧ 1 < ‖z‖ := by
  apply matrix_expanding_of_real_trace
  simpa [Matrix.trace,Matrix.diag,Matrix.map_apply] using htrace
end Matrix

section Endomorphism
variable {X : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]

/-- Directly consumed by the planar producer after its actual trace defect
has been proved in a full coordinate basis. -/
theorem expandingPair_of_full_matrix_trace (M : Module.End ℝ X)
    (b : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X)
    (htrace : (Module.finrank ℝ X : ℝ) < (LinearMap.toMatrix b b M).trace) :
    Nonempty (ExpandingPair M) := by
  obtain ⟨z,v,hv,hMv,hγ⟩ := real_matrix_expanding_of_trace (LinearMap.toMatrix b b M)
    (by simpa using htrace)
  exact expandingPair_of_matrix_eigenvector b M z v hv hMv hγ

def expandingPair_transport {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (e : X ≃ₗ[ℝ] Y) (M : Module.End ℝ X) (N : Module.End ℝ Y)
    (he : ∀ x, e (M x) = N (e x)) (P : ExpandingPair M) : ExpandingPair N where
  x := e P.x
  y := e P.y
  a := P.a
  b := P.b
  nonzero := by
    rcases P.nonzero with h | h
    · exact Or.inl (fun hz => h (e.injective (hz.trans e.map_zero.symm)))
    · exact Or.inr (fun hz => h (e.injective (hz.trans e.map_zero.symm)))
  first := by rw [← he,P.first,map_sub,map_smul,map_smul]
  second := by rw [← he,P.second,map_add,map_smul,map_smul]
  expands := P.expands
end Endomorphism
end RitzPk
