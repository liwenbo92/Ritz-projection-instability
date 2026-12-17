import RitzPk.Completion.Public.TwinProbe
import RitzPk.Completion.Inputs.OpenHostSeriesBase

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.PolynomialHistory.Twin
open RitzMain.Analysis.Sobolev RitzPk.Completion.Inputs
open scoped BigOperators Distributions

variable {d k j : ℕ} {Ω B V : TopologicalSpace.Opens (E d)}
    {hd : 2 ≤ d} {C : StructuralConstants d B} {ell Λ ν : ℝ}
    {F : StrongFamily B k hd .nonnegative C ell Λ ν}

/-- The pairing is exact, including its sign. No coefficient sign or
summability of the unweighted family is required. -/
theorem series_pairing (Z : OpenHostSources Ω) (a : ℕ → ℝ)
    (hs : Summable (fun t => a t • H01_test Ω (Z.source t))) (hB : Ω ≤ B)
    (i : ℕ) (P : Probe F j (Z.host i)) (hp : Z.profile i = P.profile) :
    H01_dirichlet B (H01_inclusion hB (Z.input a)) P.dual =
      a i * (C.signal * C.growth ^ j * P.reaction) := by
  let L : H01 Ω →L[ℝ] ℝ := (dirichletFunctional B P.dual).comp
    (H01_inclusion hB).toContinuousLinearMap
  have term (t : ℕ) :
      L (a t • H01_test Ω (Z.source t)) =
        a t * H01_dirichlet B
          (H01_inclusion ((Z.inside t).trans hB) (H01_test (Z.host t) (Z.profile t))) P.dual := by
    rw [map_smul,smul_eq_mul,Z.source_inclusion]
    exact congrArg (fun r : ℝ => a t * r)
      (dirichletFunctional_apply B P.dual
        (H01_inclusion ((Z.inside t).trans hB) (H01_test (Z.host t) (Z.profile t))))
  rw [← dirichletFunctional_apply]
  change L (∑' t, a t • H01_test Ω (Z.source t)) = _
  rw [ContinuousLinearMap.map_tsum _ hs,tsum_eq_single i]
  · rw [term i,hp]
    exact congrArg (fun r : ℝ => a i * r) P.signal
  · intro t hti
    rw [term t,P.cross_zero ((Z.inside t).trans hB) (Z.disjoint hti),mul_zero]

theorem series_lower (Z : OpenHostSources Ω) (a : ℕ → ℝ)
    (hs : Summable (fun t => a t • H01_test Ω (Z.source t))) (hB : Ω ≤ B)
    (i : ℕ) (P : Probe F j (Z.host i)) (hp : Z.profile i = P.profile) :
    a i * (C.signal * C.growth ^ j) ≤
      (physicalEssentialSup B ((F.stage j).ambientOperator B (F.inner j) hd
        (H01_inclusion hB (Z.input a)))).toReal := by
  apply P.output_lower
  rw [series_pairing Z a hs hB i P hp,mul_assoc (a i)]
  exact le_abs_self _

/-- A catalogue can identify a chosen host by equality after enumeration.
Only the host index of the test function depends on that identification. -/
theorem series_lower_at (Z : OpenHostSources Ω) (a : ℕ → ℝ)
    (hs : Summable (fun t => a t • H01_test Ω (Z.source t))) (hB : Ω ≤ B)
    (i : ℕ) (P : Probe F j V) (hv : Z.host i = V) (hp : HEq (Z.profile i) P.profile) :
    a i * (C.signal * C.growth ^ j) ≤
      (physicalEssentialSup B ((F.stage j).ambientOperator B (F.inner j) hd
        (H01_inclusion hB (Z.input a)))).toReal := by
  subst V
  exact series_lower Z a hs hB i P (eq_of_heq hp)

end RitzPk.Completion.Public.PolynomialHistory.Twin
