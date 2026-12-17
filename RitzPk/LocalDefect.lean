import RitzPk.LocalDefectQuantitative

/-! M14 for original, individually bi-Lipschitz full mapped spaces.
The reference geometry is uniform. The physical hypotheses are local on
compact sets, with no physical shape bound on the sequence. -/

noncomputable section
set_option autoImplicit false

namespace RitzPk.LocalDefect
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open Completion Completion.Public
open scoped Classical BigOperators NNReal ENNReal Distributions Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- The interpolation data required below always exist on the given
complete reference lattice. -/
def canonical (B : ℕ → FixedRealization Ω) (k : ℕ) (hk : 1 ≤ k) (j : ℕ) :
    CompleteNodalInterpolation (B j).mesh k :=
  Classical.choice (completeNodalInterpolation_exists (B j).mesh k hk)

/-- The physical error of a fixed finite vector of Ritz competitors
tends to zero under the gradient-infimum hypothesis. -/
theorem exists_coordinate_competitors (hd : 2 ≤ d) (k : ℕ) (B : ℕ → FixedRealization Ω)
    (h : Approximates B k) (φ : Fin d → TestFunction Ω ℝ ⊤) :
    ∃ u : ∀ j, Fin d → ((B j).mesh.pkStage k).V,
      Tendsto (fun j => gradientError (B j).mesh k φ (u j)) atTop (𝓝 0) := by
  let u : ∀ j, Fin d → ((B j).mesh.pkStage k).V :=
    fun j a => ⟨_,((B j).mesh.pkStage k).ritz_mem hd (H01_test Ω (φ a))⟩
  have hrow (a : Fin d) : Tendsto (fun j =>
      ‖H01_gradient Ω (H01_test Ω (φ a)-(show H01 Ω from (u j a).val))‖^2) atTop (𝓝 0) := by
    have hlim := h (H01_test Ω (φ a))
    simp_rw [fun M => bestError_eq M k hd (H01_test Ω (φ a))] at hlim
    simpa only [zero_pow (by decide : 2 ≠ 0)] using hlim.pow 2
  have hs := tendsto_finsetSum Finset.univ (fun a _ => hrow a)
  refine ⟨u,?_⟩
  simpa only [gradientError,Finset.sum_const_zero,Real.sqrt_zero] using hs.sqrt

/-- The power estimate yields necessity without an appeal to a qualitative
compactness argument for the residuals. -/
theorem consistent_of_approximation (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k) (B : ℕ → FixedRealization Ω)
    (fine : Fine B) (reference : ReferenceGeometry B)
    (inverse : InverseControl B) (neighbors : NeighborControl B)
    (I : ∀ j, CompleteNodalInterpolation (B j).mesh k) (h : Approximates B k) :
    Consistent B k I := by
  intro K hK hKΩ
  obtain ⟨_,_,_,_,φ,_,A,_,hA⟩ := quantitative_cutoff hd k hk B fine reference inverse neighbors
    K hK hKΩ
  obtain ⟨u,hu⟩ := exists_coordinate_competitors hd k B h φ
  let η := fun j => gradientError (B j).mesh k φ (u j)
  have hpow := hu.rpow_const_nhds_zero (by positivity : 0 < 4/((d:ℝ)+2))
  have hlim : Tendsto (fun j => ENNReal.ofReal (A*(η j^(4/((d:ℝ)+2)) + η j^2)))
      atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),zero_add,mul_zero,ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal ((hpow.add (hu.pow 2)).const_mul A)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hA] with j hj
  exact hj (I j) (u j) (η j) le_rfl

/-- The sufficient direction needs no neighbor comparison. -/
theorem approximation_of_consistent (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (B : ℕ → FixedRealization Ω) (fine : Fine B) (reference : ReferenceGeometry B)
    (inverse : InverseControl B) (I : ∀ j, CompleteNodalInterpolation (B j).mesh k)
    (h : Consistent B k I) : Approximates B k :=
  (approximation_iff_density B k hd).mpr
    (density_of_consistent k hk B fine reference inverse I h)

/-- The local inverse derivative and vertex-neighbor criterion in physical
gradient best approximation, on this exact sequence. -/
theorem M14_inverse_neighbor (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k) (B : ℕ → FixedRealization Ω)
    (fine : Fine B) (reference : ReferenceGeometry B)
    (inverse : InverseControl B) (neighbors : NeighborControl B)
    (I : ∀ j, CompleteNodalInterpolation (B j).mesh k) :
    Approximates B k ↔ Consistent B k I :=
  ⟨consistent_of_approximation hd k hk B fine reference inverse neighbors I,
    approximation_of_consistent hd k hk B fine reference inverse I⟩

/-- Equivalent formulation for actual Ritz convergence in the full graph norm. -/
theorem M14_ritz_iff (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k) (B : ℕ → FixedRealization Ω)
    (fine : Fine B) (reference : ReferenceGeometry B)
    (inverse : InverseControl B) (neighbors : NeighborControl B)
    (I : ∀ j, CompleteNodalInterpolation (B j).mesh k) :
    RitzConverges B k hd ↔ Consistent B k I :=
  (approximation_iff_ritz B k hd).symm.trans
    (M14_inverse_neighbor hd k hk B fine reference inverse neighbors I)

/-- If the inverse derivative bound is global, the entire domain can be
used instead of all interior compact sets. Neighbor comparability stays local. -/
theorem M14_global_inverse_neighbor (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (B : ℕ → FixedRealization Ω) (fine : Fine B) (reference : ReferenceGeometry B)
    (inverse : GlobalInverse B) (neighbors : NeighborControl B)
    (I : ∀ j, CompleteNodalInterpolation (B j).mesh k) :
    Approximates B k ↔
      Tendsto (fun j => (I j).coordinateDefectSquared (Ω : Set (E d))) atTop (𝓝 0) := by
  have localInverse : InverseControl B := by
    obtain ⟨L,hL,hInv⟩ := inverse
    exact fun _ _ _ => ⟨L,hL,Eventually.of_forall (fun j i _ => hInv j i)⟩
  exact (M14_inverse_neighbor hd k hk B fine reference localInverse neighbors I).trans
    (local_iff_global k hk B reference inverse I)

/-- The alternative local two-sided metric criterion. -/
theorem M14_two_sided (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k) (B : ℕ → FixedRealization Ω)
    (fine : Fine B) (reference : ReferenceGeometry B) (normalized : MetricControl B)
    (I : ∀ j, CompleteNodalInterpolation (B j).mesh k) :
    Approximates B k ↔ Consistent B k I :=
  (approximation_iff_density B k hd).trans
    (density_iff_two_sided hd k hk B fine reference normalized I)

end RitzPk.LocalDefect
