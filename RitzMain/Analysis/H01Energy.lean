import RitzMain.Analysis.H01Closure
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.InnerProductSpace.Subspace

/-!
The actual Dirichlet Hilbert model of H01 on a bounded open set.

H01 itself retains the maximum product norm of its value/gradient graph.
That norm is not asserted to be an inner-product norm. Instead the actual
gradient image is a submodule of the genuine vector-valued Lebesgue L2
Hilbert space. Poincare makes the gradient antilipschitz, so its image is
closed and complete, and the graph is continuously linearly equivalent to
this Hilbert model. The inherited inner product equals the actual global
and domain-restricted Euclidean Dirichlet integrals.
-/

noncomputable section
set_option autoImplicit false

namespace RitzMain.Analysis.Sobolev
open MeasureTheory Set
open scoped NNReal

variable {d : ℕ}

/-- Completeness comes from the actual closed H1 graph in two genuine L2
spaces, without an inner product on their ordinary maximum-norm product. -/
instance H01_completeSpace (Ω : TopologicalSpace.Opens (E d)) : CompleteSpace (H01 Ω) :=
  (H01_isClosed Ω).completeSpace_coe

theorem exists_H01_gradient_antilipschitz (hd : 2 ≤ d)
    (Ω : TopologicalSpace.Opens (E d)) (hΩ : Bornology.IsBounded (Ω : Set (E d))) :
    ∃ K : ℝ≥0, 0 < K ∧ AntilipschitzWith K (H01_gradient Ω) := by
  obtain ⟨K, hK, hbound⟩ := exists_H01_gradient_norm_equivalence hd Ω hΩ
  refine ⟨⟨K, hK.le⟩, by exact_mod_cast hK, ?_⟩
  apply (H01_gradient Ω).antilipschitz_of_bound
  exact fun u => (hbound u).2

theorem H01_gradient_isClosed_range (hd : 2 ≤ d)
    (Ω : TopologicalSpace.Opens (E d)) (hΩ : Bornology.IsBounded (Ω : Set (E d))) :
    IsClosed (Set.range (H01_gradient Ω)) := by
  obtain ⟨K, _hK, hanti⟩ := exists_H01_gradient_antilipschitz hd Ω hΩ
  exact hanti.isClosed_range (H01_gradient Ω).uniformContinuous

/-- This submodule inherits its norm and real inner product from the actual
Euclidean vector-valued L2 space. Closedness is proved for bounded Ω below. -/
def H01Energy (Ω : TopologicalSpace.Opens (E d)) : Submodule ℝ (GradientL2 d) :=
  (H01_gradient Ω).range

theorem H01Energy_isClosed (hd : 2 ≤ d)
    (Ω : TopologicalSpace.Opens (E d)) (hΩ : Bornology.IsBounded (Ω : Set (E d))) :
    IsClosed (H01Energy Ω : Set (GradientL2 d)) := by
  change IsClosed (Set.range (H01_gradient Ω))
  exact H01_gradient_isClosed_range hd Ω hΩ

/-- Use this theorem as a local CompleteSpace instance for the Dirichlet
Hilbert space under the displayed ordinary domain hypotheses. -/
theorem H01Energy_completeSpace (hd : 2 ≤ d)
    (Ω : TopologicalSpace.Opens (E d)) (hΩ : Bornology.IsBounded (Ω : Set (E d))) :
    CompleteSpace (H01Energy Ω) :=
  (H01Energy_isClosed hd Ω hΩ).completeSpace_coe

/-- The actual graph and its closed gradient image are continuously linearly
equivalent. This is not an isometry for the graph's maximum product norm. -/
def H01Energy_equiv (hd : 2 ≤ d)
    (Ω : TopologicalSpace.Opens (E d)) (hΩ : Bornology.IsBounded (Ω : Set (E d))) :
    H01 Ω ≃L[ℝ] H01Energy Ω :=
  (H01_gradient Ω).equivRange (H01_gradient_injective hd Ω hΩ)
    (H01_gradient_isClosed_range hd Ω hΩ)

theorem H01Energy_equiv_coe (hd : 2 ≤ d)
    (Ω : TopologicalSpace.Opens (E d)) (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (u : H01 Ω) :
    (H01Energy_equiv hd Ω hΩ u : GradientL2 d) = H01_gradient Ω u := rfl

theorem H01Energy_equiv_symm_gradient (hd : 2 ≤ d)
    (Ω : TopologicalSpace.Opens (E d)) (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (g : H01Energy Ω) :
    H01_gradient Ω ((H01Energy_equiv hd Ω hΩ).symm g) = (g : GradientL2 d) := by
  exact congrArg (fun z : H01Energy Ω => (z : GradientL2 d))
    ((H01Energy_equiv hd Ω hΩ).apply_symm_apply g)

theorem H01Energy_equiv_norm (hd : 2 ≤ d)
    (Ω : TopologicalSpace.Opens (E d)) (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (u : H01 Ω) : ‖H01Energy_equiv hd Ω hΩ u‖ = ‖H01_gradient Ω u‖ := rfl

/-- The physical isotropic Dirichlet form on actual H01 graph elements. -/
def H01_dirichlet (Ω : TopologicalSpace.Opens (E d)) (u v : H01 Ω) : ℝ :=
  inner ℝ (H01_gradient Ω u) (H01_gradient Ω v)

theorem H01_dirichlet_integrable (Ω : TopologicalSpace.Opens (E d)) (u v : H01 Ω) :
    Integrable (fun x : E d => inner ℝ (H01_gradient Ω u x) (H01_gradient Ω v x)) volume :=
  L2.integrable_inner (𝕜 := ℝ) (H01_gradient Ω u) (H01_gradient Ω v)

theorem H01_dirichlet_eq_integral (Ω : TopologicalSpace.Opens (E d)) (u v : H01 Ω) :
    H01_dirichlet Ω u v =
      ∫ x : E d, inner ℝ (H01_gradient Ω u x) (H01_gradient Ω v x) := rfl

/-- The actual gradient vanishes almost everywhere outside Ω by the H01
test-closure theorem, so the integral is literally the domain integral. -/
theorem H01_dirichlet_eq_setIntegral (Ω : TopologicalSpace.Opens (E d)) (u v : H01 Ω) :
    H01_dirichlet Ω u v =
      ∫ x in (Ω : Set (E d)), inner ℝ (H01_gradient Ω u x) (H01_gradient Ω v x) := by
  rw [H01_dirichlet_eq_integral]
  symm
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [(H01_zero_outside Ω u.property).2] with x hx
  intro hxΩ
  change inner ℝ ((u : GraphL2 d).2 x) ((v : GraphL2 d).2 x) = 0
  rw [hx hxΩ, inner_zero_left]

theorem H01Energy_equiv_inner (hd : 2 ≤ d)
    (Ω : TopologicalSpace.Opens (E d)) (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (u v : H01 Ω) :
    inner ℝ (H01Energy_equiv hd Ω hΩ u) (H01Energy_equiv hd Ω hΩ v) =
      H01_dirichlet Ω u v := rfl

/-- The Hilbert model's inherited inner product is exactly the physical
Euclidean Lebesgue gradient integral, with coefficient I. -/
theorem H01Energy_equiv_inner_eq_setIntegral (hd : 2 ≤ d)
    (Ω : TopologicalSpace.Opens (E d)) (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (u v : H01 Ω) :
    inner ℝ (H01Energy_equiv hd Ω hΩ u) (H01Energy_equiv hd Ω hΩ v) =
      ∫ x in (Ω : Set (E d)), inner ℝ (H01_gradient Ω u x) (H01_gradient Ω v x) := by
  rw [H01Energy_equiv_inner, H01_dirichlet_eq_setIntegral]

theorem H01_dirichlet_self_eq_norm_gradient_sq (Ω : TopologicalSpace.Opens (E d))
    (u : H01 Ω) : H01_dirichlet Ω u u = ‖H01_gradient Ω u‖ ^ 2 := by
  exact real_inner_self_eq_norm_sq _

theorem H01_dirichlet_self_eq_zero_iff (hd : 2 ≤ d)
    (Ω : TopologicalSpace.Opens (E d)) (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (u : H01 Ω) : H01_dirichlet Ω u u = 0 ↔ u = 0 := by
  rw [H01_dirichlet_self_eq_norm_gradient_sq, sq_eq_zero_iff, norm_eq_zero]
  constructor
  · intro h
    apply H01_gradient_injective hd Ω hΩ
    simpa only [map_zero] using h
  · rintro rfl
    exact (H01_gradient Ω).map_zero

end RitzMain.Analysis.Sobolev
