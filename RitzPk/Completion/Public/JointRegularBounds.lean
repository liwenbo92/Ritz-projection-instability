import RitzPk.Completion.Public.RegularHolderPowers

/-!
# Uniform ambient constants and the initial transport estimates

The same changes of variables give all estimates below.  We retain the
Lipschitz constants before the existential projection to the geometric
transport record, and use the prescribed initial derivative modulus.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter Metric
open scoped Topology NNReal

variable {d m k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {hd : 2 ≤ d}
  {C : StructuralConstants d Ω} {ell Λ ν : ℝ} {R : FixedRealization Ω}
  {F : StrongFamily Ω k hd .nonnegative C ell Λ ν} {G : RegularGeometryConstants}
  {A B b : ℝ}

/-- The constants hold globally in both directions, even at stage zero. -/
structure UniformTransportBounds (X : RegularTransportExtras R m k hd C ell Λ ν F) :
    Prop where
  initial : ∀ J, LipschitzWith 2 (X.initial J).forward ∧
    LipschitzWith 2 (X.initial J).inverse
  interstage : ∀ i j (hij : i ≤ j), LipschitzWith (2*2) (X.interstage i j hij).forward ∧
    LipschitzWith (2*2) (X.interstage i j hij).inverse

/-- The point maps of the actual transports give the ambient change of
variables, in addition to the cocycle of the Sobolev operators. -/
theorem RegularTransportExtras.forward_eq_initial_comp_inverse
    (X : RegularTransportExtras R m k hd C ell Λ ν F) (i j : ℕ) (hij : i ≤ j) :
    (X.interstage i j hij).forward = (X.initial j).forward ∘ (X.initial i).inverse := by
  funext x
  rw [Function.comp_apply, X.initialForwardCocycle i j hij, (X.initial i).forward_inverse]

/-- Initial estimates at every stage in the same notation as the
interstage modulus estimates. -/
structure InitialModulusRates (X : RegularTransportExtras R m k hd C ell Λ ν F)
    (ω : ℝ → ℝ) (A : ℝ) : Prop where
  modulus_eq_original : ω = oldDerivativeModulus R
  value : ∀ j x, x ∈ (Ω : Set (E d)) →
    dist ((X.initial j).forward x) x ≤ A*(X.mesh j).maxDiameter*ω (A*(X.mesh j).maxDiameter)
  lip : ∀ j x, x ∈ (Ω : Set (E d)) → ∀ y ∈ (Ω : Set (E d)),
    dist ((X.initial j).forward x-x) ((X.initial j).forward y-y) ≤
      A*ω (A*(X.mesh j).maxDiameter)*dist x y
  inverseValue : ∀ j x, x ∈ (Ω : Set (E d)) →
    dist ((X.initial j).inverse x) x ≤ A*(X.mesh j).maxDiameter*ω (A*(X.mesh j).maxDiameter)
  inverseLip : ∀ j x, x ∈ (Ω : Set (E d)) → ∀ y ∈ (Ω : Set (E d)),
    dist ((X.initial j).inverse x-x) ((X.initial j).inverse y-y) ≤
      A*ω (A*(X.mesh j).maxDiameter)*dist x y

theorem InitialModulusRates.quadratic {X : RegularTransportExtras R m k hd C ell Λ ν F}
    {ω : ℝ → ℝ} (P : InitialModulusRates X ω A)
    (hA : 0 < A) (hb : b*A^2 ≤ B) (hw : ∀ t, 0 ≤ t → ω t ≤ b*t) :
    InitialPowerRates X 1 B := by
  have h (j : ℕ) := InterstageModulusRates.quadratic_scalar hA hb hw
    (Geometry.FixedChart.diameters_pos (by omega : 0 < d) (X.mesh j)).2.le
  exact ⟨fun j x hx => (P.value j x hx).trans (h j).1,
    fun j x hx y hy => (P.lip j x hx y hy).trans
      (mul_le_mul_of_nonneg_right (h j).2 dist_nonneg),
    fun j x hx => (P.inverseValue j x hx).trans (h j).1,
    fun j x hx y hy => (P.inverseLip j x hx y hy).trans
      (mul_le_mul_of_nonneg_right (h j).2 dist_nonneg)⟩

namespace ReconstructedStages

theorem uniformTransportBounds (Q : ReconstructedStages R m F G A) (hk : 1 ≤ k) :
    UniformTransportBounds (Q.transport hk) :=
  ⟨fun j => ⟨(Q.changeMap j).lipschitz hd, (Q.changeMap j).inverse_lipschitz hd⟩,
    fun i j _ => ⟨(Q.changeMap i).between_lip (Q.changeMap j) hd,
      (Q.changeMap i).between_inv (Q.changeMap j) hd⟩⟩

theorem initialModulusRates (Q : ReconstructedStages R m F G A) (hk : 1 ≤ k)
    (hmono : MonotoneOn (oldDerivativeModulus R) (Ici 0)) (hb : G.transport ≤ B) :
    InitialModulusRates (Q.transport hk) (oldDerivativeModulus R) B := by
  have h := Q.bounds hk
  have ht := Q.transportBound.trans hb
  have hi := h.inverse (Q.geometry hk) hmono ht
  have he (j : ℕ) := InterstageModulusRates.enlarge_scalar (volumeVariation_nonnegative R)
    hmono h.positive (show A ≤ B by linarith only [h.positive, ht])
    (Geometry.FixedChart.diameters_pos (by omega : 0 < d) (Q.mesh j)).2.le
  exact ⟨rfl, fun j x _ => (h.value j x).trans (he j).1,
    fun j x _ y _ => (h.lip j x y).trans (mul_le_mul_of_nonneg_right (he j).2 dist_nonneg),
    fun j x _ => (hi j).1 x, fun j x _ y _ => (hi j).2 x y⟩

end ReconstructedStages
end RitzPk.Completion.Public
