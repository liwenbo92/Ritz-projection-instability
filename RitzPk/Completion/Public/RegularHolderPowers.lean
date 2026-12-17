import RitzPk.Completion.Public.RegularReconstruction

/-!
# Simultaneous initial and interstage estimates on one reconstructed family

The first derivative modulus contains |t|. Only the diameter is at most
one. Its dilation by the structural constant need not be at most one.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal Classical

variable {d m k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {hd : 2 ≤ d}
  {C : StructuralConstants d Ω} {ell Λ ν : ℝ} {R : FixedRealization Ω}
  {F : StrongFamily Ω k hd .nonnegative C ell Λ ν} {G : RegularGeometryConstants}
  {A B α : ℝ}

def ScaledDerivativePower (R : FixedRealization Ω) (A α B : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 →
    A*t*oldDerivativeModulus R (A*t) ≤ B*t^(1+α) ∧
    A*oldDerivativeModulus R (A*t) ≤ B*t^α

theorem scaledDerivativePower_first (R : FixedRealization Ω) (hA : 0 < A)
    (hp : 0 < α) (hu : α ≤ 1)
    (hreg : ∀ i, TopDerivativeHolder 1 α (R.mesh.T i).forward (R.mesh.T i).refCell) :
    ∃ B : ℝ, A ≤ B ∧ ScaledDerivativePower R A α B := by
  obtain ⟨D,hD,h⟩ := fullVolumeModulus_oscillation_bound R hp hreg
  let B := max A (A*(A+D*A^α))
  refine ⟨B,le_max_left _ _,?_⟩
  intro t ht ht1
  have htp : t ≤ t^α := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' ht.le ht1 hp.le hu
  have hu' : A*oldDerivativeModulus R (A*t) ≤ B*t^α := by
    have hb := h (A*t)
    rw [abs_of_pos (mul_pos hA ht),Real.mul_rpow hA.le ht.le] at hb
    rw [oldDerivativeModulus_eq]
    calc
      _ ≤ A*(A*t+D*(A^α*t^α)) := mul_le_mul_of_nonneg_left hb hA.le
      _ ≤ A*(A*t^α+D*(A^α*t^α)) := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left htp hA.le) le_rfl) hA.le
      _ = A*(A+D*A^α)*t^α := by ring
      _ ≤ B*t^α := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht.le _)
  refine ⟨?_,hu'⟩
  rw [Real.rpow_add ht,Real.rpow_one]
  calc
    _ = t*(A*oldDerivativeModulus R (A*t)) := by ring
    _ ≤ t*(B*t^α) := mul_le_mul_of_nonneg_left hu' ht.le
    _ = _ := by ring

theorem scaledDerivativePower_second (S : RegularRealization Ω m) (hm : 2 ≤ m)
    (hA : 0 < A) :
    ∃ B : ℝ, A ≤ B ∧ ScaledDerivativePower S.toFixedRealization A 1 B := by
  obtain ⟨b,_,hb⟩ := volumeVariation_linear S
  exact ⟨max A (b*A^2),le_max_left _ _,fun _ ht _ =>
    InterstageModulusRates.quadratic_scalar hA (le_max_right _ _) (hb hm) ht.le⟩

/-- This record controls the initial physical maps, also at zero.
It is independent of the separate interstage rate record. -/
structure InitialPowerRates (X : RegularTransportExtras R m k hd C ell Λ ν F) (α B : ℝ) :
    Prop where
  value : ∀ j x, x ∈ (Ω : Set (E d)) →
    dist ((X.initial j).forward x) x ≤ B*(X.mesh j).maxDiameter^(1+α)
  lip : ∀ j x, x ∈ (Ω : Set (E d)) → ∀ y ∈ (Ω : Set (E d)),
    dist ((X.initial j).forward x-x) ((X.initial j).forward y-y) ≤
      B*(X.mesh j).maxDiameter^α*dist x y
  inverseValue : ∀ j x, x ∈ (Ω : Set (E d)) →
    dist ((X.initial j).inverse x) x ≤ B*(X.mesh j).maxDiameter^(1+α)
  inverseLip : ∀ j x, x ∈ (Ω : Set (E d)) → ∀ y ∈ (Ω : Set (E d)),
    dist ((X.initial j).inverse x-x) ((X.initial j).inverse y-y) ≤
      B*(X.mesh j).maxDiameter^α*dist x y

def RegularGeometryConstants.raiseTransport (G : RegularGeometryConstants)
    (B : ℝ) (hb : G.transport ≤ B) : RegularGeometryConstants :=
  { G with transport := B, transport_pos := G.transport_pos.trans_le hb }

/-- Both directions, using a single constant fixed before grading. -/
theorem ReconstructedStages.powers (Q : ReconstructedStages R m F G A)
    (hk : 1 ≤ k) (reg : ∀ i, RegularCellExtension (R.mesh.T i) 1)
    (hsize : ∀ J, (Q.mesh J).maxDiameter ≤ 1)
    (hp : ScaledDerivativePower R G.transport α B) :
    InitialPowerRates (Q.transport hk) α B ∧ InterstagePowerRates (Q.transport hk) α B := by
  have ht (J : ℕ) := (Geometry.FixedChart.diameters_pos (by omega : 0 < d) (Q.mesh J)).2
  have hs (J : ℕ) := hp _ (ht J) (hsize J)
  have hm := volumeVariation_monotone R le_rfl reg
  have h := Q.bounds hk
  have he (J : ℕ) := InterstageModulusRates.enlarge_scalar (volumeVariation_nonnegative R)
    hm h.positive (show A ≤ G.transport by linarith only [Q.positive,Q.transportBound]) (ht J).le
  have hi := h.inverse (Q.geometry hk) hm Q.transportBound
  have hu := h.between (Q.geometry hk) hm Q.transportBound
  exact ⟨⟨fun J x _ => (h.value J x).trans ((he J).1.trans (hs J).1),
    fun J x _ y _ => (h.lip J x y).trans
      (mul_le_mul_of_nonneg_right ((he J).2.trans (hs J).2) dist_nonneg),
    fun J x _ => ((hi J).1 x).trans (hs J).1,
    fun J x _ y _ => ((hi J).2 x y).trans
      (mul_le_mul_of_nonneg_right (hs J).2 dist_nonneg)⟩,
    ⟨fun i j hij x hx => (hu.value i j hij x hx).trans (hs i).1,
      fun i j hij x hx y hy => (hu.lipschitz i j hij x hx y hy).trans
        (mul_le_mul_of_nonneg_right (hs i).2 dist_nonneg),
      fun i j hij x hx => (hu.inverseValue i j hij x hx).trans (hs i).1,
      fun i j hij x hx y hy => (hu.inverseLipschitz i j hij x hx y hy).trans
        (mul_le_mul_of_nonneg_right (hs i).2 dist_nonneg)⟩⟩

end RitzPk.Completion.Public
