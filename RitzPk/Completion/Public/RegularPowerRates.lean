import RitzPk.Completion.Public.RegularPreparation

/-! Only the transport entry of the structural record needs enlargement. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal Classical
variable {d m k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {hd : 2 ≤ d}
  {C : StructuralConstants d Ω} {ell Λ ν : ℝ} {R : FixedRealization Ω}
  {F : StrongFamily Ω k hd .nonnegative C ell Λ ν} {G : RegularGeometryConstants}

namespace RegularGeometryConstants

def inflate (G : RegularGeometryConstants) (b : ℝ) : RegularGeometryConstants :=
  { G with
    transport := max G.transport (b*G.transport^2)
    transport_pos := G.transport_pos.trans_le (le_max_left _ _) }

theorem le_inflate (G : RegularGeometryConstants) (b : ℝ) :
    G.transport ≤ (G.inflate b).transport := le_max_left _ _

end RegularGeometryConstants

namespace InterstageModulusRates
variable {X : RegularTransportExtras R m k hd C ell Λ ν F}
  {ω : ℝ → ℝ} {A B b : ℝ}

theorem enlarge_scalar (hw : ∀ t, 0 ≤ ω t) (hmono : MonotoneOn ω (Ici 0))
    (hA : 0 < A) (hAB : A ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    A*t*ω (A*t) ≤ B*t*ω (B*t) ∧ A*ω (A*t) ≤ B*ω (B*t) := by
  have ha := mul_nonneg hA.le ht
  have hb := mul_nonneg (hA.le.trans hAB) ht
  have h := mul_le_mul_of_nonneg_right hAB ht
  have hu : ω (A*t) ≤ ω (B*t) := hmono (mem_Ici.mpr ha) (mem_Ici.mpr hb) h
  exact ⟨mul_le_mul h hu (hw _) hb,mul_le_mul hAB hu (hw _) (hA.le.trans hAB)⟩

theorem enlarge (P : InterstageModulusRates X ω A)
    (hw : ∀ t, 0 ≤ ω t) (hmono : MonotoneOn ω (Ici 0))
    (hA : 0 < A) (hAB : A ≤ B) : InterstageModulusRates X ω B := by
  have h (i : ℕ) := enlarge_scalar hw hmono hA hAB
    (Geometry.FixedChart.diameters_pos (by omega : 0 < d) (X.mesh i)).2.le
  exact ⟨fun i j hij x hx => (P.value i j hij x hx).trans (h i).1,
    fun i j hij x hx y hy => (P.lipschitz i j hij x hx y hy).trans
      (mul_le_mul_of_nonneg_right (h i).2 dist_nonneg),
    fun i j hij x hx => (P.inverseValue i j hij x hx).trans (h i).1,
    fun i j hij x hx y hy => (P.inverseLipschitz i j hij x hx y hy).trans
      (mul_le_mul_of_nonneg_right (h i).2 dist_nonneg)⟩

theorem quadratic_scalar (hA : 0 < A) (hb : b*A^2 ≤ B)
    (hw : ∀ t, 0 ≤ t → ω t ≤ b*t) {t : ℝ} (ht : 0 ≤ t) :
    A*t*ω (A*t) ≤ B*t^((1:ℝ)+1) ∧ A*ω (A*t) ≤ B*t^(1:ℝ) := by
  have ha := mul_nonneg hA.le ht
  have hu := hw _ ha
  have he : t^((1:ℝ)+1) = t^(2:ℕ) := by
    rw [← Real.rpow_natCast]
    norm_num
  rw [he,Real.rpow_one]
  constructor
  · calc
      _ ≤ A*t*(b*(A*t)) := mul_le_mul_of_nonneg_left hu ha
      _ = b*A^2*t^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
  · calc
      _ ≤ A*(b*(A*t)) := mul_le_mul_of_nonneg_left hu hA.le
      _ = b*A^2*t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hb ht

theorem quadratic (P : InterstageModulusRates X ω A) (hA : 0 < A) (hb : b*A^2 ≤ B)
    (hw : ∀ t, 0 ≤ t → ω t ≤ b*t) : InterstagePowerRates X 1 B := by
  have h (i : ℕ) := quadratic_scalar hA hb hw
    (Geometry.FixedChart.diameters_pos (by omega : 0 < d) (X.mesh i)).2.le
  exact ⟨fun i j hij x hx => (P.value i j hij x hx).trans (h i).1,
    fun i j hij x hx y hy => (P.lipschitz i j hij x hx y hy).trans
      (mul_le_mul_of_nonneg_right (h i).2 dist_nonneg),
    fun i j hij x hx => (P.inverseValue i j hij x hx).trans (h i).1,
    fun i j hij x hx y hy => (P.inverseLipschitz i j hij x hx y hy).trans
      (mul_le_mul_of_nonneg_right (h i).2 dist_nonneg)⟩

end InterstageModulusRates

namespace DirectRegularFullExtras

def inflate (D : DirectRegularFullExtras R m k hd C ell Λ ν F G) (b : ℝ)
    (hmono : MonotoneOn D.modulus (Ici 0)) :
    DirectRegularFullExtras R m k hd C ell Λ ν F (G.inflate b) where
  toDirectRegularExtras := D.toDirectRegularExtras
  normalized := ⟨D.normalized.forwardRegular,D.normalized.inverseRegular,
    D.normalized.metric,D.normalized.jacobian,D.normalized.forwardBound,D.normalized.inverseBound⟩
  geometry := D.geometry
  interstageRates := D.interstageRates.enlarge D.modulus_nonneg hmono
    G.transport_pos (G.le_inflate b)
  initialInverseValue J x hx := (D.initialInverseValue J x hx).trans
    (InterstageModulusRates.enlarge_scalar D.modulus_nonneg hmono G.transport_pos
      (G.le_inflate b) (Geometry.FixedChart.diameters_pos
        (by omega : 0 < d) (D.mesh J)).2.le).1
  initialInverseLipschitz J x hx y hy := (D.initialInverseLipschitz J x hx y hy).trans
    (mul_le_mul_of_nonneg_right
      (InterstageModulusRates.enlarge_scalar D.modulus_nonneg hmono G.transport_pos
        (G.le_inflate b) (Geometry.FixedChart.diameters_pos
          (by omega : 0 < d) (D.mesh J)).2.le).2 dist_nonneg)
  rateConstant_le := D.rateConstant_le.trans (G.le_inflate b)
  layerConstant_le := D.layerConstant_le

end DirectRegularFullExtras

structure RelativeEstimates {S : RegularRealization Ω m}
    (K : AffineRealizationReservoir S.toFixedRealization) (a : ℝ)
    (D : DirectRegularFullExtras S.toFixedRealization m k hd C ell Λ ν F G) : Prop where
  fixed : CoreTransportFixes D.toRegularTransportExtras K
  value : ∀ J x, x ∈ (Ω : Set (E d)) →
    dist ((D.initial J).forward x) x ≤
      a*(D.mesh J).maxDiameter*oldDerivativeModulus S.toFixedRealization (a*(D.mesh J).maxDiameter)
  lip : ∀ J x, x ∈ (Ω : Set (E d)) → ∀ y ∈ (Ω : Set (E d)),
    dist ((D.initial J).forward x-x) ((D.initial J).forward y-y) ≤
      a*oldDerivativeModulus S.toFixedRealization (a*(D.mesh J).maxDiameter)*dist x y

theorem relative_to_core (S : RegularRealization Ω m)
    (K : AffineRealizationReservoir S.toFixedRealization) (hm : 1 ≤ m) (a : ℝ)
    (h : StrongTheorem Ω k hd .nonnegative ell (fun C Λ ν F =>
      ∃ D : DirectRegularFullExtras S.toFixedRealization m k hd C ell Λ ν F G,
        RelativeEstimates (S := S) K a D)) :
    ∃ G' : RegularGeometryConstants,
      StrongTheorem Ω k hd .nonnegative ell (fun C Λ ν F =>
        Nonempty (CoreContinuation S K a k hd C ell Λ ν F G')) := by
  obtain ⟨b,_,hb⟩ := volumeVariation_linear S
  obtain ⟨C₀,hC⟩ := h
  refine ⟨G.inflate b,C₀,?_⟩
  intro Λ₀ ν₀ hΛ hν
  obtain ⟨U,D,hD⟩ := hC Λ₀ ν₀ hΛ hν
  have hm' : MonotoneOn D.modulus (Ici 0) := by
    rw [D.modulus_eq_original]
    exact volumeVariation_monotone _ hm S.regularCell
  refine ⟨U,⟨{
    toDirectRegularFullExtras := D.inflate b hm'
    fixedCore := hD.fixed
    valueAll := hD.value
    lipAll := hD.lip
    quadratic := ?_ }⟩⟩
  intro h2
  have hw := D.interstageRates
  rw [D.modulus_eq_original] at hw
  exact hw.quadratic G.transport_pos
    (le_max_right G.transport (b*G.transport^2)) (hb h2)

end RitzPk.Completion.Public
