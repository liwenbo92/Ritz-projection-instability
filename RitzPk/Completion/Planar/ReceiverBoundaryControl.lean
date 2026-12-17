import RitzPk.Completion.Planar.ReceiverSimilarity
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p q : Parameters}

/-- Every coefficient of all four complete exterior polynomials. -/
def receiverExteriorCoefficientSq (f : ReceiverExterior k) : ℝ :=
  ∑ e : Fin 4, coefficientSq (f e)

theorem receiverExteriorCoefficientSq_nonneg (f : ReceiverExterior k) :
    0 ≤ receiverExteriorCoefficientSq f :=
  Finset.sum_nonneg (fun _ _ => coefficientSq_nonneg _)

theorem receiverExteriorCoefficientSq_eq_zero_iff (f : ReceiverExterior k) :
    receiverExteriorCoefficientSq f=0 ↔ f=0 := by
  constructor
  · intro h
    funext e
    exact (coefficientSq_eq_zero_iff (f e)).mp
      ((Finset.sum_eq_zero_iff_of_nonneg
        (fun e _ => coefficientSq_nonneg (f e))).mp h e (Finset.mem_univ e))
  · rintro rfl
    simp only [receiverExteriorCoefficientSq,Pi.zero_apply,coefficientSq_zero,
      Finset.sum_const_zero]

def receiverExteriorCoefficientLinear (k : ℕ) (e : Fin 4) (a : Exponent 1 k) :
    ReceiverExterior k →ₗ[ℝ] ℝ where
  toFun f := (polynomialEvalEquiv 1 k).symm (f e) a
  map_add' f g := by simp only [Pi.add_apply,map_add]
  map_smul' t f := by simp only [Pi.smul_apply,map_smul,smul_eq_mul,RingHom.id_apply]

def receiverExteriorCoefficientAction (k : ℕ) : RealAction (ReceiverExterior k) :=
  ∑ e : Fin 4, ∑ a : Exponent 1 k,
    pullAction scalarProductAction (receiverExteriorCoefficientLinear k e a)

@[simp] theorem receiverExteriorCoefficientAction_diagonal (f : ReceiverExterior k) :
    receiverExteriorCoefficientAction k f f=receiverExteriorCoefficientSq f := by
  simp only [receiverExteriorCoefficientAction,LinearMap.sum_apply,pullAction_apply,
    receiverExteriorCoefficientSq,coefficientSq,pow_two]
  rfl

theorem receiverExteriorCoefficientAction_symmetric (k : ℕ) :
    actionSymmetric (receiverExteriorCoefficientAction k) := by
  intro f g
  simp only [receiverExteriorCoefficientAction,LinearMap.sum_apply,pullAction_apply]
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.sum_congr rfl
  intro a ha
  exact mul_comm _ _

theorem receiverExteriorCoefficientAction_positive (k : ℕ) :
    actionPositive (receiverExteriorCoefficientAction k) := by
  intro f hf
  rw [receiverExteriorCoefficientAction_diagonal]
  by_contra h
  exact hf ((receiverExteriorCoefficientSq_eq_zero_iff f).mp
    (le_antisymm (le_of_not_gt h) (receiverExteriorCoefficientSq_nonneg f)))

/-- This is the actual trace range, not the full space of arbitrary
four-tuples and not a hypothesis that those tuples are all attainable. -/
abbrev ReceiverExteriorRange (k : ℕ) (alpha : ℝ) (p : Parameters) :=
  LinearMap.range (receiverExteriorTrace k alpha p)

def receiverExteriorRangeTrace (k : ℕ) (alpha : ℝ) (p : Parameters) :
    ReceiverFields k alpha p →ₗ[ℝ] ReceiverExteriorRange k alpha p where
  toFun U := ⟨receiverExteriorTrace k alpha p U,⟨U,rfl⟩⟩
  map_add' U V := by
    apply Subtype.ext
    exact map_add (receiverExteriorTrace k alpha p) U V
  map_smul' t U := by
    apply Subtype.ext
    exact map_smul (receiverExteriorTrace k alpha p) t U

theorem receiverExteriorRangeTrace_surjective (k : ℕ) (alpha : ℝ) (p : Parameters) :
    Function.Surjective (receiverExteriorRangeTrace k alpha p) := by
  intro f
  obtain ⟨U,hU⟩ := f.property
  refine ⟨U,?_⟩
  exact Subtype.ext hU

/-- Choose preimages only of one finite basis of the actual range,
then extend linearly. No right inverse is supplied as an assumption. -/
private theorem sectionOfSurjection {H X : Type*} [AddCommGroup H] [Module ℝ H]
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (T : H →ₗ[ℝ] X) (h : Function.Surjective T) :
    ∃ S : X →ₗ[ℝ] H, ∀ f, T (S f) = f := by
  let b := Module.finBasis ℝ X
  let S := b.constr ℝ (fun i => Classical.choose (h (b i)))
  have hsec : T.comp S = LinearMap.id := by
    apply b.ext
    intro i
    change T (b.constr ℝ _ (b i))=b i
    rw [Module.Basis.constr_basis]
    exact Classical.choose_spec (h (b i))
  exact ⟨S,fun f => congrArg (fun L : Module.End ℝ X => L f) hsec⟩

def receiverExteriorRangeSection (k : ℕ) (alpha : ℝ) (p : Parameters) :
    ReceiverExteriorRange k alpha p →ₗ[ℝ] ReceiverFields k alpha p :=
  (sectionOfSurjection (H := ↥(ReceiverFields k alpha p)) (X := ↥(ReceiverExteriorRange k alpha p))
    (receiverExteriorRangeTrace k alpha p) (receiverExteriorRangeTrace_surjective k alpha p)).choose

theorem receiverExteriorRangeSection_rightInverse (k : ℕ) (alpha : ℝ) (p : Parameters)
    (f : ReceiverExteriorRange k alpha p) :
    receiverExteriorRangeTrace k alpha p (receiverExteriorRangeSection k alpha p f)=f :=
  (sectionOfSurjection (H := ↥(ReceiverFields k alpha p)) (X := ↥(ReceiverExteriorRange k alpha p))
    (receiverExteriorRangeTrace k alpha p) (receiverExteriorRangeTrace_surjective k alpha p)).choose_spec f

theorem receiverExteriorRangeSection_trace (k : ℕ) (alpha : ℝ) (p : Parameters)
    (f : ReceiverExteriorRange k alpha p) :
    receiverExteriorTrace k alpha p (receiverExteriorRangeSection k alpha p f)=f.val :=
  congrArg Subtype.val (receiverExteriorRangeSection_rightInverse k alpha p f)

/-- A positive coefficient form on the actual range bounds the actual
anchored energy of the constructed section at fixed reference geometry. -/
theorem receiverExteriorRangeSection_energy
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ f : ReceiverExteriorRange k alpha p,
      receiverAnchoredAction hsg (receiverExteriorRangeSection k alpha p f)
        (receiverExteriorRangeSection k alpha p f) ≤ C*receiverExteriorCoefficientSq f.val := by
  let T := (ReceiverExteriorRange k alpha p).subtype
  let L := pullAction (X := ↥(ReceiverExteriorRange k alpha p)) (receiverExteriorCoefficientAction k) T
  let D := pullAction (X := ↥(ReceiverExteriorRange k alpha p)) (receiverAnchoredAction (k := k) hsg)
    (receiverExteriorRangeSection k alpha p)
  have hLs : actionSymmetric L :=
    fun f g => receiverExteriorCoefficientAction_symmetric k f.val g.val
  have hLp : actionPositive L := by
    intro f hf
    exact receiverExteriorCoefficientAction_positive k f.val
      (fun hz => hf (Subtype.ext hz))
  obtain ⟨C,hC,hbound⟩ := action_domination_exists L D hLs hLp
  refine ⟨C,hC,?_⟩
  intro f
  simpa only [L,D,T,pullAction_apply,Submodule.subtype_apply,
    receiverExteriorCoefficientAction_diagonal] using hbound f

/-- Full inner state of the actual loaded solve from complete exterior
coefficients, with a constant chosen before every symmetric PSD load. -/
theorem receiver_innerState_boundary_control (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (A : RealAction (PlanarState k alpha))
      (hAs : actionSymmetric A) (hA : actionPSD A) (U : ReceiverFields k alpha p),
      stateSq (receiverInnerState hk hsg (receiverFibreProjection hk hsg A hA U)) ≤
        C*∑ e : Fin 4, coefficientSq (receiverExteriorTrace k alpha p U e) := by
  obtain ⟨C,hC,hcontrol⟩ := receiverFibreProjection_uniform_innerState hk hsg
  obtain ⟨D,hD,hsection⟩ := receiverExteriorRangeSection_energy (k := k) hsg
  refine ⟨C*D,by nlinarith,?_⟩
  intro A hAs hA U
  let f := receiverExteriorRangeTrace k alpha p U
  let W := receiverExteriorRangeSection k alpha p f
  have htrace : receiverExteriorTrace k alpha p W=receiverExteriorTrace k alpha p U :=
    receiverExteriorRangeSection_trace k alpha p f
  have hprojection := receiverFibreProjection_trace_congr hk hsg A hAs hA W U htrace
  have hbound := hcontrol A hAs hA W
  rw [hprojection] at hbound
  have hpaid := mul_le_mul_of_nonneg_left (hsection f) (le_trans zero_le_one hC)
  exact hbound.trans (by
    rw [mul_assoc]
    exact hpaid)

/-- The actual whole receiver solve is controlled at every smaller
final width, for every PSD load, by the complete four exterior traces.
The reference geometry and constant precede the later model and load. -/
theorem receiver_innerState_boundary_final_width_control (hk : 0 < k) (q : Parameters)
    (hq : 0 < q.epsilon) (hqsg : FullSigns alpha q.u q.eta q.zeta q.epsilon) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : Parameters) (hp : 0 < p.epsilon)
      (he : p.epsilon < q.epsilon) (hu : p.u=q.u) (heta : p.eta=q.eta)
      (hzeta : p.zeta=q.zeta) (hpsg : FullSigns alpha p.u p.eta p.zeta p.epsilon),
      ∀ (A : RealAction (PlanarState k alpha)) (hAs : actionSymmetric A) (hA : actionPSD A)
      (U : ReceiverFields k alpha p),
        stateSq (receiverInnerState hk hpsg (receiverFibreProjection hk hpsg A hA U)) ≤
          C*∑ e : Fin 4, coefficientSq (receiverExteriorTrace k alpha p U e) := by
  obtain ⟨C,hC,hcontrol⟩ := receiver_innerState_boundary_control hk hqsg
  refine ⟨C,hC,?_⟩
  intro p hp he hu heta hzeta hpsg A hAs hA U
  let E := ReceiverSimilarity.equiv (k := k) hq hp he hu heta hzeta hqsg hpsg
  let V := E.symm U
  have hV : E V=U := E.apply_symm_apply U
  have htrace := ReceiverSimilarity.exterior_trace hq hp he hu heta hzeta hqsg hpsg V
  change receiverExteriorTrace k alpha p (E V)=receiverExteriorTrace k alpha q V at htrace
  rw [hV] at htrace
  have hprojection := ReceiverSimilarity.projection hq hp he hu heta hzeta hqsg hpsg
    hk A hAs hA V
  change receiverFibreProjection hk hpsg A hA (E V)=
    E (receiverFibreProjection hk hqsg A hA V) at hprojection
  rw [hV] at hprojection
  rw [hprojection,ReceiverSimilarity.inner_state]
  simpa only [← htrace] using hcontrol A hAs hA V

/-- Scalar multiplication remains inside the actual full solve. In
particular the caller may take a=epsilon inverse after the preceding
constant is fixed; all complete exterior polynomial coefficients remain. -/
theorem receiver_innerState_boundary_final_width_scaled (hk : 0 < k) (q : Parameters)
    (hq : 0 < q.epsilon) (hqsg : FullSigns alpha q.u q.eta q.zeta q.epsilon) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : Parameters) (hp : 0 < p.epsilon)
      (he : p.epsilon < q.epsilon) (hu : p.u=q.u) (heta : p.eta=q.eta)
      (hzeta : p.zeta=q.zeta) (hpsg : FullSigns alpha p.u p.eta p.zeta p.epsilon),
      ∀ (A : RealAction (PlanarState k alpha)) (hAs : actionSymmetric A) (hA : actionPSD A)
      (U : ReceiverFields k alpha p) (a : ℝ),
        stateSq (a • receiverInnerState hk hpsg (receiverFibreProjection hk hpsg A hA U)) ≤
          C*∑ e : Fin 4, coefficientSq (a • receiverExteriorTrace k alpha p U e) := by
  obtain ⟨C,hC,hcontrol⟩ := receiver_innerState_boundary_final_width_control hk q hq hqsg
  refine ⟨C,hC,?_⟩
  intro p hp he hu heta hzeta hpsg A hAs hA U a
  simpa only [map_smul,Pi.smul_apply] using
    hcontrol p hp he hu heta hzeta hpsg A hAs hA (a • U)

end RitzPk.Completion.Planar
