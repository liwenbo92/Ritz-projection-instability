import RitzPk.Completion.Planar.ReceiverCharacteristicMaps
import RitzPk.Polynomial.BarycentricNodes

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open RitzPk.PlanarGeometry
open scoped BigOperators Classical Topology ContDiff

variable {k : ℕ}

/-- A vanishing horizontal derivative gives equality along every whole
horizontal line. The proof uses the actual derivative and the FTC. -/
theorem polynomial_horizontal_fibre_eq {f : E 2 → ℝ}
    (hf : f ∈ totalDegreeSpace 2 k) (hd : directional stripDirectionT f=0)
    (x y : E 2) (hxy : x 1=y 1) : f x=f y := by
  have hp (r : ℝ) : HasDerivAt (fun t : ℝ => stripPoint t (x 1)) stripDirectionT r := by
    have he : (fun t : ℝ => stripPoint t (x 1))=
        fun t => stripPoint 0 (x 1)+t • stripDirectionT := by
      funext t
      ext i
      fin_cases i <;> simp [stripPoint,stripDirectionT]
    rw [he]
    simpa only [one_smul] using
      ((hasDerivAt_id' r).smul_const stripDirectionT).const_add (stripPoint 0 (x 1))
  have hder (r : ℝ) : HasDerivAt (fun t : ℝ => f (stripPoint t (x 1))) 0 r := by
    have h : HasDerivAt (fun t : ℝ => f (stripPoint t (x 1)))
        (directional stripDirectionT f (stripPoint r (x 1))) r :=
      (((totalDegree_contDiff hf).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt r (hp r)
    simpa only [hd,Pi.zero_apply] using h
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := x 0) (b := y 0) (fun r _ => hder r)
    (show IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume (x 0) (y 0) from
      continuous_const.intervalIntegrable _ _)
  have hx : stripPoint (x 0) (x 1)=x := by ext i; fin_cases i <;> rfl
  have hy : stripPoint (y 0) (x 1)=y := by
    ext i
    fin_cases i
    · rfl
    · exact hxy
  rw [hx,hy] at hi
  have hsub : f y-f x=0 := by simpa only [intervalIntegral.integral_zero] using hi.symm
  exact (sub_eq_zero.mp hsub).symm

/-- One complete line with a nonzero Y span kills the entire horizontal
derivative kernel. The statement includes every polynomial coefficient. -/
theorem polynomial_zero_of_horizontal_and_line (f : totalDegreeSpace 2 k)
    (a b : E 2) (hy : b 1 ≠ a 1)
    (hd : directional stripDirectionT f.val=0)
    (hline : ∀ t : ℝ, f.val (AffineMap.lineMap a b t)=0) : f=0 := by
  apply Subtype.ext
  funext x
  let t : ℝ := (x 1-a 1)/(b 1-a 1)
  have hden : b 1-a 1 ≠ 0 := sub_ne_zero.mpr hy
  have hcoord : x 1=(AffineMap.lineMap a b t) 1 := by
    simp only [AffineMap.lineMap_apply_module,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    dsimp only [t]
    field_simp [hden]
    ring
  exact (polynomial_horizontal_fibre_eq f.property hd x
    (AffineMap.lineMap a b t) hcoord).trans (hline t)

/-- Strict L2 positivity on the fixed reference triangle. In particular,
zero integral is a global polynomial identity, not only a sampled one. -/
theorem trialPlaneL2Action_zero_iff (f : totalDegreeSpace 2 k) :
    trialPlaneL2Action k 0 f f=0 ↔ f=0 := by
  constructor
  · intro hz
    have hi := trialPlaneL2Pair_integrable 0 f f
    have hae := (integral_eq_zero_iff_of_nonneg
      (fun x : E 2 => mul_self_nonneg (f.val x)) hi).mp hz
    apply Subtype.ext
    apply totalDegree_eq_of_ae_eq_on_cell f.property
      (show (0 : E 2 → ℝ) ∈ totalDegreeSpace 2 k from (totalDegreeSpace 2 k).zero_mem)
      (stripCell_isCompact 0).isClosed.measurableSet
      (by rw [stripCell_zero_eq_recovered]; exact RitzPk.Strip.lower_interior_nonempty)
    filter_upwards [hae] with x hx
    exact (mul_eq_zero.mp hx).elim id id
  · rintro rfl
    simp only [map_zero,LinearMap.zero_apply]

theorem realTriangleAffine_surjective (v : Fin 3 → E 2)
    (hd : planeCross (v 1-v 0) (v 2-v 0) ≠ 0) :
    Function.Surjective (realTriangleAffine v) := by
  intro x
  refine ⟨planeCoordinates (v 1-v 0) (v 2-v 0) (x-v 0),?_⟩
  change v 0+planeColumns (v 1-v 0) (v 2-v 0)
    (planeCoordinates (v 1-v 0) (v 2-v 0) (x-v 0))=x
  rw [planeColumns_coordinates _ _ hd]
  abel

/-- All four vertices and both full polynomial cells are retained. -/
def receiverTwoCellVertex (v : Fin 4 → E 2) (i : Fin 2) : Fin 3 → E 2 :=
  v ∘ receiverCharacteristicFaces i

def receiverTwoCellDet (v : Fin 4 → E 2) (i : Fin 2) : ℝ :=
  planeCross (receiverTwoCellVertex v i 1-receiverTwoCellVertex v i 0)
    (receiverTwoCellVertex v i 2-receiverTwoCellVertex v i 0)

def receiverTwoCellEdge (k : ℕ) (v : Fin 4 → E 2) (a b : Fin 4) :
    totalDegreeSpace 2 k →ₗ[ℝ] totalDegreeSpace 1 k :=
  polynomialTrace ((AffineMap.lineMap (v a) (v b)).comp
    (traceCoordinate (0 : Fin 1)).toAffineMap)

def receiverTwoCellOuter (k : ℕ) (v : Fin 4 → E 2) :
    ReceiverCharacteristicPair k →ₗ[ℝ] totalDegreeSpace 1 k :=
  (receiverTwoCellEdge k v 0 1).comp (LinearMap.proj 0)

def receiverTwoCellJoint (k : ℕ) (v : Fin 4 → E 2) :
    ReceiverCharacteristicPair k →ₗ[ℝ] totalDegreeSpace 1 k :=
  (receiverTwoCellEdge k v 0 2).comp (LinearMap.proj 0)-
    (receiverTwoCellEdge k v 0 2).comp (LinearMap.proj 1)

def receiverTwoCellInner (k : ℕ) (v : Fin 4 → E 2) :
    ReceiverCharacteristicPair k →ₗ[ℝ] totalDegreeSpace 1 k :=
  (receiverTwoCellEdge k v 3 2).comp (LinearMap.proj 1)

def receiverTwoCellAnchored (k : ℕ) (alpha : ℝ) (v : Fin 4 → E 2) :
    ReceiverCharacteristicPair k →ₗ[ℝ] totalDegreeSpace 1 k :=
  receiverTwoCellInner k v-
    (lineConstantLinear k).comp ((lineEval k alpha).comp (receiverTwoCellInner k v))

def receiverTwoCellDerivativeReference (k : ℕ) (v : Fin 4 → E 2) (i : Fin 2) :
    ReceiverCharacteristicPair k →ₗ[ℝ] totalDegreeSpace 2 k :=
  (polynomialTrace (realTriangleAffine (receiverTwoCellVertex v i))).comp
    ((trialPlaneDerivativeLinear k stripDirectionT).comp (LinearMap.proj i))

/-- The determinant-weighted reference integral is the actual integral
on each nondegenerate moving triangle; that identity is supplied below. -/
def receiverTwoCellDerivativeAction (k : ℕ) (v : Fin 4 → E 2) :
    RealAction (ReceiverCharacteristicPair k) :=
  ∑ i : Fin 2, |receiverTwoCellDet v i| • pullAction (trialPlaneL2Action k 0)
    (receiverTwoCellDerivativeReference k v i)

def receiverTwoCellAugmentedAction (k : ℕ) (v : Fin 4 → E 2) :
    RealAction (ReceiverCharacteristicPair k) :=
  receiverTwoCellDerivativeAction k v+
    pullAction (trialLineCoefficientAction k) (receiverTwoCellOuter k v)+
    pullAction (trialLineCoefficientAction k) (receiverTwoCellJoint k v)

def receiverTwoCellObservationAction (k : ℕ) (alpha : ℝ) (v : Fin 4 → E 2) :
    RealAction (ReceiverCharacteristicPair k) :=
  pullAction (trialLineCoefficientAction k) (receiverTwoCellAnchored k alpha v)

theorem receiverTwoCellDerivativeAction_nonnegative (v : Fin 4 → E 2)
    (U : ReceiverCharacteristicPair k) : 0 ≤ receiverTwoCellDerivativeAction k v U U := by
  simp only [receiverTwoCellDerivativeAction,LinearMap.sum_apply,
    LinearMap.smul_apply,pullAction_apply,smul_eq_mul]
  apply Finset.sum_nonneg
  intro i hi
  change 0 ≤ |receiverTwoCellDet v i| *
    trialPlaneL2Action k 0 (receiverTwoCellDerivativeReference k v i U)
      (receiverTwoCellDerivativeReference k v i U)
  exact mul_nonneg (abs_nonneg _) (integral_nonneg (fun _ => mul_self_nonneg _))

theorem receiverTwoCellAugmentedAction_symmetric (v : Fin 4 → E 2) :
    actionSymmetric (receiverTwoCellAugmentedAction k v) := by
  have hs (f g : totalDegreeSpace 1 k) :
      trialLineCoefficientAction k f g=trialLineCoefficientAction k g f := by
    simp only [trialLineCoefficientAction,LinearMap.sum_apply,pullAction_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm (trialCoefficientLinear k i f) (trialCoefficientLinear k i g)
  intro U V
  simp only [receiverTwoCellAugmentedAction,receiverTwoCellDerivativeAction,
    LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,pullAction_apply,
    smul_eq_mul]
  rw [hs (receiverTwoCellOuter k v U),hs (receiverTwoCellJoint k v U)]
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  exact trialPlaneL2Pair_symmetric 0 _ _

/-- Genuine complete-polynomial kernel on the two nondegenerate cells.
The hypotheses are only explicit geometric determinants and Y spans. -/
theorem receiverTwoCellAugmentedAction_positive (v : Fin 4 → E 2)
    (hdet : ∀ i, receiverTwoCellDet v i ≠ 0)
    (houter : v 1 1 ≠ v 0 1) (hjoint : v 2 1 ≠ v 0 1) :
    actionPositive (receiverTwoCellAugmentedAction k v) := by
  intro U hU
  have hn := receiverTwoCellDerivativeAction_nonnegative v U
  have ho := coefficientSq_nonneg (receiverTwoCellOuter k v U)
  have hj := coefficientSq_nonneg (receiverTwoCellJoint k v U)
  change 0 < receiverTwoCellDerivativeAction k v U U+
    trialLineCoefficientAction k (receiverTwoCellOuter k v U) (receiverTwoCellOuter k v U)+
    trialLineCoefficientAction k (receiverTwoCellJoint k v U) (receiverTwoCellJoint k v U)
  rw [trialLineCoefficientAction_diagonal,trialLineCoefficientAction_diagonal]
  by_contra h
  have hz : receiverTwoCellDerivativeAction k v U U=0 := by linarith
  have hoz : receiverTwoCellOuter k v U=0 :=
    (coefficientSq_eq_zero_iff _).mp (by linarith)
  have hjz : receiverTwoCellJoint k v U=0 :=
    (coefficientSq_eq_zero_iff _).mp (by linarith)
  simp only [receiverTwoCellDerivativeAction,LinearMap.sum_apply,
    LinearMap.smul_apply,pullAction_apply,smul_eq_mul] at hz
  have hd (i : Fin 2) : directional stripDirectionT (U i).val=0 := by
    have hterm : |receiverTwoCellDet v i| *
        trialPlaneL2Action k 0 (receiverTwoCellDerivativeReference k v i U)
          (receiverTwoCellDerivativeReference k v i U)=0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        mul_nonneg (abs_nonneg (receiverTwoCellDet v j))
          (integral_nonneg (fun _ => mul_self_nonneg _)))).mp hz i (Finset.mem_univ i)
    have hL2 := (mul_eq_zero.mp hterm).resolve_left (abs_ne_zero.mpr (hdet i))
    have href := (trialPlaneL2Action_zero_iff _).mp hL2
    funext x
    obtain ⟨z,hz⟩ := realTriangleAffine_surjective (receiverTwoCellVertex v i) (hdet i) x
    have he := congrArg (fun f : totalDegreeSpace 2 k => f.val z) href
    change directional stripDirectionT (U i).val
      (realTriangleAffine (receiverTwoCellVertex v i) z)=0 at he
    simpa only [hz,Pi.zero_apply] using! he
  have hzero0 : U 0=0 := by
    apply polynomial_zero_of_horizontal_and_line (U 0) (v 0) (v 1) houter (hd 0)
    intro t
    have he := congrArg (fun f : totalDegreeSpace 1 k => lineValue f t) hoz
    change (U 0).val (AffineMap.lineMap (v 0) (v 1) t)=0 at he
    exact he
  have hzero1 : U 1=0 := by
    apply polynomial_zero_of_horizontal_and_line (U 1) (v 0) (v 2) hjoint (hd 1)
    intro t
    have he := congrArg (fun f : totalDegreeSpace 1 k => lineValue f t) hjz
    change (U 0).val (AffineMap.lineMap (v 0) (v 2) t)-
      (U 1).val (AffineMap.lineMap (v 0) (v 2) t)=0 at he
    rw [hzero0] at he
    simpa only [Submodule.coe_zero,Pi.zero_apply,zero_sub,neg_eq_zero] using he
  exact hU (by funext i; fin_cases i <;> assumption)

/-- Complete interpolation is used only to prove continuity of every
coefficient functional. It never replaces an unknown cell polynomial
by its endpoints or by a smaller trial space. -/
theorem polynomialLinear_lattice_expand {d : ℕ}
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) (hk : 0 < k)
    (L : totalDegreeSpace d k →ₗ[ℝ] ℝ) (f : totalDegreeSpace d k) :
    L f=∑ a : BaryIndex d k, f.val (latticeNode b a)*L (latticeCardinal b a) := by
  conv_lhs => rw [← lattice_reproduce b hk f]
  change L (∑ a : BaryIndex d k, f.val (latticeNode b a) • latticeCardinal b a) = _
  simp only [map_sum,map_smul,smul_eq_mul]

theorem polynomialAction_lattice_expand {d : ℕ}
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) (hk : 0 < k)
    (A : RealAction (totalDegreeSpace d k)) (f g : totalDegreeSpace d k) :
    A f g=∑ a : BaryIndex d k, ∑ c : BaryIndex d k,
      f.val (latticeNode b a)*g.val (latticeNode b c)*
        A (latticeCardinal b a) (latticeCardinal b c) := by
  refine Eq.trans (polynomialLinear_lattice_expand b hk (A.flip g) f) ?_
  apply Finset.sum_congr rfl
  intro a ha
  change f.val (latticeNode b a)*A (latticeCardinal b a) g=_
  rw [polynomialLinear_lattice_expand b hk (A (latticeCardinal b a)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  ring

theorem polynomialAction_continuous_of_values
    {T : Type*} [TopologicalSpace T] {d : ℕ} (hk : 0 < k)
    (A : RealAction (totalDegreeSpace d k)) (f g : T → totalDegreeSpace d k)
    (hf : ∀ x, Continuous (fun t => (f t).val x))
    (hg : ∀ x, Continuous (fun t => (g t).val x)) :
    Continuous (fun t => A (f t) (g t)) := by
  obtain ⟨b⟩ : Nonempty (AffineBasis (Fin (d+1)) ℝ (E d)) :=
    AffineBasis.exists_affineBasis_of_finiteDimensional (by simp [E])
  have he : (fun t => A (f t) (g t))=fun t =>
      ∑ a : BaryIndex d k, ∑ c : BaryIndex d k,
        (f t).val (latticeNode b a)*(g t).val (latticeNode b c)*
          A (latticeCardinal b a) (latticeCardinal b c) := by
    funext t
    exact polynomialAction_lattice_expand b hk A _ _
  rw [he]
  exact continuous_finset_sum _ (fun a _ => continuous_finset_sum _ (fun c _ =>
    ((hf _).mul (hg _)).mul continuous_const))

theorem polynomial_value_continuous_of_coordinates
    {T : Type*} [TopologicalSpace T] {d : ℕ}
    (f : totalDegreeSpace d k) (z : T → E d)
    (hz : ∀ a, Continuous (fun t => z t a)) : Continuous (fun t => f.val (z t)) := by
  obtain ⟨c,hc⟩ := (mem_totalDegreeSpace_iff f.val).mp f.property
  rw [← hc]
  change Continuous (fun t => ∑ a : Exponent d k,
    c a*∏ i : Fin d, (z t i)^exponent a i)
  apply continuous_finset_sum
  intro a ha
  apply continuous_const.mul
  have hprod (s : Finset (Fin d)) : Continuous (fun t => ∏ i ∈ s, (z t i)^exponent a i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous (fun _ : T => (1 : ℝ)))
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact ((hz i).pow _).mul ih
  exact hprod Finset.univ

theorem receiverTwoCellDet_continuous
    {T : Type*} [TopologicalSpace T] (v : T → Fin 4 → E 2)
    (hv : ∀ i a, Continuous (fun t => v t i a)) (i : Fin 2) :
    Continuous (fun t => receiverTwoCellDet (v t) i) := by
  unfold receiverTwoCellDet planeCross receiverTwoCellVertex
  simp only [Function.comp_apply,PiLp.sub_apply]
  let r := receiverCharacteristicFaces i
  exact (((hv (r 1) 0).sub (hv (r 0) 0)).mul ((hv (r 2) 1).sub (hv (r 0) 1))).sub
    (((hv (r 1) 1).sub (hv (r 0) 1)).mul ((hv (r 2) 0).sub (hv (r 0) 0)))

theorem receiverTwoCellEdge_value_continuous
    {T : Type*} [TopologicalSpace T] (v : T → Fin 4 → E 2)
    (hv : ∀ i a, Continuous (fun t => v t i a)) (a b : Fin 4)
    (f : totalDegreeSpace 2 k) (z : E 1) :
    Continuous (fun t => (receiverTwoCellEdge k (v t) a b f).val z) := by
  apply polynomial_value_continuous_of_coordinates f
  intro j
  change Continuous (fun t => (AffineMap.lineMap (v t a) (v t b) (z 0)) j)
  simp only [AffineMap.lineMap_apply_module,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  exact (continuous_const.mul (hv a j)).add (continuous_const.mul (hv b j))

theorem receiverTwoCellDerivativeReference_value_continuous
    {T : Type*} [TopologicalSpace T] (v : T → Fin 4 → E 2)
    (hv : ∀ i a, Continuous (fun t => v t i a))
    (U : ReceiverCharacteristicPair k) (i : Fin 2) (z : E 2) :
    Continuous (fun t => (receiverTwoCellDerivativeReference k (v t) i U).val z) := by
  apply polynomial_value_continuous_of_coordinates (trialPlaneDerivativeLinear k stripDirectionT (U i))
  intro a
  change Continuous (fun t =>
    v t (receiverCharacteristicFaces i 0) a+
      (z 0*(v t (receiverCharacteristicFaces i 1) a-v t (receiverCharacteristicFaces i 0) a)+
       z 1*(v t (receiverCharacteristicFaces i 2) a-v t (receiverCharacteristicFaces i 0) a)))
  let r := receiverCharacteristicFaces i
  exact (hv (r 0) a).add ((continuous_const.mul ((hv (r 1) a).sub (hv (r 0) a))).add
    (continuous_const.mul ((hv (r 2) a).sub (hv (r 0) a))))

theorem receiverTwoCellAugmentedAction_continuous
    {T : Type*} [TopologicalSpace T] (hk : 0 < k) (v : T → Fin 4 → E 2)
    (hv : ∀ i a, Continuous (fun t => v t i a)) (U V : ReceiverCharacteristicPair k) :
    Continuous (fun t => receiverTwoCellAugmentedAction k (v t) U V) := by
  have hd (i : Fin 2) : Continuous (fun t =>
      |receiverTwoCellDet (v t) i| *
        trialPlaneL2Action k 0 (receiverTwoCellDerivativeReference k (v t) i U)
          (receiverTwoCellDerivativeReference k (v t) i V)) :=
    (receiverTwoCellDet_continuous v hv i).abs.mul
      (polynomialAction_continuous_of_values hk (trialPlaneL2Action k 0) _ _
        (receiverTwoCellDerivativeReference_value_continuous v hv U i)
        (receiverTwoCellDerivativeReference_value_continuous v hv V i))
  have ho (W : ReceiverCharacteristicPair k) (z : E 1) :
      Continuous (fun t => (receiverTwoCellOuter k (v t) W).val z) :=
    receiverTwoCellEdge_value_continuous v hv 0 1 (W 0) z
  have hj (W : ReceiverCharacteristicPair k) (z : E 1) :
      Continuous (fun t => (receiverTwoCellJoint k (v t) W).val z) :=
    (receiverTwoCellEdge_value_continuous v hv 0 2 (W 0) z).sub
      (receiverTwoCellEdge_value_continuous v hv 0 2 (W 1) z)
  simpa only [receiverTwoCellAugmentedAction,receiverTwoCellDerivativeAction,
    LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,pullAction_apply,smul_eq_mul] using!
    ((continuous_finsetSum _ (fun i _ => hd i)).add
      (polynomialAction_continuous_of_values hk (trialLineCoefficientAction k) _ _ (ho U) (ho V))).add
      (polynomialAction_continuous_of_values hk (trialLineCoefficientAction k) _ _ (hj U) (hj V))

theorem receiverTwoCellObservationAction_continuous
    {T : Type*} [TopologicalSpace T] (hk : 0 < k) (alpha : ℝ)
    (v : T → Fin 4 → E 2) (hv : ∀ i a, Continuous (fun t => v t i a))
    (U V : ReceiverCharacteristicPair k) :
    Continuous (fun t => receiverTwoCellObservationAction k alpha (v t) U V) := by
  have he (W : ReceiverCharacteristicPair k) (z : E 1) :
      Continuous (fun t => (receiverTwoCellAnchored k alpha (v t) W).val z) := by
    exact (receiverTwoCellEdge_value_continuous v hv 3 2 (W 1) z).sub
      (receiverTwoCellEdge_value_continuous v hv 3 2 (W 1) (linePoint alpha))
  exact polynomialAction_continuous_of_values hk (trialLineCoefficientAction k)
    _ _ (he U) (he V)

/-- A finite-matrix perturbation lemma with a moving target form, on an
arbitrary parameter filter. No topology or norm on the abstract complete
control space is assumed; every matrix coefficient is controlled. -/
theorem positiveAction_moving_target_domination
    {T X : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (f : Filter T) (A B : T → RealAction X) (L D : RealAction X)
    (hLs : actionSymmetric L) (hLp : actionPositive L)
    (hA : ∀ x y, Tendsto (fun t => A t x y) f (𝓝 (L x y)))
    (hB : ∀ x y, Tendsto (fun t => B t x y) f (𝓝 (D x y))) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ t in f, ∀ x, B t x x ≤ C*A t x x := by
  let b := Module.finBasis ℝ X
  let K := coordinateTotal b L hLp
  have hK : 0 < K := coordinateTotal_pos b L hLp
  let delta : ℝ := (1/2)/K
  have hd : 0 < delta := div_pos (by norm_num) hK
  obtain ⟨C,hC,hdom⟩ := action_domination_exists L D hLs hLp
  have hnearA (a c : Fin (Module.finrank ℝ X)) : ∀ᶠ t in f,
      |L (b a) (b c)-A t (b a) (b c)| < delta := by
    have hconst : Tendsto (fun _ : T => L (b a) (b c)) f (𝓝 (L (b a) (b c))) :=
      tendsto_const_nhds
    have hh := (hconst.sub (hA (b a) (b c))).abs
    have hz : Tendsto (fun t => |L (b a) (b c)-A t (b a) (b c)|) f (𝓝 0) := by
      simpa only [sub_self,abs_zero] using hh
    exact hz.eventually (gt_mem_nhds hd)
  have hnearB (a c : Fin (Module.finrank ℝ X)) : ∀ᶠ t in f,
      |B t (b a) (b c)-D (b a) (b c)| < delta := by
    have hconst : Tendsto (fun _ : T => D (b a) (b c)) f (𝓝 (D (b a) (b c))) :=
      tendsto_const_nhds
    have hh := ((hB (b a) (b c)).sub hconst).abs
    have hz : Tendsto (fun t => |B t (b a) (b c)-D (b a) (b c)|) f (𝓝 0) := by
      simpa only [sub_self,abs_zero] using hh
    exact hz.eventually (gt_mem_nhds hd)
  have hallA : ∀ᶠ t in f, ∀ a c : Fin (Module.finrank ℝ X),
      |L (b a) (b c)-A t (b a) (b c)| < delta :=
    eventually_all.mpr (fun a => eventually_all.mpr (hnearA a))
  have hallB : ∀ᶠ t in f, ∀ a c : Fin (Module.finrank ℝ X),
      |B t (b a) (b c)-D (b a) (b c)| < delta :=
    eventually_all.mpr (fun a => eventually_all.mpr (hnearB a))
  refine ⟨2*C+1,by linarith,?_⟩
  filter_upwards [hallA,hallB] with t htA htB
  intro x
  have hsmallA := action_basis_bound b L hLp hLs (L-A t) delta hd.le
    (fun a c => (htA a c).le) x
  have hsmallB := action_basis_bound b L hLp hLs (B t-D) delta hd.le
    (fun a c => (htB a c).le) x
  have hid : delta*K=1/2 := div_mul_cancel₀ _ hK.ne'
  change L x x-A t x x ≤ delta*K*L x x at hsmallA
  change B t x x-D x x ≤ delta*K*L x x at hsmallB
  rw [hid] at hsmallA hsmallB
  have hcomparison : L x x ≤ 2*A t x x := by linarith
  have htarget : B t x x ≤ (C+1/2)*L x x := by linarith [hdom x]
  exact htarget.trans (by
    have hh := mul_le_mul_of_nonneg_left hcomparison (by linarith : 0 ≤ C+1/2)
    nlinarith)

/-- At each fixed positive u the exact limiting form is positive on both
full polynomial cells, and controls the entire moving anchored edge on
one neighborhood of eta=zeta/eta=0. -/
theorem receiverCharacteristic_coercivity_near_zero (hk : 0 < k)
    (alpha : ℝ) {u : ℝ} (hu : 0 < u) (hu' : u < 1/8) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ t in 𝓝 ((0,0) : ℝ × ℝ), ∀ U : ReceiverCharacteristicPair k,
      coefficientSq (receiverTwoCellAnchored k alpha (receiverCharacteristicExtendedVertex u t) U) ≤
        C*receiverTwoCellAugmentedAction k (receiverCharacteristicExtendedVertex u t) U U := by
  letI : FiniteDimensional ℝ (totalDegreeSpace 2 k) := totalDegreeSpace_finiteDimensional 2 k
  let v := receiverCharacteristicExtendedVertex u
  let A := fun t => receiverTwoCellAugmentedAction k (v t)
  let B := fun t => receiverTwoCellObservationAction k alpha (v t)
  have hdet (i : Fin 2) : receiverTwoCellDet (v (0,0)) i ≠ 0 := by
    have hd := receiverCharacteristic_limit_determinants u
    fin_cases i
    · change planeCross (v (0,0) 1-v (0,0) 0) (v (0,0) 2-v (0,0) 0) ≠ 0
      rw [hd.1]
      positivity
    · change planeCross (v (0,0) 2-v (0,0) 0) (v (0,0) 3-v (0,0) 0) ≠ 0
      rw [hd.2]
      positivity
  have hspan := receiverCharacteristic_limit_anchor_spans hu hu'
  have houter : v (0,0) 1 1 ≠ v (0,0) 0 1 := by
    intro he
    have hh := hspan.1
    rw [he,sub_self] at hh
    norm_num at hh
  obtain ⟨C,hC,hbound⟩ := positiveAction_moving_target_domination
    (𝓝 ((0,0) : ℝ × ℝ)) A B (A (0,0)) (B (0,0))
    (receiverTwoCellAugmentedAction_symmetric _)
    (receiverTwoCellAugmentedAction_positive _ hdet houter hspan.2)
    (fun U V => (receiverTwoCellAugmentedAction_continuous hk v
      (receiverCharacteristicExtendedVertex_continuous u) U V).tendsto (0,0))
    (fun U V => (receiverTwoCellObservationAction_continuous hk alpha v
      (receiverCharacteristicExtendedVertex_continuous u) U V).tendsto (0,0))
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with t ht
  intro U
  simpa only [B,receiverTwoCellObservationAction,pullAction_apply,
    trialLineCoefficientAction_diagonal,A,v] using ht U

/-- Retain the raw inner polynomial as well as its anchored part. The
raw scalar is needed when the contact edge is anchored at this SAME
physical characteristic point. -/
def receiverTwoCellFullObservationAction (k : ℕ) (alpha : ℝ) (v : Fin 4 → E 2) :
    RealAction (ReceiverCharacteristicPair k) :=
  pullAction (trialLineCoefficientAction k) (receiverTwoCellInner k v)+
    receiverTwoCellObservationAction k alpha v

theorem receiverTwoCellFullObservationAction_continuous
    {T : Type*} [TopologicalSpace T] (hk : 0 < k) (alpha : ℝ)
    (v : T → Fin 4 → E 2) (hv : ∀ i a, Continuous (fun t => v t i a))
    (U V : ReceiverCharacteristicPair k) :
    Continuous (fun t => receiverTwoCellFullObservationAction k alpha (v t) U V) :=
  (polynomialAction_continuous_of_values hk (trialLineCoefficientAction k) _ _
    (receiverTwoCellEdge_value_continuous v hv 3 2 (U 1))
    (receiverTwoCellEdge_value_continuous v hv 3 2 (V 1))).add
      (receiverTwoCellObservationAction_continuous hk alpha v hv U V)

theorem receiverCharacteristic_full_coercivity_near_zero (hk : 0 < k)
    (alpha : ℝ) {u : ℝ} (hu : 0 < u) (hu' : u < 1/8) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ t in 𝓝 ((0,0) : ℝ × ℝ), ∀ U : ReceiverCharacteristicPair k,
      coefficientSq (receiverTwoCellInner k (receiverCharacteristicExtendedVertex u t) U)+
        coefficientSq (receiverTwoCellAnchored k alpha (receiverCharacteristicExtendedVertex u t) U) ≤
        C*receiverTwoCellAugmentedAction k (receiverCharacteristicExtendedVertex u t) U U := by
  letI : FiniteDimensional ℝ (totalDegreeSpace 2 k) := totalDegreeSpace_finiteDimensional 2 k
  let v := receiverCharacteristicExtendedVertex u
  let A := fun t => receiverTwoCellAugmentedAction k (v t)
  let B := fun t => receiverTwoCellFullObservationAction k alpha (v t)
  have hdet (i : Fin 2) : receiverTwoCellDet (v (0,0)) i ≠ 0 := by
    have hd := receiverCharacteristic_limit_determinants u
    fin_cases i
    · change planeCross (v (0,0) 1-v (0,0) 0) (v (0,0) 2-v (0,0) 0) ≠ 0
      rw [hd.1]
      positivity
    · change planeCross (v (0,0) 2-v (0,0) 0) (v (0,0) 3-v (0,0) 0) ≠ 0
      rw [hd.2]
      positivity
  have hspan := receiverCharacteristic_limit_anchor_spans hu hu'
  have houter : v (0,0) 1 1 ≠ v (0,0) 0 1 := by
    intro he
    have hh := hspan.1
    rw [he,sub_self] at hh
    norm_num at hh
  obtain ⟨C,hC,hbound⟩ := positiveAction_moving_target_domination
    (𝓝 ((0,0) : ℝ × ℝ)) A B (A (0,0)) (B (0,0))
    (receiverTwoCellAugmentedAction_symmetric _)
    (receiverTwoCellAugmentedAction_positive _ hdet houter hspan.2)
    (fun U V => (receiverTwoCellAugmentedAction_continuous hk v
      (receiverCharacteristicExtendedVertex_continuous u) U V).tendsto (0,0))
    (fun U V => (receiverTwoCellFullObservationAction_continuous hk alpha v
      (receiverCharacteristicExtendedVertex_continuous u) U V).tendsto (0,0))
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with t ht
  intro U
  simpa only [B,receiverTwoCellFullObservationAction,receiverTwoCellObservationAction,
    LinearMap.add_apply,pullAction_apply,trialLineCoefficientAction_diagonal,A,v] using ht U

end RitzPk.Completion.Planar
