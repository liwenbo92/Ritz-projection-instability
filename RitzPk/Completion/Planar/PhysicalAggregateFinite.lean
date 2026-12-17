import RitzPk.Completion.Planar.PhysicalTraceData
import RitzPk.Completion.Planar.PhysicalMinimizerMaps
import RitzPk.Completion.Planar.StationaryEnergyCancellation
import RitzPk.Completion.Planar.MixedCenter

/-!
# Exact two-child aggregate and the bounded central trace component

This module expands the actual stationary aggregate at its actual full
minimizer. In dimension two the two physical weights equal one. Short
normalization is an exact similarity, so its trace is unchanged even
though its condition number need not be uniformly bounded.

The normalized aggregate is exactly id + epsilon times the complete
central-velocity map + endpointSign times the actual satellite map.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 800000

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Filter
open scoped BigOperators Topology Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

section FiniteTrace
variable {X : Type*} [AddCommGroup X] [Module ℝ X]
  [FiniteDimensional ℝ X]

/-- The original matrix trace written in its actual finite basis. -/
theorem coefficientTrace_eq_basis_sum (T : Module.End ℝ X) :
    coefficientTrace T = ∑ i,
      (Module.finBasis ℝ X).coord i
        (T ((Module.finBasis ℝ X) i)) := by
  simp only [coefficientTrace,Matrix.trace,Matrix.diag,LinearMap.toMatrix_apply]
  <;> rfl

theorem coefficientTrace_add (A B : Module.End ℝ X) :
    coefficientTrace (A+B)=coefficientTrace A+coefficientTrace B := by
  simp only [coefficientTrace_eq_basis_sum,LinearMap.add_apply,map_add,
    Finset.sum_add_distrib]

theorem coefficientTrace_smul (a : ℝ) (A : Module.End ℝ X) :
    coefficientTrace (a • A)=a*coefficientTrace A := by
  simp only [coefficientTrace_eq_basis_sum,LinearMap.smul_apply,map_smul,
    smul_eq_mul,Finset.mul_sum]

theorem coefficientTrace_neg (A : Module.End ℝ X) :
    coefficientTrace (-A)= -coefficientTrace A := by
  simpa only [neg_one_smul,neg_one_mul] using coefficientTrace_smul (-1) A

theorem coefficientTrace_id :
    coefficientTrace (LinearMap.id : Module.End ℝ X)=(Module.finrank ℝ X : ℝ) := by
  simp [coefficientTrace_eq_basis_sum]

/-- Cyclicity is proved in the fixed full basis. No choice of a reduced
trace, eigenbasis, spectral multiplicity or norm estimate is used. -/
theorem coefficientTrace_comp_comm (A B : Module.End ℝ X) :
    coefficientTrace (A.comp B)=coefficientTrace (B.comp A) := by
  let b := Module.finBasis ℝ X
  have hexpand (S T : Module.End ℝ X)
      (i : Fin (Module.finrank ℝ X)) :
      b.coord i (S (T (b i)))=
        ∑ l, b.coord l (T (b i))*b.coord i (S (b l)) := by
    conv_lhs => rw [← b.sum_repr (T (b i))]
    simp only [map_sum,map_smul,smul_eq_mul]
    <;> rfl
  rw [coefficientTrace_eq_basis_sum,coefficientTrace_eq_basis_sum]
  change (∑ i, b.coord i (A (B (b i))))=
    ∑ i, b.coord i (B (A (b i)))
  calc
    _ = ∑ i, ∑ l, b.coord l (B (b i))*b.coord i (A (b l)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hexpand A B i
    _ = ∑ l, ∑ i, b.coord i (A (b l))*b.coord l (B (b i)) := by
      rw [Finset.sum_comm]
      simp only [mul_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (hexpand B A i).symm

end FiniteTrace

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

/-- The actual receiver transfer of the complete global stationary
minimizer. It is not the separately solved unit source receiver column. -/
def normalizedSatelliteTransfer : Module.End ℝ (PlanarState k alpha) :=
  (R.normalizedTrace hk).comp
    (((R.response k hk).child (R.childIndex 1)).comp
      (R.normalizedMinimizerLinear hk))

@[simp] theorem normalizedSatelliteTransfer_apply (x : PlanarState k alpha) :
    R.normalizedSatelliteTransfer hk x=
      R.normalizedReceiverTrace hk (R.normalizedMinimizer hk x) := rfl

/-- The original physical aggregate in its complete short-normalized
coordinates. Only the coordinates change; the stationary response does not. -/
def normalizedAggregate : Module.End ℝ (PlanarState k alpha) :=
  (R.normalizedTrace hk).comp ((R.aggregate k hk).comp (R.normalizedRoot hk))

theorem normalizedAggregate_eq_short_conjugate :
    R.normalizedAggregate hk=(shortScale p.u).comp
      ((coordinateAggregate R hk).comp (shortScaleInv p.u)) := by
  apply LinearMap.ext
  intro x
  rfl

/-- Exact expansion of both original children, their original signs and
their d=2 weights at the same actual stationary minimizing field. -/
theorem aggregate_two_child_split (z : R.geometry.Trace R.traceGeometry k) :
    R.aggregate k hk z=
      (R.response k hk).child (R.childIndex 0)
        ((R.response k hk).lift (R.response k hk).stationaryResponse.S
          (R.response k hk).stationaryResponse.psd z)+
      endpointSign k • (R.response k hk).child (R.childIndex 1)
        ((R.response k hk).lift (R.response k hk).stationaryResponse.S
          (R.response k hk).stationaryResponse.psd z) := by
  have hweight (i : Fin R.geometry.count) : (R.response k hk).weight i=1 := by
    change (R.geometry.child i).ratio^(2-2)=1
    simp
  simp only [aggregate,childSum,LinearMap.sum_apply,LinearMap.smul_apply]
  calc
    _ = ∑ i : Fin 2, R.signs k (R.childIndex i) •
        (R.response k hk).transfer (R.response k hk).stationaryResponse
          (R.childIndex i) z := by
      apply Fintype.sum_equiv R.childIndex.symm
      intro i
      rw [hweight,R.childIndex.apply_symm_apply,one_mul]
    _ = _ := by
      simp [Fin.sum_univ_two,signs,endpointSign,ResponseFrame.transfer,
        LinearMap.comp_apply]

/-- An equality of actual full endomorphisms, before any asymptotic
source-cut, affine or rank-one expansion. -/
theorem normalizedAggregate_two_child :
    R.normalizedAggregate hk=(LinearMap.id : Module.End ℝ (PlanarState k alpha))+
      p.epsilon • R.normalizedMinimizerVelocityLinear hk+
      endpointSign k • R.normalizedSatelliteTransfer hk := by
  apply LinearMap.ext
  intro x
  change R.normalizedTrace hk (R.aggregate k hk (R.normalizedRoot hk x))=
    x+p.epsilon • R.normalizedCentralVelocity hk x (R.normalizedMinimizer hk x)+
      endpointSign k • R.normalizedReceiverTrace hk (R.normalizedMinimizer hk x)
  rw [R.aggregate_two_child_split hk]
  change R.normalizedTrace hk
      ((R.response k hk).child (R.childIndex 0) (R.normalizedMinimizer hk x)+
        endpointSign k • (R.response k hk).child (R.childIndex 1)
          (R.normalizedMinimizer hk x))=_
  rw [map_add,map_smul,R.normalizedCentralTrace_update hk x]
  <;> rfl

/-- Exact trace invariance of the potentially ill-conditioned short
normalization. This conclusion is purely algebraic. -/
theorem normalizedAggregate_coefficientTrace :
    coefficientTrace (X := PlanarState k alpha) (R.normalizedAggregate hk)=coefficientTrace (X := PlanarState k alpha) (coordinateAggregate R hk) := by
  rw [R.normalizedAggregate_eq_short_conjugate hk,coefficientTrace_comp_comm]
  congr 1
  apply LinearMap.ext
  intro x
  change coordinateAggregate R hk (shortScaleInv p.u (shortScale p.u x))=
    coordinateAggregate R hk x
  rw [(shortScale_inverse p.u R.positive.u_pos x).2]

/-- The original physical trace defect is split exactly into its central
velocity trace and its still-unexpanded actual satellite transfer. -/
theorem physicalTraceDefect_two_child :
    physicalTraceDefect R hk=
      -coefficientTrace (X := PlanarState k alpha) (R.normalizedMinimizerVelocityLinear hk)-
        (endpointSign k/p.epsilon)*coefficientTrace (X := PlanarState k alpha) (R.normalizedSatelliteTransfer hk) := by
  have htrace : coefficientTrace (X := PlanarState k alpha) (coordinateAggregate R hk)=
      (Module.finrank ℝ (PlanarState k alpha) : ℝ)+
        p.epsilon*coefficientTrace (X := PlanarState k alpha) (R.normalizedMinimizerVelocityLinear hk)+
        endpointSign k*coefficientTrace (X := PlanarState k alpha) (R.normalizedSatelliteTransfer hk) := by
    rw [← R.normalizedAggregate_coefficientTrace hk,R.normalizedAggregate_two_child hk,
      coefficientTrace_add,coefficientTrace_add,coefficientTrace_id,
      coefficientTrace_smul,coefficientTrace_smul]
  unfold physicalTraceDefect
  rw [htrace]
  field_simp [R.positive.epsilon_pos.ne']
  <;> ring

end PhysicalModel

end RitzPk.Completion.Planar
