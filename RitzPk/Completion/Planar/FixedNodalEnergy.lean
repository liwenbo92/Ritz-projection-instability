import RitzPk.Interface.FullNodalExtension
import RitzPk.Interface.PatchEnergyAction
import RitzPk.Response.ActionComparison
import RitzPk.Completion.Planar.BellmanForms

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Classical

variable (R : _root_.Geometry.SimplicialComplex ℝ (E 2)) (V : Finset (E 2)) (k : ℕ)

/-- The existing global cardinal polynomial, now with independent
finite nodal coefficients instead of samples of a supplied function. -/
def fixedNodalCell (s : simplicialTopCells R) (w : MassIndex ↥V k → ℝ) :
    totalDegreeSpace 2 k :=
  ⟨fun x => ∑ a : MassIndex ↥V k, w a *
    ∏ v, cardinalFactor (mass a v) ((k : ℝ)*cellHat R V s v x),by
    have h (a : MassIndex ↥V k) :
        (fun x => ∏ v, cardinalFactor (mass a v) ((k : ℝ)*cellHat R V s v x)) ∈
          totalDegreeSpace 2 k := by
      exact mass_cardinal_mem a (fun v => (k : ℝ) • cellHat R V s v)
    have he : (fun x => ∑ a : MassIndex ↥V k, w a *
        ∏ v, cardinalFactor (mass a v) ((k : ℝ)*cellHat R V s v x))=
        ∑ a : MassIndex ↥V k, w a •
          (fun x => ∏ v, cardinalFactor (mass a v) ((k : ℝ)*cellHat R V s v x)) := by
      funext x
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [he]
    exact Submodule.sum_mem _ (fun a _ => (totalDegreeSpace 2 k).smul_mem _ (h a))⟩

/-- One actual matched degree-k field, linear in all global nodal
coefficients. No injectivity of the physical lattice-node map is needed. -/
def fixedNodalField : (MassIndex ↥V k → ℝ) →ₗ[ℝ]
    matchedLocalPk (fun _ : simplicialTopCells R => k) (simplicialTopCellHull R) where
  toFun w := ⟨fun s => fixedNodalCell R V k s w,by
    intro s t x hs ht
    change (∑ a : MassIndex ↥V k, w a *
      ∏ v, cardinalFactor (mass a v) ((k : ℝ)*cellHat R V s v x))=
      ∑ a : MassIndex ↥V k, w a *
        ∏ v, cardinalFactor (mass a v) ((k : ℝ)*cellHat R V t v x)
    have he (v : ↥V) : cellHat R V s v x=cellHat R V t v x :=
      cellHat_shared R V s t v ⟨hs,ht⟩
    simp_rw [he]⟩
  map_add' w z := by
    apply Subtype.ext
    funext s
    apply Subtype.ext
    funext x
    change (fixedNodalCell R V k s (w+z)).val x=
      (fixedNodalCell R V k s w).val x+(fixedNodalCell R V k s z).val x
    simp only [fixedNodalCell,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c w := by
    apply Subtype.ext
    funext s
    apply Subtype.ext
    funext x
    change (fixedNodalCell R V k s (c • w)).val x=
      c*(fixedNodalCell R V k s w).val x
    simp only [fixedNodalCell,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

@[simp] theorem fixedNodalField_value (w : MassIndex ↥V k → ℝ)
    (s : simplicialTopCells R) (x : E 2) :
    ((fixedNodalField R V k w).val s).val x=
      ∑ a : MassIndex ↥V k, w a *
        ∏ v, cardinalFactor (mass a v) ((k : ℝ)*cellHat R V s v x) := rfl

/-- Sampled coefficients give the exact pre-existing interpolant. This
is equality of whole cell polynomials, not only their nodal values. -/
theorem fixedNodalField_samples (u : E 2 → ℝ) :
    fixedNodalField R V k (fun a => u (globalLatticeNode V a))=
      globalPkInterpolant (k := k) R V u := by
  apply Subtype.ext
  funext s
  apply Subtype.ext
  rfl

/-- The complete coefficient square as an actual bilinear action. -/
def fixedNodalCoefficientAction : RealAction (MassIndex ↥V k → ℝ) :=
  ∑ a : MassIndex ↥V k, pullAction scalarProductAction (LinearMap.proj a)

@[simp] theorem fixedNodalCoefficientAction_diagonal (w : MassIndex ↥V k → ℝ) :
    fixedNodalCoefficientAction V k w w=∑ a, (w a)^2 := by
  simp only [fixedNodalCoefficientAction,LinearMap.sum_apply,pullAction_apply,
    scalarProductAction,pow_two]
  rfl

theorem fixedNodalCoefficientAction_symmetric :
    actionSymmetric (fixedNodalCoefficientAction V k) := by
  intro w z
  simp only [fixedNodalCoefficientAction,LinearMap.sum_apply,pullAction_apply,
    scalarProductAction]
  apply Finset.sum_congr rfl
  intro a ha
  exact mul_comm _ _

theorem fixedNodalCoefficientAction_positive :
    actionPositive (fixedNodalCoefficientAction V k) := by
  intro w hw
  rw [fixedNodalCoefficientAction_diagonal]
  by_contra h
  have hz : (∑ a : MassIndex ↥V k, (w a)^2)=0 :=
    le_antisymm (le_of_not_gt h) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  apply hw
  funext a
  exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (w a))).mp hz a
      (Finset.mem_univ a))

variable [Fintype (simplicialTopCells R)]

/-- One constant for this fixed R,V,k controls the actual integrated
energy for every complete coefficient vector. No geometric uniformity
or already bounded interpolant is assumed. -/
theorem fixedNodalField_energy_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ w : MassIndex ↥V k → ℝ,
      matchedEnergy (fixedNodalField R V k w) (fixedNodalField R V k w) ≤
        C*∑ a, (w a)^2 := by
  obtain ⟨C,hC,hbound⟩ := action_domination_exists
    (fixedNodalCoefficientAction V k)
    (pullAction (matchedEnergyAction (simplicialTopCellHull_isCompact R))
      (fixedNodalField R V k))
    (fixedNodalCoefficientAction_symmetric V k)
    (fixedNodalCoefficientAction_positive V k)
  refine ⟨C,hC,fun w => ?_⟩
  simpa only [pullAction_apply,matchedEnergyAction_apply,
    fixedNodalCoefficientAction_diagonal] using hbound w

variable (hV : ∀ s : simplicialTopCells R, (s.val : Set (E 2)) ⊆ V) (hk : 0 < k)

include hV hk in
theorem fixedNodalField_constant_value (c : ℝ) (s : simplicialTopCells R) (x : E 2) :
    ((fixedNodalField R V k (fun _ => c)).val s).val x=c := by
  let p : totalDegreeSpace 2 k := ⟨fun _ => c,const_mem 2 k c⟩
  have h := globalCellInterpolant_reproduce R V hV hk s p
  exact congrArg (fun q : totalDegreeSpace 2 k => q.val x) h

include hV hk in
/-- Centering coefficients subtracts the same constant from every
whole cell polynomial, including all interfaces and interior nodes. -/
theorem fixedNodalField_centered_value (w : MassIndex ↥V k → ℝ) (c : ℝ)
    (s : simplicialTopCells R) (x : E 2) :
    ((fixedNodalField R V k (fun a => w a-c)).val s).val x=
      ((fixedNodalField R V k w).val s).val x-c := by
  have h := congrArg (fun q : matchedLocalPk (fun _ : simplicialTopCells R => k)
      (simplicialTopCellHull R) => (q.val s).val x)
    ((fixedNodalField R V k).map_sub w (fun _ => c))
  change ((fixedNodalField R V k (fun a => w a-c)).val s).val x=
    ((fixedNodalField R V k w).val s).val x-
      ((fixedNodalField R V k (fun _ => c)).val s).val x at h
  rwa [fixedNodalField_constant_value R V k hV hk] at h

include hV hk in
theorem fixedNodalField_centered_gradient (w : MassIndex ↥V k → ℝ) (c : ℝ)
    (s : simplicialTopCells R) (x : E 2) :
    gradient ((fixedNodalField R V k (fun a => w a-c)).val s).val x=
      gradient ((fixedNodalField R V k w).val s).val x := by
  have he : ((fixedNodalField R V k (fun a => w a-c)).val s).val=
      fun y => ((fixedNodalField R V k w).val s).val y-c :=
    funext (fixedNodalField_centered_value R V k hV hk w c s)
  rw [he]
  unfold gradient
  rw [fderiv_sub_const]

include hV hk in
theorem fixedNodalField_centered_energy (w : MassIndex ↥V k → ℝ) (c : ℝ) :
    matchedEnergy (fixedNodalField R V k (fun a => w a-c))
        (fixedNodalField R V k (fun a => w a-c))=
      matchedEnergy (fixedNodalField R V k w) (fixedNodalField R V k w) := by
  unfold matchedEnergy
  apply Finset.sum_congr rfl
  intro s hs
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    simp only [fixedNodalField_centered_gradient R V k hV hk])

include hV hk in
/-- The same fixed-geometry constant works for every common centering
constant. It is selected before both the data and the centering. -/
theorem fixedNodalField_centered_energy_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (w : MassIndex ↥V k → ℝ) (c : ℝ),
      matchedEnergy (fixedNodalField R V k w) (fixedNodalField R V k w) ≤
        C*∑ a, (w a-c)^2 := by
  obtain ⟨C,hC,hbound⟩ := fixedNodalField_energy_bound R V k
  refine ⟨C,hC,?_⟩
  intro w c
  have h := hbound (fun a => w a-c)
  rwa [fixedNodalField_centered_energy R V k hV hk] at h

include hV hk in
/-- Direct consumer for the existing nodal interpolant. The right side
contains its literal global physical nodal samples minus one constant. -/
theorem globalPkInterpolant_centered_energy_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u : E 2 → ℝ) (c : ℝ),
      matchedEnergy (globalPkInterpolant (k := k) R V u)
          (globalPkInterpolant (k := k) R V u) ≤
        C*∑ a : MassIndex ↥V k, (u (globalLatticeNode V a)-c)^2 := by
  obtain ⟨C,hC,hbound⟩ := fixedNodalField_centered_energy_bound R V k hV hk
  refine ⟨C,hC,?_⟩
  intro u c
  have h := hbound (fun a => u (globalLatticeNode V a)) c
  rwa [fixedNodalField_samples R V k u] at h

end RitzPk.Completion.Planar
