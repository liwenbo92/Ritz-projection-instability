import RitzPk.Completion.Inputs.DisjointSeries
import RitzPk.Completion.Geometry.Approximation

/-! Common-input goal types and the source-specific countable scheduling
algebra. These definitions expose quantifiers; they are not claims that
the physical catalogue exists. In particular I06 fixes its entire supplied
collection before constructing U, and I04 keeps the signal independent of
the later geometry degree q. -/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Inputs
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped ENNReal Topology
variable {d : ℕ}

/-- All regularity statements concern this chosen actual representative.
The graph element carries the physical weak gradient. -/
structure CommonInput (Ω : TopologicalSpace.Opens (E d)) (ε : ℝ) where
  u : H01 Ω
  value : E d → ℝ
  representation : H01_value Ω u =ᵐ[volume] value
  nonnegative : ∀ x, 0 ≤ value x
  continuous : Continuous value
  unit : physicalEssentialSup Ω u = 1
  compact : HasCompactSupport value
  inside : tsupport value ⊆ (Ω : Set (E d))
  accumulation : E d
  accumulationInside : accumulation ∈ (Ω : Set (E d))
  smoothOff : ∀ x, x ≠ accumulation → ContDiffAt ℝ (↑(⊤ : ℕ∞)) value x
  energy : ‖H01_gradient Ω u‖ ≤ ε

def commonInputOfDisjointFamily {Ω : TopologicalSpace.Opens (E d)} {k : ℕ}
    (F : DisjointPhysicalFamily Ω k) (hd : 2 ≤ d) (ε : ℝ)
    (hsmall : F.CE / Real.sqrt 3 ≤ ε) : CommonInput Ω ε where
  u := F.input continuousCoefficient
  value := F.value continuousCoefficient
  representation := F.input_value_ae hd continuousCoefficient (by
    intro j
    rw [abs_of_nonneg (continuousCoefficient_range j).1]
    exact (continuousCoefficient_range j).2)
  nonnegative := fun x => (F.value_range continuousCoefficient continuousCoefficient_range x).1
  continuous := (continuous_input_on_chosen_family F hd).1
  unit := (continuous_input_on_chosen_family F hd).2.1
  compact := F.commonCompact.of_isClosed_subset isClosed_closure (F.value_support continuousCoefficient)
  inside := (F.value_support continuousCoefficient).trans F.commonInside
  accumulation := F.accumulation
  accumulationInside := F.accumulationInside
  smoothOff := F.value_smooth_off continuousCoefficient
  energy := (continuous_input_on_chosen_family F hd).2.2.trans hsmall

def FixedInputGrowth {Ω : TopologicalSpace.Opens (E d)} {k : ℕ} {hd : 2 ≤ d}
    {sign : SourceSign} {C : StructuralConstants d Ω} {ell Λ ν : ℝ}
    (F : StrongFamily Ω k hd sign C ell Λ ν) (u : H01 Ω) : Prop :=
  ∀ J, 1 ≤ J → C.signal * C.growth ^ J ≤
    (physicalEssentialSup Ω ((F.stage J).ambientOperator Ω (F.inner J) hd u)).toReal

/-- For moving or supplied stage domains in B, the approximated input
class is H01(Ω) after zero extension. Density of H01(B) would generally
be false when Ω is a proper subset of the common ambient ball. -/
def OriginalDomainGradientConverges
    (Ω B : TopologicalSpace.Opens (E d)) (hΩB : Ω ≤ B)
    {k : ℕ} {hd : 2 ≤ d} {sign : SourceSign}
    {C : StructuralConstants d B} {ell Λ ν : ℝ}
    (F : StrongFamily B k hd sign C ell Λ ν) : Prop :=
  ∀ u : H01 Ω, Tendsto (fun J =>
    ‖H01_gradient B (H01_inclusion hΩB u -
      (F.stage J).ambientOperator B (F.inner J) hd (H01_inclusion hΩB u))‖)
    atTop (𝓝 0)

def FixedInputStrongTheorem (Ω : TopologicalSpace.Opens (E d)) (u : H01 Ω)
    (k : ℕ) (hd : 2 ≤ d) (ell : ℝ)
    (extras : ∀ C : StructuralConstants d Ω, ∀ Λ ν : ℝ,
      StrongFamily Ω k hd .nonnegative C ell Λ ν → Prop) : Prop :=
  ∃ C : StructuralConstants d Ω, ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
    ∃ F : StrongFamily Ω k hd .nonnegative C ell Λ ν,
      FixedInputGrowth F u ∧ extras C Λ ν F

def ExactNestedApproximation {Ω : TopologicalSpace.Opens (E d)} {k : ℕ}
    {hd : 2 ≤ d} {C : StructuralConstants d Ω} {ell Λ ν : ℝ}
    (F : StrongFamily Ω k hd .nonnegative C ell Λ ν) : Prop :=
  F.Exact ∧ F.LiteralSpaceNested ∧ F.H01Approximation

/-- I03's conclusion prefix, for an already fixed admitted realization.
The realization-preservation predicate must be supplied by that branch;
it cannot be filled by an abstract label or by arbitrary varying maps. -/
def InputBeforeDegree (Ω : TopologicalSpace.Opens (E d)) (hd : 2 ≤ d)
    (ell ε : ℝ)
    (preserves : ∀ k, ∀ C : StructuralConstants d Ω, ∀ Λ ν : ℝ,
      StrongFamily Ω k hd .nonnegative C ell Λ ν → Prop) : Prop :=
  ∃ U : CommonInput Ω ε, ∀ k : ℕ, 1 ≤ k →
    FixedInputStrongTheorem Ω U.u k hd ell
      (fun C Λ ν F => ExactNestedApproximation F ∧ preserves k C Λ ν F)

/-- I04's conclusion prefix on a common bounded ambient B. There is no
claim that a moving D_J lies inside Ω; only D_J≤B is used. Signal constants
precede q, whereas geometry constants and the selected mesh may depend on q. -/
def InputBeforeDegreeAndGeometry
    (Ω B : TopologicalSpace.Opens (E d)) (hΩB : Ω ≤ B) (hd : 2 ≤ d) (ell ε : ℝ)
    (extras : ∀ k q : ℕ, ∀ C : StructuralConstants d B, ∀ Λ ν : ℝ,
      StrongFamily B k hd .nonnegative C ell Λ ν → Prop) : Prop :=
  ∃ U : CommonInput Ω ε, ∀ k : ℕ, 1 ≤ k →
    ∃ c γ : ℝ, 0 < c ∧ 1 < γ ∧ ∀ q : ℕ, 1 ≤ q →
    ∃ C : StructuralConstants d B, C.signal = c ∧ C.growth = γ ∧
      ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ F : StrongFamily B k hd .nonnegative C ell Λ ν,
        FixedInputGrowth F (H01_inclusion hΩB U.u) ∧
        (∀ J, (F.stage J).HasPolynomialGeometry q) ∧ extras k q C Λ ν F

/-- I05 fixes the one q-presentation/core before this input exists. -/
def InputAtFixedGeometryDegree
    (Ω B : TopologicalSpace.Opens (E d)) (hΩB : Ω ≤ B)
    (hd : 2 ≤ d) (q : ℕ) (ell ε : ℝ)
    (extras : ∀ k, ∀ C : StructuralConstants d B, ∀ Λ ν : ℝ,
      StrongFamily B k hd .nonnegative C ell Λ ν → Prop) : Prop :=
  ∃ U : CommonInput Ω ε, ∀ k : ℕ, 1 ≤ k →
    FixedInputStrongTheorem B (H01_inclusion hΩB U.u) k hd ell
      (fun C Λ ν F => (∀ J, (F.stage J).HasPolynomialGeometry q) ∧ extras k C Λ ν F)

/-- I06 fixes the *whole* collection predicate before U. A strict energy
budget is retained, and no interstage nesting is inserted. -/
def InputAfterPrescribedCollection
    (Ω B : TopologicalSpace.Opens (E d)) (hΩB : Ω ≤ B)
    (hd : 2 ≤ d) (ell ε : ℝ)
    (belongs : ∀ i k : ℕ, ∀ C : StructuralConstants d B, ∀ Λ ν : ℝ,
      StrongFamily B k hd .nonnegative C ell Λ ν → Prop) : Prop :=
  ∃ U : CommonInput Ω ε, ‖H01_gradient Ω U.u‖ < ε ∧
    ∀ i k : ℕ, 1 ≤ k →
    FixedInputStrongTheorem B (H01_inclusion hΩB U.u) k hd ell
      (fun C Λ ν F => belongs i k C Λ ν F ∧ OriginalDomainGradientConverges Ω B hΩB F)

/-- Sibling row j=0 represents the positive source index J=1. The
negative affine intercept is retained, not dropped from the clock. -/
def siblingLevel (row j : ℕ) : ℕ := 2 ^ (row+1) * (2*j+1)

theorem siblingLevel_affine (row j : ℕ) :
    siblingLevel row j = 2 ^ (row+2) * j + 2 ^ (row+1) := by
  simp only [siblingLevel, pow_succ]
  ring

theorem siblingLevel_bounds (row j : ℕ) :
    2 ^ (row+1) * (j+1) ≤ siblingLevel row j ∧
    siblingLevel row j < 2 ^ (row+2) * (j+1) := by
  have hp : 0 < 2 ^ (row+1) := pow_pos (by decide : 0 < (2 : ℕ)) _
  constructor
  · unfold siblingLevel
    exact Nat.mul_le_mul_left _ (by omega)
  · unfold siblingLevel
    rw [show 2^(row+2) = (2:ℕ)^(row+1)*2 from pow_succ _ _, mul_assoc _ 2 (j+1)]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hp

def holderCoefficient (A α : ℝ) (j : ℕ) : ℝ := (A ^ (-α)) ^ j

theorem holderCoefficient_range (A α : ℝ) (hA : 1 < A) (hα : 0 < α) :
    ∀ j, 0 ≤ holderCoefficient A α j ∧ holderCoefficient A α j ≤ 1 := by
  have hA0 : 0 < A := lt_trans zero_lt_one hA
  have hlog : 0 < Real.log A := Real.log_pos hA
  have hb0 : 0 ≤ A ^ (-α) := (Real.rpow_pos_of_pos hA0 _).le
  have hb1 : A ^ (-α) ≤ 1 := by
    rw [Real.rpow_def_of_pos hA0]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  intro j
  exact ⟨pow_nonneg hb0 j, pow_le_one₀ hb0 hb1⟩

theorem holderCoefficient_tendsto (A α : ℝ) (hA : 1 < A) (hα : 0 < α) :
    Tendsto (holderCoefficient A α) atTop (𝓝 0) := by
  have hA0 : 0 < A := lt_trans zero_lt_one hA
  have hlog : 0 < Real.log A := Real.log_pos hA
  have hb0 : 0 ≤ A ^ (-α) := (Real.rpow_pos_of_pos hA0 _).le
  have hb1 : A ^ (-α) < 1 := by
    rw [Real.rpow_def_of_pos hA0]
    exact Real.exp_lt_one_iff.mpr (by nlinarith)
  exact tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1

theorem holder_growth_base (γ A α : ℝ) (hγ : 1 < γ) (hA : 1 < A)
    (hα : α < Real.log γ / Real.log A) : 1 < γ * A ^ (-α) := by
  have hA0 : 0 < A := lt_trans zero_lt_one hA
  have hγ0 : 0 < γ := lt_trans zero_lt_one hγ
  have hlogA : 0 < Real.log A := Real.log_pos hA
  have hprod := (lt_div_iff₀ hlogA).mp hα
  calc
    1 = Real.exp 0 := (Real.exp_zero).symm
    _ < Real.exp (Real.log γ + Real.log A * (-α)) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    _ = γ * A ^ (-α) := by
      rw [Real.exp_add, Real.exp_log hγ0, Real.rpow_def_of_pos hA0]

/-- I07 keeps exactly the already selected family and its original j.
The exponential factor comes from the strict logarithmic inequality. -/
theorem holder_input_same_index_growth {Ω : TopologicalSpace.Opens (E d)}
    {k : ℕ} (F : DisjointPhysicalFamily Ω k) (hd : 2 ≤ d)
    (A α : ℝ) (hA : 1 < A) (hα : 0 < α) (j : ℕ) :
    (F.c / F.reaction) * F.γ * (F.γ * A ^ (-α)) ^ j ≤
      (physicalEssentialSup Ω ((F.stage j).ambientOperator Ω (F.inner j) hd
        (F.input (holderCoefficient A α)))).toReal := by
  have h := (F.input_growth hd (holderCoefficient A α) (holderCoefficient_range A α hA hα) j).2
  convert h using 1 <;> simp only [holderCoefficient, mul_pow, pow_succ] <;> ring

def HolderBound (f : E d → ℝ) (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, |f x - f y| ≤ C * dist x y ^ α

/-- At two points at most two of the actual disjoint profiles occur.
The estimate uses their differences, including the zero value of each
profile outside its own host; no quantitative gap between hosts is needed. -/
theorem disjoint_holder_of_profiles {Ω : TopologicalSpace.Opens (E d)}
    {k : ℕ} (F : DisjointPhysicalFamily Ω k) (a : ℕ → ℝ) (α C : ℝ)
    (hC : 0 ≤ C)
    (h : ∀ j x y, |a j*F.source j x-a j*F.source j y| ≤ C*dist x y^α) :
    HolderBound (F.value a) α := by
  refine ⟨2*C,mul_nonneg (by norm_num) hC,?_⟩
  intro x y
  have hnonneg : 0 ≤ C*dist x y^α := mul_nonneg hC (Real.rpow_nonneg dist_nonneg _)
  by_cases hx : ∃ i, F.source i x ≠ 0
  · obtain ⟨i,hi⟩ := hx
    by_cases hy : ∃ j, F.source j y ≠ 0
    · obtain ⟨j,hj⟩ := hy
      by_cases hij : i=j
      · subst j
        rw [F.value_at_nonzero a x i hi,F.value_at_nonzero a y i hj]
        exact (h i x y).trans (by nlinarith)
      · have hiy : F.source i y=0 := F.source_zero_of_other y j hj i hij
        have hjx : F.source j x=0 := F.source_zero_of_other x i hi j (Ne.symm hij)
        rw [F.value_at_nonzero a x i hi,F.value_at_nonzero a y j hj]
        have he : a i*F.source i x-a j*F.source j y =
            (a i*F.source i x-a i*F.source i y)+
              (a j*F.source j x-a j*F.source j y) := by rw [hiy,hjx]; ring
        rw [he]
        calc
          _ ≤ |a i*F.source i x-a i*F.source i y|+
              |a j*F.source j x-a j*F.source j y| := abs_add_le _ _
          _ ≤ C*dist x y^α+C*dist x y^α := add_le_add (h i x y) (h j x y)
          _ = _ := by ring
    · have hy0 : ∀ j, F.source j y=0 := by simpa using hy
      rw [F.value_at_nonzero a x i hi,F.value_at_zero a y hy0]
      have hi' := h i x y
      rw [hy0 i,mul_zero] at hi'
      exact hi'.trans (by nlinarith)
  · have hx0 : ∀ j, F.source j x=0 := by simpa using hx
    by_cases hy : ∃ j, F.source j y ≠ 0
    · obtain ⟨j,hj⟩ := hy
      rw [F.value_at_zero a x hx0,F.value_at_nonzero a y j hj]
      have hj' := h j x y
      rw [hx0 j,mul_zero] at hj'
      exact hj'.trans (by nlinarith)
    · have hy0 : ∀ j, F.source j y=0 := by simpa using hy
      rw [F.value_at_zero a x hx0,F.value_at_zero a y hy0,sub_self,abs_zero]
      nlinarith

/-- Literal cancellation of the coefficient scale against the profile
scale, valid at every original index including j=0. -/
theorem holderCoefficient_scale_cancel (A α : ℝ) (hA : 0 < A) (j : ℕ) :
    holderCoefficient A α j*(A^j)^α=1 := by
  unfold holderCoefficient
  rw [← Real.rpow_mul_natCast hA.le (-α) j,← Real.rpow_natCast_mul hA.le j α,
    ← Real.rpow_add hA]
  rw [show (-α)*(j : ℝ)+(j : ℝ)*α=0 by ring,Real.rpow_zero]

theorem holder_representative {Ω : TopologicalSpace.Opens (E d)}
    {k : ℕ} (F : DisjointPhysicalFamily Ω k)
    (A α Cg : ℝ) (hA : 1 < A) (hα : 0 < α) (hα1 : α ≤ 1)
    (hCg : 0 < Cg)
    (hLip : ∀ j x y, |F.source j x - F.source j y| ≤ Cg * A ^ (j+1) * dist x y) :
    HolderBound (F.value (holderCoefficient A α)) α := by
  let L := max 1 (Cg*A)
  have hL : 0 ≤ L := le_trans zero_le_one (le_max_left _ _)
  have hA0 : 0 < A := zero_lt_one.trans hA
  have hrange := holderCoefficient_range A α hA hα
  apply disjoint_holder_of_profiles F (holderCoefficient A α) α L hL
  intro j x y
  have ha : 0 ≤ holderCoefficient A α j := (hrange j).1
  have hp : 0 ≤ A^j*dist x y := mul_nonneg (pow_nonneg hA0.le j) dist_nonneg
  have hunit : |F.source j x-F.source j y| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith [(F.sourceRange j x).1,(F.sourceRange j x).2,
      (F.sourceRange j y).1,(F.sourceRange j y).2]
  have hlinear : |F.source j x-F.source j y| ≤ L*(A^j*dist x y) := by
    calc
      _ ≤ Cg*A^(j+1)*dist x y := hLip j x y
      _ = (Cg*A)*(A^j*dist x y) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hp
  have hcancel : holderCoefficient A α j*(A^j*dist x y)^α = dist x y^α := by
    rw [Real.mul_rpow (pow_nonneg hA0.le j) dist_nonneg,← mul_assoc,
      holderCoefficient_scale_cancel A α hA0 j,one_mul]
  rw [← mul_sub,abs_mul,abs_of_nonneg ha]
  by_cases hsmall : A^j*dist x y ≤ 1
  · have hpower : A^j*dist x y ≤ (A^j*dist x y)^α := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge' hp hsmall hα.le hα1
    calc
      _ ≤ holderCoefficient A α j*(L*(A^j*dist x y)) :=
        mul_le_mul_of_nonneg_left hlinear ha
      _ ≤ holderCoefficient A α j*(L*(A^j*dist x y)^α) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpower hL) ha
      _ = L*dist x y^α := by rw [mul_left_comm, hcancel]
  · have hpower : 1 ≤ (A^j*dist x y)^α := by
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge hsmall)) hα.le
    calc
      _ ≤ holderCoefficient A α j*(A^j*dist x y)^α :=
        mul_le_mul_of_nonneg_left (hunit.trans hpower) ha
      _ = dist x y^α := hcancel
      _ ≤ L*dist x y^α := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 (Cg*A))
          (Real.rpow_nonneg dist_nonneg α)

theorem holder_input_on_chosen_family {Ω : TopologicalSpace.Opens (E d)}
    {k : ℕ} (F : DisjointPhysicalFamily Ω k) (hd : 2 ≤ d)
    (A α Cg : ℝ) (hA : 1 < A) (hα : 0 < α) (hα1 : α ≤ 1)
    (hCg : 0 < Cg)
    (hLip : ∀ j x y, |F.source j x - F.source j y| ≤ Cg * A ^ (j+1) * dist x y) :
    Continuous (F.value (holderCoefficient A α)) ∧
    HolderBound (F.value (holderCoefficient A α)) α ∧
    physicalEssentialSup Ω (F.input (holderCoefficient A α)) = 1 ∧
    ‖H01_gradient Ω (F.input (holderCoefficient A α))‖ ≤ F.CE / Real.sqrt 3 := by
  have hr := holderCoefficient_range A α hA hα
  have habs (j : ℕ) : |holderCoefficient A α j| ≤ 1 := by
    rw [abs_of_nonneg (hr j).1]
    exact (hr j).2
  exact ⟨F.value_continuous (holderCoefficient A α) habs (holderCoefficient_tendsto A α hA hα),
    holder_representative F A α Cg hA hα hα1 hCg hLip,
    F.input_unit hd (holderCoefficient A α) hr 0 (by simp [holderCoefficient]),
    (F.input_sharp_energy hd (holderCoefficient A α) habs).2⟩

end RitzPk.Completion.Inputs
