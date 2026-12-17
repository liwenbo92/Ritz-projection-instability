import RitzPk.Completion.Core.PolynomialGeometry
import RitzPk.Completion.Core.PolynomialScalarClock
import Mathlib.Tactic

/-!
# One preselected geometry clock for the actual fixed volume maps
The original modulus and reference clock have been extracted verbatim.
A common envelope is constructed from the finite cellwise Hölder data.
The fixed interpolation and dilation constants are included before choosing
a level. Only the constants, not the realization, may vary with the exponent.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter Metric
open scoped Topology Classical BigOperators

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Actual volume derivative modulus of one fixed reconstructed reference.
All cells contribute to one maximum; separate good scales cannot be
chosen independently on different cells. -/
def fullVolumeModulus (R : FixedRealization Ω) (q : ℕ) (t : ℝ) : ℝ :=
  |t|+sSup {v : ℝ | ∃ i, ∃ x ∈ (R.mesh.T i).refCell,
    ∃ y ∈ (R.mesh.T i).refCell, dist x y ≤ |t| ∧
      v = ‖iteratedFDeriv ℝ q (R.mesh.T i).forward x-
        iteratedFDeriv ℝ q (R.mesh.T i).forward y‖}

/-- The fixed clock is tied to derivatives of the SAME actual reference
maps subsequently interpolated. It is selected before solution degree
and every grading pair in P10_universal. -/
structure UniversalReferenceClock (R : FixedRealization Ω) (q : ℕ) where
  scaleUnit : ℝ
  scaleUnit_pos : 0 < scaleUnit
  regular : ∀ i, RegularCellExtension (R.mesh.T i) q
  modulus : SubpowerModulus (fullVolumeModulus R q)
  clock : UniversalPolynomialClock q (fullVolumeModulus R q) scaleUnit

/-- The coefficient is shared over the actual finite family. This estimate
also holds for t > 1 and pays a structural dilation of the argument. -/
theorem fullVolumeModulus_oscillation_bound {q : ℕ} (R : FixedRealization Ω)
    {α : ℝ} (hα : 0 < α)
    (hcell : ∀ i, TopDerivativeHolder q α (R.mesh.T i).forward (R.mesh.T i).refCell) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, fullVolumeModulus R q t ≤ |t|+C*|t|^α := by
  classical
  unfold TopDerivativeHolder at hcell
  choose C hC hK using hcell
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC i), ?_⟩
  intro t
  unfold fullVolumeModulus
  apply add_le_add le_rfl
  apply Real.sSup_le
  · rintro v ⟨i,x,hx,y,hy,hxy,rfl⟩
    exact (hK i x hx y hy).trans (mul_le_mul
      (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i))
      (Real.rpow_le_rpow dist_nonneg hxy hα.le)
      (Real.rpow_nonneg dist_nonneg _) (Finset.sum_nonneg (fun j _ => hC j)))
  · exact mul_nonneg (Finset.sum_nonneg (fun j _ => hC j))
      (Real.rpow_nonneg (abs_nonneg _) _)

theorem fullVolumeModulus_nonnegative (R : FixedRealization Ω) (q : ℕ) (t : ℝ) :
    0 ≤ fullVolumeModulus R q t := by
  apply add_nonneg (abs_nonneg _)
  apply Real.sSup_nonneg
  rintro v ⟨i,x,hx,y,hy,hxy,rfl⟩
  exact norm_nonneg _

/-- Continuity on the actual closed reference cells suffices here.
No bound on a derivative outside them is taken. -/
theorem fullVolumeModulus_monotone {q : ℕ} (R : FixedRealization Ω)
    (reg : ∀ i, RegularCellExtension (R.mesh.T i) q) :
    MonotoneOn (fullVolumeModulus R q) (Ici 0) := by
  classical
  have hbounded : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ (R.mesh.T i).refCell,
      ‖iteratedFDeriv ℝ q (R.mesh.T i).forward x‖ ≤ C := by
    intro i
    let T := R.mesh.T i
    let G := reg i
    have hwithin : ContinuousOn
        (iteratedFDerivWithin ℝ q T.forward G.neighborhood) G.neighborhood :=
      G.regular.continuousOn_iteratedFDerivWithin le_rfl G.neighborhood_open.uniqueDiffOn
    have hglobal : ContinuousOn (iteratedFDeriv ℝ q T.forward) G.neighborhood :=
      hwithin.congr (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ)
        (f := T.forward) q G.neighborhood_open).symm
    have hcompact : IsCompact (R.mesh.T i).refCell := by
      rw [R.mesh.refSimplex]
      exact (Set.finite_range _).isCompact_convexHull ℝ
    obtain ⟨C,hC⟩ := hcompact.exists_bound_of_continuousOn (hglobal.mono G.contains)
    refine ⟨max 0 C,le_max_left _ _,?_⟩
    exact fun x hx => (hC x hx).trans (le_max_right _ _)
  choose C hC hK using hbounded
  intro s hs t ht hst
  have habs : |s| ≤ |t| := by
    simpa only [abs_of_nonneg (mem_Ici.mp hs),abs_of_nonneg (mem_Ici.mp ht)] using hst
  unfold fullVolumeModulus
  apply add_le_add habs
  apply Real.sSup_le
  · rintro v ⟨i,x,hx,y,hy,hxy,rfl⟩
    refine le_csSup ?_ ⟨i,x,hx,y,hy,hxy.trans habs,rfl⟩
    refine ⟨(∑ j, C j)+(∑ j, C j),?_⟩
    rintro w ⟨j,u,hu,v,hv,_,rfl⟩
    have hj : C j ≤ ∑ l, C l :=
      Finset.single_le_sum (fun l _ => hC l) (Finset.mem_univ j)
    exact (norm_sub_le _ _).trans (add_le_add ((hK j u hu).trans hj) ((hK j v hv).trans hj))
  · apply Real.sSup_nonneg
    rintro v ⟨i,x,hx,y,hy,_,rfl⟩
    exact norm_nonneg _

/-- A single common modulus, with both a structural coefficient A and a
fixed spatial dilation D, still has every below-one exponent. -/
theorem fullVolumeModulus_scaled_subpower {q : ℕ} (R : FixedRealization Ω)
    (reg : ∀ i, RegularCellExtension (R.mesh.T i) q)
    (hcell : ∀ α : ℝ, 0 < α → α < 1 →
      ∀ i, TopDerivativeHolder q α (R.mesh.T i).forward (R.mesh.T i).refCell)
    {A D : ℝ} (hA : 0 < A) (hD : 0 < D) :
    SubpowerModulus (fun t => A*fullVolumeModulus R q (D*t)) := by
  refine ⟨fun t _ => mul_nonneg hA.le (fullVolumeModulus_nonnegative R q _),?_,?_⟩
  · intro s hs t ht hst
    exact mul_le_mul_of_nonneg_left ((fullVolumeModulus_monotone R reg)
      (mul_nonneg hD.le hs) (mul_nonneg hD.le ht)
      (mul_le_mul_of_nonneg_left hst hD.le)) hA.le
  · intro α hα hα1
    obtain ⟨C,hC,hosc⟩ := fullVolumeModulus_oscillation_bound R hα (hcell α hα hα1)
    refine ⟨A*(D+C*D^α),by positivity,?_⟩
    intro t ht ht1
    have htp : t ≤ t^α := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge' ht.le ht1 hα.le hα1.le
    have hb := hosc (D*t)
    rw [abs_of_pos (mul_pos hD ht),Real.mul_rpow hD.le ht.le] at hb
    calc
      _ ≤ A*(D*t+C*(D^α*t^α)) := mul_le_mul_of_nonneg_left hb hA.le
      _ ≤ A*(D*t^α+C*(D^α*t^α)) := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left htp hD.le) le_rfl) hA.le
      _ = _ := by ring

theorem fullVolumeModulus_subpower {q : ℕ} (R : FixedRealization Ω)
    (reg : ∀ i, RegularCellExtension (R.mesh.T i) q)
    (hcell : ∀ α : ℝ, 0 < α → α < 1 →
      ∀ i, TopDerivativeHolder q α (R.mesh.T i).forward (R.mesh.T i).refCell) :
    SubpowerModulus (fullVolumeModulus R q) := by
  simpa only [one_mul] using fullVolumeModulus_scaled_subpower R reg hcell
    (A := 1) (D := 1) (by norm_num) (by norm_num)

/-- A reference clock selected with no degree k, grading parameters, or
future mesh as input. The extra budget is proved on the very same levels.
The original unscaled budget remains available through K.clock.errorBudget. -/
theorem universalReferenceClock_exists {q : ℕ} (hq : 1 ≤ q)
    (R : FixedRealization Ω) (reg : ∀ i, RegularCellExtension (R.mesh.T i) q)
    (hcell : ∀ α : ℝ, 0 < α → α < 1 →
      ∀ i, TopDerivativeHolder q α (R.mesh.T i).forward (R.mesh.T i).refCell)
    {a A D : ℝ} (ha : 0 < a) (hA : 1 ≤ A) (hD : 1 ≤ D) :
    ∃ K : UniversalReferenceClock R q, K.scaleUnit = a ∧
      ∀ m, A*(polynomialDyadicScale a (K.clock.level m))^(q-1)*
        fullVolumeModulus R q (D*polynomialDyadicScale a (K.clock.level m)) ≤
        (polynomialDyadicScale a m)^q := by
  have hω := fullVolumeModulus_subpower R reg hcell
  have hscaled := fullVolumeModulus_scaled_subpower R reg hcell
    (zero_lt_one.trans_le hA) (zero_lt_one.trans_le hD)
  obtain ⟨L⟩ := universalPolynomialClock_exists q hq _ hscaled a ha
  have hbudget (m : ℕ) :
      polynomialInterpolationError q (fullVolumeModulus R q)
        (polynomialDyadicScale a (L.level m)) ≤ (polynomialDyadicScale a m)^q := by
    let δ := polynomialDyadicScale a (L.level m)
    have hδ : 0 < δ := polynomialDyadicScale_pos ha _
    have hle : δ ≤ D*δ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hD hδ.le
    have hcomp : fullVolumeModulus R q δ ≤ A*fullVolumeModulus R q (D*δ) := by
      have h := hω.monotone hδ.le (hδ.le.trans hle) hle
      apply h.trans
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hA (fullVolumeModulus_nonnegative R q (D*δ))
    exact (mul_le_mul_of_nonneg_left hcomp (pow_nonneg hδ.le (q-1))).trans (L.errorBudget m)
  let clock : UniversalPolynomialClock q (fullVolumeModulus R q) a :=
    ⟨L.level,L.finer,L.excessMonotone,L.sublinear,hbudget⟩
  refine ⟨⟨a,ha,reg,hω,clock⟩,rfl,?_⟩
  intro m
  change A*(polynomialDyadicScale a (L.level m))^(q-1)*
    fullVolumeModulus R q (D*polynomialDyadicScale a (L.level m)) ≤ _
  rw [mul_assoc,mul_left_comm A]
  exact L.errorBudget m

end RitzPk.Completion.Public
