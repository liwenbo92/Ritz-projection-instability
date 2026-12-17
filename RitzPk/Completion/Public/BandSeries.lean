import RitzPk.Completion.Public.MovingBandHosts
import RitzPk.Completion.Public.SuppliedLocalizedConstruction
import RitzPk.Completion.Geometry.SuppliedPlacedLocality

/-!
# The actual localized bank series on the moving physical bands

The row index encodes the degree predecessor and family label. Onset and
energy thresholds are combined before any grading request. Every term is
the very profile in the placement witness of the selected insertion.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.SuppliedLocalized
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzPk.Completion.Inputs Set Metric
open Geometry.SuppliedNormalized (PlacedLocality)
open scoped Classical ENNReal Distributions Topology

variable {d : ℕ} {O : TopologicalSpace.Opens (E d)}

structure BandBanks (O : TopologicalSpace.Opens (E d)) (hd : 2 ≤ d) where
  G : MovingBands O
  ambient : ℕ → TopologicalSpace.Opens (E d)
  B : ∀ a, SuppliedMappedFamily (ambient a)
  q : ℕ → ℕ
  P : ∀ a, ControlledPolynomialSupply O (B a) (q a)
  H : ∀ a, ShiftedSelection G (B a)
  bank : ∀ s : ℕ, InsertionBank (B (Nat.unpair s).2) (P (Nat.unpair s).2)
    (H (Nat.unpair s).2).toHostSelection ((Nat.unpair s).1+1) hd
  locality : ∀ s, (bank s).Locality

namespace BandBanks
variable {hd : 2 ≤ d} (F : BandBanks O hd)

def cost (s : ℕ) : ℝ :=
  Real.sqrt ((F.G.radius/10)^(d-2)) * (F.bank s).constants.energy

theorem base_nonneg (s : ℕ) : 0 ≤ (F.bank s).constants.normBase :=
  (zero_lt_one.trans (F.bank s).constants.normBase_gt_one).le

variable (ε : ℝ) (hε : 0 < ε)

def cut (s : ℕ) : ℕ :=
  max (F.bank s).onset
    (Nat.find (rowEnergyThreshold_exists (F.cost s) (F.bank s).constants.normBase
      ε (F.base_nonneg s) hε))

theorem row_ready (s t : ℕ) :
    (F.bank s).onset ≤ retainedRow (F.cut ε hε) s t ∧
    RowEnergyAdmissible (F.cost s) (F.bank s).constants.normBase ε
      (retainedRow (F.cut ε hε) s t) := by
  have h : F.cut ε hε s ≤ retainedRow (F.cut ε hε) s t :=
    le_trans (by omega) (retainedRow_ge_index (F.cut ε hε) s t)
  refine ⟨(le_max_left _ _).trans h,?_⟩
  exact Nat.find_spec (rowEnergyThreshold_exists (F.cost s) (F.bank s).constants.normBase
    ε (F.base_nonneg s) hε) _ ((le_max_right _ _).trans h)

def stageIndex (i : ℕ) : ℕ :=
  (F.H (bandLabel i)).shift + retainedLevel (F.cut ε hε) i

theorem ready (i : ℕ) :
    (F.bank (catalogueDegreeIndex i)).onset ≤ F.stageIndex ε hε i := by
  let r := (retainedAddress (F.cut ε hε) i).1
  let j := catalogueDepthIndex i
  have hr : (F.bank (catalogueDegreeIndex i)).onset ≤ r :=
    (F.row_ready ε hε (catalogueDegreeIndex i) (catalogueRowCopy i)).1
  have aux : ∀ u : ℕ, u < 2^(u+1) := by
    intro u
    induction u with
    | zero => norm_num
    | succ r ih =>
        rw [pow_succ]
        omega
  have hr' := aux r
  have ht : r ≤ siblingLevel r j := by
    have hprod : 2^(r+1) ≤ 2^(r+1)*(j+1) := by
      simpa only [mul_one] using Nat.mul_le_mul_left (2^(r+1)) (show 1 ≤ j+1 from Nat.succ_pos j)
    exact (hr'.le.trans hprod).trans (siblingLevel_bounds r j).1
  exact (hr.trans ht).trans (Nat.le_add_left _ _)

def active (i : ℕ) :=
  (F.bank (catalogueDegreeIndex i)).insert (F.stageIndex ε hε i)
    (F.ready ε hε i) (catalogueDepthIndex i + 1)

def host (i : ℕ) : TopologicalSpace.Opens (E d) :=
  ⟨interior (F.G.retainedCell F.H (F.cut ε hε) i),isOpen_interior⟩

def witness (i : ℕ) :
    PlacedLocality (F.active ε hε i).certificate (F.host ε hε i) :=
  F.locality (catalogueDegreeIndex i) (F.stageIndex ε hε i)
    (F.ready ε hε i) (catalogueDepthIndex i + 1)

def sources : OpenHostSources O :=
  F.G.openHostSources F.H (F.cut ε hε) (F.host ε hε) (fun _ => interior_subset)
    (fun i => (F.witness ε hε i).profile)
    (fun i => (F.witness ε hε i).profile_range)
    (fun i => (F.witness ε hε i).profile_peak)

def coefficient : ℕ → ℝ := levelCoefficient (retainedLevel (F.cut ε hε))

theorem gradient (i : ℕ) :
    H01_gradient O (H01_test O ((F.sources ε hε).source i)) =
      H01_gradient ((F.B (bandLabel i)).domain (F.stageIndex ε hε i))
        (H01_test _ (F.active ε hε i).certificate.input) :=
  Geometry.SuppliedNormalized.PlacedLocality.selected_source_gradient (G := F.sources ε hε) (j := i)
    (L := F.witness ε hε i) (hprofile := rfl)

theorem source_budget (hd3 : 3 ≤ d) (hsmall : ε ≤ 1) (i : ℕ) :
    ‖H01_gradient O (H01_test O ((F.sources ε hε).source i))‖ ≤
      catalogueNormBudget ε (retainedAddress (F.cut ε hε) i) := by
  rw [F.gradient ε hε i]
  let s := catalogueDegreeIndex i
  let C := (F.bank s).constants
  let m := retainedLevel (F.cut ε hε) i
  let a := bandLabel i
  let j := catalogueDepthIndex i
  have hc : 0 ≤ F.cost s := mul_nonneg (Real.sqrt_nonneg _) C.energy_pos.le
  apply row_norm_budget_of_squared_scaling d (retainedAddress (F.cut ε hε) i).1 j
    hd3 _ (F.cost s) C.normBase ε (norm_nonneg _) hc (F.base_nonneg s)
    hε.le hsmall (F.row_ready ε hε s (catalogueRowCopy i)).2
  have hr : 0 ≤ (F.G.radius/10)^(d-2) :=
    pow_nonneg (div_nonneg F.G.positive.le (by norm_num)) _
  have hh : hostSize (F.B a) (F.H a).toHostSelection (F.stageIndex ε hε i) ≤
      F.G.scale m :=
    (hostSize_bounds (F.B a) (F.H a).toHostSelection _).2.trans ((F.H a).maximum m)
  apply (F.active ε hε i).energy.trans
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (show 0 ≤ hostSize (F.B a) (F.H a).toHostSelection (F.stageIndex ε hε i)
      from diam_nonneg) hh (d-2)) (sq_nonneg _)).trans
  change ((F.G.radius/10)*dyadic m)^(d-2)*(C.energy*C.normBase^(j+1))^2 ≤
    (dyadic m)^(d-2)*(F.cost s*C.normBase^(j+1))^2
  unfold cost
  dsimp only [C]
  simp only [mul_pow,Real.sq_sqrt hr]
  exact le_of_eq (by ring)

def commonInput (hd3 : 3 ≤ d) (hsmall : ε ≤ 1) : CommonInput O ε :=
  commonInputOfBudgetedCatalogue (F.sources ε hε) hd
    (retainedAddress (F.cut ε hε)) (retainedAddress_injective _)
    ε ε hε.le hε.le (by linarith) (F.source_budget ε hε hd3 hsmall)

theorem energy (hd3 : 3 ≤ d) (hsmall : ε ≤ 1) :
    ‖H01_gradient O (F.commonInput ε hε hd3 hsmall).u‖ < ε ∧
    ‖H01_gradient O (F.commonInput ε hε hd3 hsmall).u‖^2 ≤ ε^2/9 := by
  have h : ‖H01_gradient O (F.commonInput ε hε hd3 hsmall).u‖ ≤ ε/3 :=
    (commonInputOfBudgetedCatalogue (F.sources ε hε) hd
      (retainedAddress (F.cut ε hε)) (retainedAddress_injective _)
      ε (ε/3) hε.le (by linarith) le_rfl (F.source_budget ε hε hd3 hsmall)).energy
  refine ⟨by linarith,?_⟩
  have hs := (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ ε/3 by linarith)).mpr h
  exact hs.trans_eq (by ring)

theorem support (hd3 : 3 ≤ d) (hsmall : ε ≤ 1) :
    tsupport (F.commonInput ε hε hd3 hsmall).value ⊆ F.G.common :=
  (F.sources ε hε).value_support (F.coefficient ε hε)

def output (hd3 : 3 ≤ d) (hsmall : ε ≤ 1) (i : ℕ) : ℝ≥0∞ :=
  physicalEssentialSup (F.ambient (bandLabel i))
    (((F.active ε hε i).replacement.mesh.pkStage (bandDegree i)).ambientRitz
      (F.ambient (bandLabel i)) ((F.B (bandLabel i)).inside (F.stageIndex ε hε i)) hd
      (H01_inclusion (F.P (bandLabel i)).originalInside (F.commonInput ε hε hd3 hsmall).u))

/-- Every actual insertion tests the one original-domain series, in
the ambient space of its own family label. -/
theorem selected_growth (hd3 : 3 ≤ d) (hsmall : ε ≤ 1) (i : ℕ) :
    let C := (F.bank (catalogueDegreeIndex i)).constants
    F.output ε hε hd3 hsmall i ≠ ⊤ ∧
    (F.coefficient ε hε i * (C.signal*C.gamma^(catalogueDepthIndex i+1)))/C.reaction ≤
      (F.output ε hε hd3 hsmall i).toReal := by
  exact Geometry.SuppliedNormalized.PlacedLocality.selected_growth_of_budget
    (G := F.sources ε hε) (j := i) (L := F.witness ε hε i) (hprofile := rfl)
    (hO := (F.P (bandLabel i)).originalInside)
    (hD := (F.B (bandLabel i)).inside (F.stageIndex ε hε i))
    hd (F.bank (catalogueDegreeIndex i)).constants.reaction_pos
    (F.coefficient ε hε)
    (fun l => catalogueNormBudget ε (retainedAddress (F.cut ε hε) l))
    (levelCoefficient_range _ (retainedLevel_positive (F.cut ε hε)))
    (enumeratedCatalogueBudget_summable ε _ (retainedAddress_injective (F.cut ε hε)))
    (F.source_budget ε hε hd3 hsmall)

end BandBanks

/-- The banks and the locality witnesses are obtained together from the
same construction. Each pair uses the old family and its moving selection. -/
def bandBanksOfSelections (hd : 2 ≤ d) (G : MovingBands O)
    (ambient : ℕ → TopologicalSpace.Opens (E d)) (B : ∀ a, SuppliedMappedFamily (ambient a))
    (q : ℕ → ℕ) (P : ∀ a, ControlledPolynomialSupply O (B a) (q a))
    (H : ∀ a, ShiftedSelection G (B a)) : BandBanks O hd := by
  let Q := fun s : ℕ => Classical.choice (localizedInsertionBankWithLocality_exists
    hd ((Nat.unpair s).1+1) (Nat.succ_pos _) (B (Nat.unpair s).2) (P (Nat.unpair s).2)
    (H (Nat.unpair s).2).toHostSelection)
  exact ⟨G,ambient,B,q,P,H,fun s => (Q s).1,fun s => (Q s).2⟩

end RitzPk.Completion.Public.SuppliedLocalized
