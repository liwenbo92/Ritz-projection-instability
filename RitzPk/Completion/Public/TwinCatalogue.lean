import RitzPk.Completion.Public.TwinRows
import RitzPk.Completion.Public.TwinThin
import RitzPk.Completion.Public.TwinCoefficient
import RitzPk.Completion.Public.TwinSeries

/-!
# One datum across all solution degrees and countably many grading requests

Row numbers encode degree and requested grading. The level controls
geometry. A different enumeration controls the coefficients, so that
the energy cost can be cut separately for each row.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Twin
open RitzMain.Analysis.Sobolev Geometry.PersistentReference
open SeedGrid Inputs Set Filter MeasureTheory
open scoped Classical Distributions Topology ENNReal

variable {n q : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R} {P : BoundaryPresentation Ω q}
  {hd : 2 ≤ n+1} {ell ε : ℝ} {seams : Set (E (n+1))}

/-- A set of original-domain profiles with a witness from an actual
physical family. Ambient domains and degrees can vary between rows. -/
structure Reading (I : Grid.InitialReservoir R) (hd : 2 ≤ n+1) (r : ℕ) where
  B : TopologicalSpace.Opens (E (n+1))
  includes : Ω ≤ B
  k : ℕ
  C : StructuralConstants (n+1) B
  (ell Λ ν : ℝ)
  family : StrongFamily B k hd .nonnegative C ell Λ ν
  chart : Chart I
  level : ℕ → ℕ
  high : ∀ j, n+1+5 ≤ level j
  address_eq : ∃ t : ℕ, ∀ j,
    level j = siblingLevel (retainedRow (fun _ => 0) r t) j
  V : ℕ → TopologicalSpace.Opens (E (n+1))
  contained : ∀ j, (V j : Set (E (n+1))) ⊆ hostAt chart (level j)
  probe : ∀ j, Probe family j (V j)

def Reading.Wins {r : ℕ} (D : Reading I hd r) (u : H01 Ω) : Prop :=
  ∃ K : ℕ, ∀ m : ℕ, K ≤ m → ThinSignal D.family (H01_inclusion D.includes u) m

def Row.read {k r : ℕ} {C : StructuralConstants (n+1) B}
    {G : PolynomialGeometryConstants} {H : PersistentHistoryConstants (n+1) k} {Λ ν : ℝ}
    (Y : Row I seams q k hd C G H ell Λ ν r) (hB : Ω ≤ B) : Reading I hd r where
  B := B
  includes := hB
  k := k
  C := C
  ell := ell
  Λ := Λ
  ν := ν
  family := Y.family
  chart := Y.chart
  level := Y.level
  high := Y.high
  address_eq := Y.address_eq
  V := Y.V
  contained := Y.contained
  probe := Y.probe

structure Collection (I : Grid.InitialReservoir R) (hd : 2 ≤ n+1) where
  row : ∀ r, Reading I hd r

namespace Collection
variable (L : Collection I hd)

def allowance (r : ℕ) := (L.row r).C

def skip (e : ℝ) (r : ℕ) := cut e (L.allowance r).sourceEnergy r

def time (e : ℝ) (i : ℕ) := (Nat.unpair i).2 + L.skip e (Nat.unpair i).1

def level (e : ℝ) (i : ℕ) := (L.row (Nat.unpair i).1).level (L.time e i)

theorem high (e : ℝ) (i : ℕ) : n+1+5 ≤ L.level e i :=
  (L.row (Nat.unpair i).1).high (L.time e i)

private theorem decode {r s t u i j : ℕ}
    (h : siblingLevel (retainedRow (fun _ => 0) r t) i =
      siblingLevel (retainedRow (fun _ => 0) s u) j) : r = s ∧ i = j := by
  have h1 : (retainedRow (fun _ => 0) r t,i) = (retainedRow (fun _ => 0) s u,j) :=
    siblingLevel_pair_injective h
  have h2 : (r,t) = (s,u) :=
    retainedRow_pair_injective (fun _ => 0) (congrArg Prod.fst h1)
  exact ⟨congrArg Prod.fst h2,congrArg Prod.snd h1⟩

theorem level_injective (e : ℝ) : Function.Injective (L.level e) := by
  intro i j he
  let r := (Nat.unpair i).1
  let s := (Nat.unpair j).1
  obtain ⟨t,h⟩ := (L.row r).address_eq
  obtain ⟨u,h'⟩ := (L.row s).address_eq
  change (L.row r).level (L.time e i) = (L.row s).level (L.time e j) at he
  have hr : r = s := (decode (((h _).symm.trans he).trans (h' _))).1
  rw [hr,h' (L.time e i),h' (L.time e j)] at he
  have htime := (decode he).2
  have hrow : (Nat.unpair i).1 = (Nat.unpair j).1 := hr
  unfold time at htime
  rw [hrow] at htime
  exact unpair_injective (Prod.ext hrow (by omega))

def V (e : ℝ) (i : ℕ) := (L.row (Nat.unpair i).1).V (L.time e i)

theorem contained (e : ℝ) (i : ℕ) :
    (L.V e i : Set (E (n+1))) ⊆ hostAt (L.row (Nat.unpair i).1).chart (L.level e i) :=
  (L.row (Nat.unpair i).1).contained (L.time e i)

theorem inner (e : ℝ) (i : ℕ) : (L.V e i : Set (E (n+1))) ⊆ I.support :=
  (L.contained e i).trans (hostAt_subset _ (L.high e i))

def entry (e : ℝ) (i : ℕ) :
    Probe (L.row (Nat.unpair i).1).family (L.time e i) (L.V e i) :=
  (L.row (Nat.unpair i).1).probe (L.time e i)

def sources (e : ℝ) : OpenHostSources Ω where
  host := L.V e
  inside i := (L.inner e i).trans I.support_inside
  disjoint := by
    intro i j hij
    exact (hostAt_disjoint _ _ (L.high e i) (L.high e j)
      (fun h => hij (L.level_injective e h))).mono (L.contained e i) (L.contained e j)
  profile i := (L.entry e i).profile
  range i := (L.entry e i).bounds
  peak i := (L.entry e i).peak
  locality := Ω
  localityBounded := R.mesh.bounded
  localityInside := le_rfl
  common := I.support
  commonCompact := I.support_compact
  commonInside := I.support_inside
  commonLocal := I.support_inside
  hostCommon := L.inner e
  accumulation := centerLimit (L.row 0).chart
  accumulationInside := limit_inside _
  atAccumulation := by
    intro i
    apply image_eq_zero_of_notMem_tsupport
    exact fun h => limit_misses (L.row 0).chart _ (L.high e i)
      (L.contained e i ((L.entry e i).profile.tsupport_subset h))
  locallyFiniteOff := by
    intro x hx
    obtain ⟨U,hU,hxU,hfin⟩ := hostAt_finite (L.row 0).chart
      (fun i => (L.row (Nat.unpair i).1).chart) (L.level e) (L.high e) (L.level_injective e) x hx
    refine ⟨U,hU,hxU,hfin.subset ?_⟩
    rintro i ⟨y,hy,hp⟩
    exact ⟨y,hy,L.contained e i ((L.entry e i).profile.tsupport_subset (subset_tsupport _ hp))⟩

variable {e : ℝ}

theorem energy (hd3 : 3 ≤ n+1) (he : 0 < e) (i : ℕ) :
    ‖H01_gradient Ω (H01_test Ω ((L.sources e).source i))‖ ≤
      catalogueNormBudget e (Nat.unpair i) := by
  rw [(L.sources e).source_inclusion,H01_inclusion_gradient]
  have ht : 1 ≤ L.time e i := (cut_pos e (L.allowance (Nat.unpair i).1).sourceEnergy
    (Nat.unpair i).1).trans (Nat.le_add_left _ _)
  exact ((L.entry e i).energy hd3 ht).trans
    (cut_bound he (L.allowance (Nat.unpair i).1).sourceEnergy (Nat.unpair i).1 (Nat.unpair i).2)

theorem summable (hd3 : 3 ≤ n+1) (he : 0 < e) :
    Summable (fun i => weight i • H01_test Ω ((L.sources e).source i)) := by
  apply (L.sources e).summable hd weight (fun i => catalogueNormBudget e (Nat.unpair i))
  · intro i
    rw [abs_of_nonneg (weight_pos i).le]
    exact (weight_spec.1 i).2
  · exact enumeratedCatalogueBudget_summable e _ unpair_injective
  · exact L.energy hd3 he

def datum (hd3 : 3 ≤ n+1) (he : 0 < e) : CommonInput Ω (e/3) :=
  commonInputOfBudgetedCatalogue (L.sources e) hd Nat.unpair unpair_injective
    e (e/3) he.le (by positivity) le_rfl (L.energy hd3 he)

theorem datum_support (hd3 : 3 ≤ n+1) (he : 0 < e) :
    tsupport (L.datum hd3 he).value ⊆ I.support :=
  (L.sources e).value_support weight

variable (hd3 : 3 ≤ n+1) (he : 0 < e)

/-- Extract the profile already used in the series, in the full
ambient space of the selected stage. -/
theorem output_index (i : ℕ) :
    let r := (Nat.unpair i).1
    let F := (L.row r).family
    let j := L.time e i
    weight i * ((L.allowance r).signal * (L.allowance r).growth ^ j) ≤
      (physicalEssentialSup (L.row r).B ((F.stage j).ambientOperator (L.row r).B (F.inner j) hd
        (H01_inclusion (L.row r).includes (L.datum hd3 he).u))).toReal :=
  series_lower (L.sources e) weight (L.summable hd3 he) (L.row (Nat.unpair i).1).includes i (L.entry e i) rfl

theorem output_row (r l : ℕ) :
    let F := (L.row r).family
    let j := l + L.skip e r
    weight (Nat.pair r l) * ((L.allowance r).signal * (L.allowance r).growth ^ j) ≤
      (physicalEssentialSup (L.row r).B ((F.stage j).ambientOperator (L.row r).B (F.inner j) hd
        (H01_inclusion (L.row r).includes (L.datum hd3 he).u))).toReal := by
  have h := L.output_index hd3 he (Nat.pair r l)
  unfold time at h
  have hx := Nat.unpair_pair r l
  generalize Nat.unpair (Nat.pair r l) = x at hx h
  subst x
  -- The two coordinates determine both the domain and the time of this row.
  exact h

theorem signal_tail (r : ℕ) :
    (L.row r).Wins (L.datum hd3 he).u := by
  let C := L.allowance r
  let c := L.skip e r
  obtain ⟨K,hK⟩ := weight_tail C.growth C.growth_gt_one r c
  refine ⟨K+c,?_⟩
  intro m hm J _
  let l := 2*J+(m-c)
  have hj : 2*J+m = l + c := by dsimp only [l]; omega
  let F := (L.row r).family
  let out (t : ℕ) := (physicalEssentialSup (L.row r).B
    ((F.stage t).ambientOperator (L.row r).B (F.inner t) hd
      (H01_inclusion (L.row r).includes (L.datum hd3 he).u))).toReal
  change C.signal * C.growth ^ J ≤ out (2*J+m)
  rw [hj]
  refine le_trans ?_ (L.output_row hd3 he r l)
  have hh : C.growth^J ≤ weight (Nat.pair r l) * C.growth^(l+c) :=
    hK (m-c) (by omega) J
  exact (mul_le_mul_of_nonneg_left hh C.signal_pos.le).trans
    (mul_left_comm C.signal (weight (Nat.pair r l)) (C.growth^(l+c))).le

end Collection

structure Table (I : Grid.InitialReservoir R) (seams : Set (E (n+1))) (q : ℕ)
    (hd : 2 ≤ n+1) (B : TopologicalSpace.Opens (E (n+1))) (ell : ℝ) where
  includes : Ω ≤ B
  C : ℕ → StructuralConstants (n+1) B
  G : ℕ → PolynomialGeometryConstants
  H : ∀ s : ℕ, PersistentHistoryConstants (n+1) (s+1)
  support : ∀ s, (C s).support = I.support
  row : ∀ r : ℕ, Row I seams q ((Nat.unpair r).1+1) hd
    (C (Nat.unpair r).1) (G (Nat.unpair r).1) (H (Nat.unpair r).1) ell
    (demand (Nat.unpair r).2) (slope (Nat.unpair r).2) r

theorem table_exists (hd : 2 ≤ n+1) (hq : 1 ≤ q) (J : P.MixedJoins q)
    (Y : ProjectedCatalogue hd P) (hP : P.HolderBelowOne)
    (hΩ : Ω ≤ B) (hb : Bornology.IsBounded (B : Set (E (n+1))))
    (hB : NodalImage.Buffer Ω B) (hell : 0 < ell) :
    Nonempty (Table Y.I J.selected q hd B ell) := by
  choose C G H hC chooseRow using fun s : ℕ =>
    rows_exists (k := s+1) hd hq J Y hP hΩ hb hB (by omega) hell
  refine ⟨⟨hΩ,C,G,H,hC,?_⟩⟩
  intro r
  exact Classical.choice (chooseRow (Nat.unpair r).1 r _ _
    (demand_pos (Nat.unpair r).2) (slope_gt_one (Nat.unpair r).2))

namespace Table
variable (L : Table I seams q hd B ell)

def collect : Collection I hd := ⟨fun r => (L.row r).read L.includes⟩

def datum (hd3 : 3 ≤ n+1) {e : ℝ} (he : 0 < e) : CommonInput Ω (e/3) :=
  L.collect.datum hd3 he

theorem datum_support (hd3 : 3 ≤ n+1) {e : ℝ} (he : 0 < e) :
    tsupport (L.datum hd3 he).value ⊆ I.support :=
  L.collect.datum_support hd3 he

theorem signal_tail (hd3 : 3 ≤ n+1) {e : ℝ} (he : 0 < e) (hB : Ω ≤ B) (r : ℕ) :
    ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
      ThinSignal (L.row r).family (H01_inclusion hB (L.datum hd3 he).u) m :=
  L.collect.signal_tail hd3 he r

end Table
end RitzPk.Completion.Public.PolynomialHistory.Twin
