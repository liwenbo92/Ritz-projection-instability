import RitzPk.UnionV9Supply
import RitzPk.UnionV9Gather
import RitzPk.TotalV9Plan
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Twin.Scheduled
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentReference PersistentFrozen PersistentFixed
open Inputs SeedGrid FaithfulLift NodalImage Set Filter MeasureTheory Metric
open scoped Classical Topology NNReal Distributions

variable {n q k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R} {P : BoundaryPresentation Ω q}
  {hd : 2 ≤ n+1} {ell Λ ν : ℝ}

structure Row (I : Grid.InitialReservoir R) (seams : Set (E (n+1))) (q k : ℕ)
    (hd : 2 ≤ n+1) (C : StructuralConstants (n+1) B) (G : PolynomialGeometryConstants)
    (H : PersistentHistoryConstants (n+1) k) (ell Λ ν : ℝ) (r : ℕ) where
  family : StrongFamily B k hd .nonnegative C ell Λ ν
  motion : MovingPolynomialExtras Ω B q k hd C ell Λ ν family
  original : motion.original = R
  selected : motion.originalSeams = seams
  sharp : SharpPolynomialRates motion G
  history : MovingReferenceHistory motion
  chart : Chart I
  level : ℕ → ℕ
  persistent : PersistentPolynomialExtras motion H
  coarse : persistent.coarseLevel = level
  sameReference : history.reference = persistent.reference
  firstGap : H.minimumClockGap ≤ level 0
  strictPower : ∃ p : ℝ, 1 < p ∧ p < ν ∧ persistent.boundaryLevel = shifted p 0 ∘ level
  birth : ∀ j, persistent.boundaryScale j ≤ persistent.coarseScale j * H.rho^(j+1)
  high : ∀ j, n+1+5 ≤ level j
  address_eq : ∃ t : ℕ, ∀ j,
    level j = siblingLevel (retainedRow (fun _ => 0) r t) j
  V : ℕ → TopologicalSpace.Opens (E (n+1))
  contained : ∀ j, (V j : Set (E (n+1))) ⊆ Centered.hostAt chart (level j)
  probe : ∀ j, Probe family j (V j)

  raw : ℕ → RawSubdivision R
  recorded : Centered.Recorded I k persistent.coarseLevel persistent.boundaryLevel raw
  follows : ∀ j, QualitativeFlow.Follows I (persistent.boundaryLevel j) (raw j)
  raw_reference : ∀ j, (raw j).mesh = persistent.reference j
  stages : ∀ j, NodalImage.Stage (raw j).realization q
  actual : ∀ j, HEq (motion.mesh j) (stages j).mesh
  same_map : ∀ j, motion.globalHomeomorphism j = (stages j).home

def LocalRow {C : StructuralConstants (n+1) B} {G : PolynomialGeometryConstants}
    {H : PersistentHistoryConstants (n+1) k} {S : Set (E (n+1))} {r : ℕ}
    (D : Row I S q k hd C G H ell Λ ν r) (U : Set (E (n+1))) : Prop :=
  (∀ j, EqOn (D.motion.globalHomeomorphism j) id U) ∧
  (∀ j, tsupport (D.family.source j : E (n+1) → ℝ) ⊆ (D.V j : Set (E (n+1)))) ∧
  ∀ j x, D.family.source j x = (D.probe j).profile x

variable {seams : Set (E (n+1))}

def Row.read {k r : ℕ} {C : StructuralConstants (n+1) B}
    {G : PolynomialGeometryConstants} {H : PersistentHistoryConstants (n+1) k} {Λ ν : ℝ}
    (Y : Row I seams q k hd C G H ell Λ ν r) (hB : Ω ≤ B) : Centered.ReadingAt I hd r where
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

namespace Table
variable (L : Table I seams q hd B ell)

def collect : Centered.Gather I hd := ⟨fun r => (L.row r).read L.includes⟩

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

set_option maxHeartbeats 3400000 in
/-- Keep the chosen raw run, its translated packet and its actual lift
together. This strengthens the existential forgetting step of FineGrid. -/
theorem indexed_rows_from_lifts {T : ReconstructedBoundaryReference P}
    {I : Grid.InitialReservoir T.realization} (J : P.MixedJoins q)
    (hI : I.support ⊆ T.core) (hΩ : Ω ≤ B) (hb : Bornology.IsBounded (B : Set (E (n+1))))
    {ω : ℝ → ℝ} (hq : 1 ≤ q) (hω : SubpowerModulus ω)
    (U : Centered.LocatedGrid T I B k q (polynomialInterpolationError q ω))
    (G : PolynomialGeometryConstants) (m₀ : ℕ) (cost : graphCost (n+1) 2 ≤ G.transport)
    (lift : ∀ m l : ℕ, m₀ ≤ m → m ≤ l →
      polynomialInterpolationError q ω (dyadic l) ≤ (dyadic m)^q →
      ∀ S : RawSubdivision T.realization, RefShape S.mesh U.κ →
        2 * U.H.coarseLower * dyadic m ≤ S.mesh.maxDiameter →
        FineCurved S.mesh U.up (dyadic l) →
          ∃ Y : NodalImage.Stage S.realization q, Controlled J G B Y)
    (hd : 2 ≤ n+1) (hell : 0 < ell) (hΛ : 0 < Λ) (hν : 1 < ν) (r : ℕ) :
    ∃ D : Row I J.selected q k hd U.A.structural G U.H ell Λ ν r, D.persistent.scaleUnit = 1 ∧ LocalRow D T.core := by
  obtain ⟨K⟩ := universalPolynomialClock_exists q hq ω hω 1 zero_lt_one
  obtain ⟨s,g,hs,S⟩ := ready_exists U.H (Calibration.base_nonneg U.H)
    (max (max U.first m₀) (n+1+5))
  have hs0 : max U.first m₀ ≤ s := (le_max_left _ _).trans hs
  have hs1 : n+1+5 ≤ s := (le_max_right _ _).trans hs
  obtain ⟨t,D,hpay⟩ := direct_power_levels r K hω
    (charge_pos (ν := ν) U.H hΛ) U.H.rho_pos hν s g
  let W := D.W
  have hpaid := paid_row D hpay
  have hr (j : ℕ) : s ≤ W.m j := W.ready.trans (W.m_mono (Nat.zero_le j))
  obtain ⟨X,sz,recX,hfol,hfine,hhost⟩ := U.place ((le_max_left _ _).trans hs0) S.separated W
  choose Y hY using fun j => lift (W.m j) (W.r j)
    (((le_max_right _ _).trans hs0).trans (hr j)) (W.before j) (W.interpolation j)
    (X.raw j) (sz.shape j) (sz.maximum j).1 (hfine j)
  have hu := U.support.subset.trans hI
  let Z := makeRun (T := T) (W := W) hd hu U.shape_pos X sz Y (fun j => (hY j).inside)
  obtain ⟨Q,hQ⟩ := comparison_on_run (G := G) (J := J) (T := T) (W := W)
    hd hΩ hb hu U.shape_pos cost X sz Y hY
  let A := Q.comparison hd hq (U.H.minimumClockGap_pos.trans_le S.separated)
  obtain ⟨L⟩ := Packets.exists_packets Z hd
  let F := (L.history hd).family S hd hell hΛ hν hpaid
  let V (j) := localOpen (Z.patch j)
  choose probe hp using fun j =>
    local_probe (M := Z.mesh j) F j (Z.inner j) rfl (L.cert j) (L.here j)
      U.H.catalogue.reaction_pos ((L.paired j).trans (U.A.signal_eq j).symm)
      (fun hd3 _ => probe_energy (A := U.A) W S hd3 j (norm_nonneg _) (L.energy j))
  refine ⟨{
    family := (L.history hd).family S hd hell hΛ hν hpaid
    motion := (L.comparison A).extras S hd hell hΛ hν hpaid
    original := rfl
    selected := rfl
    sharp := (L.comparison A).rates S hd hell hΛ hν hpaid
    history := (L.comparison A).lifted S hd hell hΛ hν hpaid
    chart := U.chart
    level := W.m
    persistent := (L.comparison A).persistent S hd hell hΛ hν hpaid
    coarse := rfl
    sameReference := rfl
    firstGap := S.separated.trans D.firstGap
    strictPower := D.strictPower
    birth := D.strongBirth
    high := fun j => hs1.trans (hr j)
    address_eq := ?_
    V := fun j => localOpen (Z.patch j)
    contained := ?_
    probe := probe
    raw := X.raw
    recorded := recX
    follows := hfol
    raw_reference := fun _ => rfl
    stages := Y
    actual := fun _ => HEq.rfl
    same_map := hQ },rfl,?_,fun j => (L.here j).input_support,?_⟩
  · exact ⟨t,D.exactLevel⟩
  · intro j x hx
    apply hhost j
    exact Set.image_mono subset_closure hx
  · intro j x hx
    change (Q.chart j).home x = x
    rw [hQ j]
    exact fixes_core T (X.raw j) (Y j) hx
  · intro j x
    change (L.cert j).input x = (probe j).profile x
    rw [hp j,L.profile]

set_option maxHeartbeats 3400000 in
theorem indexed_volume_rows (hd : 2 ≤ n+1) (hq : 1 ≤ q) (J : P.MixedJoins q)
    {T : ReconstructedBoundaryReference P} {I : Grid.InitialReservoir T.realization}
    (hI : I.support ⊆ T.core) (reg : ∀ i, RegularCellExtension (T.realization.mesh.T i) q)
    (hs : SubpowerModulus (dilated T.realization q 1))
    (hΩ : Ω ≤ B) (hb : Bornology.IsBounded (B : Set (E (n+1)))) (hB : Buffer Ω B)
    (grid : Centered.LocatedGrid T I B k q (polynomialInterpolationError q (dilated T.realization q 1)))
    (hell : 0 < ell) :
    ∃ G : PolynomialGeometryConstants, ∀ r : ℕ, ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ D : Row I J.selected q k hd grid.A.structural G grid.H ell Λ ν r, D.persistent.scaleUnit = 1 ∧ LocalRow D T.core := by
  let D : ℝ := 1
  have hD : 1 ≤ D := le_rfl
  let err := polynomialInterpolationError q (dilated T.realization q D)
  have hnn (h : ℝ) (hh : 0 < h) : 0 ≤ err h :=
    mul_nonneg (pow_nonneg hh.le _) (fullVolumeModulus_nonnegative T.realization q (D*h))
  have ht : Tendsto err (𝓝[>] 0) (𝓝 0) :=
    (VolumeOscillation.error_tends_zero T.realization reg D).mono_left nhdsWithin_le_nhds
  have hlo := mul_pos (show (0 : ℝ) < 2 by norm_num) grid.H.coarseLower_pos
  obtain ⟨G,m₀,cost,lift⟩ := uniform_budget (T := T) hd hq J err hnn ht
    (fun _ hC => volume_normal_rate hd hq J T reg hD hC)
    (fun S h => FineCurved S.mesh grid.up h) hB grid.shape_pos hlo (by
      intro L hL
      obtain ⟨A,F,I,hA,hF,hI,hjet⟩ :=
        modulus_chart (by omega) hq T.realization reg hD grid.shape_pos grid.upper_pos hL
      obtain ⟨C,hC,hglue⟩ := glue_errors_mod T hq A hA
      refine ⟨C,F,I,hC,hF,hI,?_⟩
      filter_upwards [hjet,self_mem_nhdsWithin] with h he hh
      intro S hs hsize
      have hh' : 0 < h := hh
      obtain ⟨hc,hj⟩ := he S hs hsize
      exact ⟨hglue S h (err h) hh'.le (hnn h hh') hc,hj⟩)
  refine ⟨G,?_⟩
  intro r Λ ν hΛ hν
  exact indexed_rows_from_lifts J hI hΩ hb hq hs grid G m₀ cost lift hd hell hΛ hν r

set_option maxHeartbeats 3600000 in
/-- The entire family of requests uses the same structural and chart
constants for this degree and the same reservoir as every other degree. -/
theorem indexed_rows_exists (hd : 2 ≤ n+1) (hq : 1 ≤ q) (J : P.MixedJoins q)
    (Y : ProjectedCatalogue hd P) (hP : P.HolderBelowOne)
    (hΩ : Ω ≤ B) (hb : Bornology.IsBounded (B : Set (E (n+1)))) (hB : Buffer Ω B)
    (hk : 1 ≤ k) (hell : 0 < ell) :
    ∃ C : StructuralConstants (n+1) B, ∃ G : PolynomialGeometryConstants,
    ∃ H : PersistentHistoryConstants (n+1) k, C.support = Y.I.support ∧ ∀ r : ℕ, ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
        ∃ D : Row Y.I J.selected q k hd C G H ell Λ ν r, D.persistent.scaleUnit = 1 ∧ LocalRow D Y.T.core := by
  let T := Y.T
  let D : ℝ := 1
  have hD : 1 ≤ D := le_rfl
  have reg := Y.regular
  have hs : SubpowerModulus (dilated T.realization q D) := by
    have he : dilated T.realization q D = fullVolumeModulus Y.T.realization q := by
      funext t
      simp only [dilated,D,one_mul,T]
    rw [he]
    exact Y.subpower hP
  obtain ⟨seed⟩ := enclosedSeedExists (n+1) k hd hk
  obtain ⟨grid⟩ := Centered.located_grid (q := q) T Y.I Y.affine hd hΩ hk seed
    (polynomialInterpolationError q (dilated T.realization q D)) (Centered.local_grids (by omega) Y.I)
  obtain ⟨G,hG⟩ := indexed_volume_rows hd hq J Y.inside reg hs hΩ hb hB grid hell
  exact ⟨grid.A.structural,G,grid.H,grid.support,hG⟩

theorem indexed_table_exists (hd : 2 ≤ n+1) (hq : 1 ≤ q) (J : P.MixedJoins q)
    (Y : ProjectedCatalogue hd P) (hP : P.HolderBelowOne)
    (hΩ : Ω ≤ B) (hb : Bornology.IsBounded (B : Set (E (n+1))))
    (hB : NodalImage.Buffer Ω B) (hell : 0 < ell) :
    ∃ L : Table Y.I J.selected q hd B ell, ∀ r, (L.row r).persistent.scaleUnit = 1 ∧ LocalRow (L.row r) Y.T.core := by
  choose C G H hC chooseRow using fun s : ℕ =>
    indexed_rows_exists (k := s+1) hd hq J Y hP hΩ hb hB (by omega) hell
  choose row hrow using fun r => chooseRow (Nat.unpair r).1 r _ _
    (demand_pos (Nat.unpair r).2) (slope_gt_one (Nat.unpair r).2)
  exact ⟨⟨hΩ,C,G,H,hC,row⟩,hrow⟩

end RitzPk.Completion.Public.PolynomialHistory.Twin.Scheduled
