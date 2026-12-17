import RitzPk.Completion.Public.PolynomialTwoClocks
import RitzPk.Completion.Public.PolynomialVolumeConstruction
import RitzPk.Completion.Public.PolynomialProjectedCatalogue
import RitzPk.Completion.Public.TwinHosts
import RitzPk.Completion.Public.TwinProbeRun
import RitzPk.Completion.Public.TwinDirectClock

/-!
# Construct moving rows before choosing a common datum

A row is reserved for each pair of a solution degree and a grading
request from a countable cofinal list. The dyadic addresses use the
old two-adic progression, now as a way to keep different *histories*
apart. A birth in the full history still uses depth j+1.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Twin
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentReference PersistentFrozen PersistentFixed
open Inputs SeedGrid FaithfulLift NodalImage Set Filter MeasureTheory Metric
open scoped Classical Topology NNReal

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
  contained : ∀ j, (V j : Set (E (n+1))) ⊆ hostAt chart (level j)
  probe : ∀ j, Probe family j (V j)

/-- Every birth pays the exterior cost at its own insertion depth. -/
theorem paid_row {q s g u : ℕ} {ω : ℝ → ℝ} {ρ A : ℝ}
    (L : DirectLevels q ω s g u ρ ν)
    (hp : ∀ j, A * dyadic (L.W.m j)^ν ≤ dyadic (L.W.r j)) :
    L.W.Paid A ν ρ := by
  intro j
  unfold Levels.floor
  rw [retainedHistoryFloor_eq_boundary (dyadic ∘ L.W.r) (dyadic ∘ L.W.m) ρ
    (fun i => dyadic_pos (L.W.r i)) L.strongBirth j]
  exact hp j

set_option maxHeartbeats 3400000 in
/-- Keep the chosen raw run, its translated packet and its actual lift
together. This strengthens the existential forgetting step of FineGrid. -/
theorem rows_from_lifts {T : ReconstructedBoundaryReference P}
    {I : Grid.InitialReservoir T.realization} (J : P.MixedJoins q)
    (hI : I.support ⊆ T.core) (hΩ : Ω ≤ B) (hb : Bornology.IsBounded (B : Set (E (n+1))))
    {ω : ℝ → ℝ} (hq : 1 ≤ q) (hω : SubpowerModulus ω)
    (U : LocatedGrid T I B k q (polynomialInterpolationError q ω))
    (G : PolynomialGeometryConstants) (m₀ : ℕ) (cost : graphCost (n+1) 2 ≤ G.transport)
    (lift : ∀ m l : ℕ, m₀ ≤ m → m ≤ l →
      polynomialInterpolationError q ω (dyadic l) ≤ (dyadic m)^q →
      ∀ S : RawSubdivision T.realization, RefShape S.mesh U.κ →
        2 * U.H.coarseLower * dyadic m ≤ S.mesh.maxDiameter →
        FineCurved S.mesh U.up (dyadic l) →
          ∃ Y : NodalImage.Stage S.realization q, Controlled J G B Y)
    (hd : 2 ≤ n+1) (hell : 0 < ell) (hΛ : 0 < Λ) (hν : 1 < ν) (r : ℕ) :
    Nonempty (Row I J.selected q k hd U.A.structural G U.H ell Λ ν r) := by
  obtain ⟨K⟩ := universalPolynomialClock_exists q hq ω hω 1 zero_lt_one
  obtain ⟨s,g,hs,S⟩ := ready_exists U.H (Calibration.base_nonneg U.H)
    (max (max U.first m₀) (n+1+5))
  have hs0 : max U.first m₀ ≤ s := (le_max_left _ _).trans hs
  have hs1 : n+1+5 ≤ s := (le_max_right _ _).trans hs
  obtain ⟨t,L,hpay⟩ := direct_power_levels r K hω
    (charge_pos (ν := ν) U.H hΛ) U.H.rho_pos hν s g
  let W := L.W
  have hpaid := paid_row L hpay
  have hr (j : ℕ) : s ≤ W.m j := W.ready.trans (W.m_mono (Nat.zero_le j))
  obtain ⟨X,sz,hfine,hhost⟩ := U.place ((le_max_left _ _).trans hs0) S.separated W
  choose Y hY using fun j => lift (W.m j) (W.r j)
    (((le_max_right _ _).trans hs0).trans (hr j)) (W.before j) (W.interpolation j)
    (X.raw j) (sz.shape j) (sz.maximum j).1 (hfine j)
  have hu := U.support.subset.trans hI
  let Z := makeRun (T := T) (W := W) hd hu U.shape_pos X sz Y (fun j => (hY j).inside)
  obtain ⟨Q,_⟩ := comparison_on_run (G := G) (J := J) (T := T) (W := W)
    hd hΩ hb hu U.shape_pos cost X sz Y hY
  let A := Q.comparison hd hq (U.H.minimumClockGap_pos.trans_le S.separated)
  refine ⟨{
    family := (Z.history hd).family S hd hell hΛ hν hpaid
    motion := A.extras S hd hell hΛ hν hpaid
    original := rfl
    selected := rfl
    sharp := A.rates S hd hell hΛ hν hpaid
    history := A.lifted S hd hell hΛ hν hpaid
    chart := U.chart
    level := W.m
    persistent := A.persistent S hd hell hΛ hν hpaid
    coarse := rfl
    sameReference := rfl
    firstGap := S.separated.trans L.firstGap
    strictPower := L.strictPower
    birth := L.strongBirth
    high := fun j => hs1.trans (hr j)
    address_eq := ?_
    V := fun j => localOpen (Z.patch j)
    contained := ?_
    probe := fun j => Classical.choice (probe_at Z S hd hell hΛ hν hpaid j) }⟩
  · exact ⟨t,L.exactLevel⟩
  · intro j
    intro x hx
    apply hhost j
    exact Set.image_mono subset_closure hx

/-- Use one calibration for a fixed smooth reference even if degree
and interpolation test change. No interpolation estimate is transferred.
Only the raw reference run and its geometric bounds are reused. -/
def LocatedGrid.retarget {p : ℕ} {P₀ : BoundaryPresentation Ω p}
    {T₀ : ReconstructedBoundaryReference P₀}
    {I : Grid.InitialReservoir T₀.realization}
    (U : LocatedGrid T₀ I B k 1 (fun _ => 0))
    (T : ReconstructedBoundaryReference P) (h : T₀.realization = T.realization)
    (err : ℝ → ℝ) :
    LocatedGrid T (h ▸ I) B k q err := by
  cases T₀ with
  | mk R htrace core hc hi hin ha =>
    change R = T.realization at h
    subst R
    refine {
      H := U.H, A := U.A, support := U.support, chart := U.chart,
      κ := U.κ, up := U.up, shape_pos := U.shape_pos, upper_pos := U.upper_pos,
      first := U.first, place := ?_ }
    intro s g hs hg W
    let W₀ : Levels 1 (fun _ => 0) s g := {
      m := W.m, r := W.r, ready := W.ready, before := W.before, step := W.step,
      dominates := W.dominates, linear := W.linear
      interpolation := fun j => by rw [pow_one]; exact (dyadic_pos _).le }
    obtain ⟨X,sz,hf,hl⟩ := U.place hs hg W₀
    exact ⟨X,⟨sz.lift,sz.distortion,sz.shape,sz.maximum,sz.boundary⟩,hf,hl⟩

set_option maxHeartbeats 3400000 in
theorem volume_rows (hd : 2 ≤ n+1) (hq : 1 ≤ q) (J : P.MixedJoins q)
    {T : ReconstructedBoundaryReference P} {I : Grid.InitialReservoir T.realization}
    (hI : I.support ⊆ T.core) (reg : ∀ i, RegularCellExtension (T.realization.mesh.T i) q)
    (hs : SubpowerModulus (dilated T.realization q 1))
    (hΩ : Ω ≤ B) (hb : Bornology.IsBounded (B : Set (E (n+1)))) (hB : Buffer Ω B)
    (grid : LocatedGrid T I B k q (polynomialInterpolationError q (dilated T.realization q 1)))
    (hell : 0 < ell) :
    ∃ G : PolynomialGeometryConstants, ∀ r : ℕ, ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      Nonempty (Row I J.selected q k hd grid.A.structural G grid.H ell Λ ν r) := by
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
  exact rows_from_lifts J hI hΩ hb hq hs grid G m₀ cost lift hd hell hΛ hν r

set_option maxHeartbeats 3600000 in
/-- The entire family of requests uses the same structural and chart
constants for this degree and the same reservoir as every other degree. -/
theorem rows_exists (hd : 2 ≤ n+1) (hq : 1 ≤ q) (J : P.MixedJoins q)
    (Y : ProjectedCatalogue hd P) (hP : P.HolderBelowOne)
    (hΩ : Ω ≤ B) (hb : Bornology.IsBounded (B : Set (E (n+1)))) (hB : Buffer Ω B)
    (hk : 1 ≤ k) (hell : 0 < ell) :
    ∃ C : StructuralConstants (n+1) B, ∃ G : PolynomialGeometryConstants,
    ∃ H : PersistentHistoryConstants (n+1) k, C.support = Y.I.support ∧ ∀ r : ℕ, ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
        Nonempty (Row Y.I J.selected q k hd C G H ell Λ ν r) := by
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
  obtain ⟨grid⟩ := located_grid (q := q) T Y.I Y.affine hd hΩ hk seed
    (polynomialInterpolationError q (dilated T.realization q D)) (local_grids (by omega) Y.I)
  obtain ⟨G,hG⟩ := volume_rows hd hq J Y.inside reg hs hΩ hb hB grid hell
  exact ⟨grid.A.structural,G,grid.H,grid.support,hG⟩

end RitzPk.Completion.Public.PolynomialHistory.Twin
