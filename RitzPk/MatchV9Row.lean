import RitzPk.MatchV9Grid
import RitzPk.BraidV9Lip
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace RitzPk.FitV9.Tube.Fold.Match
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter MeasureTheory
open Completion Completion.Geometry Completion.Public Completion.Geometry.Prism
open QualitativeFlow PersistentReference PersistentFixed FaithfulLift
open PolynomialHistory PolynomialHistory.NodalImage
open scoped Classical Topology NNReal ContDiff Distributions
variable {n k q s g : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {H : PersistentHistoryConstants (n+1) k} {A : Calibration H B}
  {err : ℝ → ℝ} {W : Levels q err s g}
  {K : ℝ≥0} {κ lo up : ℝ} {G : PolynomialGeometryConstants}
  {ell Λ ν : ℝ}

open PersistentFrozen Inputs
variable {v : ℕ} {V : Target Ω v}
open Twin (Probe)
structure SharedRow (V : Target Ω v) (q k : ℕ) (hd : 2 ≤ n+1)
    (C : StructuralConstants (n+1) B) (G : PolynomialGeometryConstants)
    (H : PersistentHistoryConstants (n+1) k) (ell Λ ν : ℝ) (r : ℕ) (b : ℝ) (K : ℝ≥0) where
  family : StrongFamily B k hd .nonnegative C ell Λ ν
  data : FitV8.Reading V.R q K G family
  exterior : ∀ j, EqOn (data.motion.globalHomeomorphism j) id (Metric.ball 0 b)ᶜ
  level : ℕ → ℕ
  chart : SeedGrid.Chart V.I
  high : ∀ j, n+1+5 ≤ level j
  address_eq : ∃ t : ℕ, ∀ j, level j = siblingLevel (retainedRow (fun _ => 0) r t) j
  patch : ℕ → TopologicalSpace.Opens (E (n+1))
  contained : ∀ j, (patch j : Set (E (n+1))) ⊆ Centered.hostAt chart (level j)
  probe : ∀ j, Probe family j (patch j)
  minimum : ∀ j, H.minimumPrefactor * retainedHistoryFloor (dyadic ∘ level)
    (dyadic ∘ level) H.rho j ≤ (family.stage j).minimum

  raw : ℕ → RawSubdivision V.R
  recorded : Centered.Recorded V.I k level level raw
  reference : ∀ j, (raw j).mesh = data.history.reference j
  stages : ∀ j, Stage (raw j).realization q K
  actual : ∀ j, HEq (data.motion.mesh j) (stages j).mesh
  same_map : ∀ j, data.motion.globalHomeomorphism j = (stages j).home
  factor : ∀ j, (stages j).home = V.P (V.roots.offset + level j)

def SharedRow.read {q k : ℕ} {hd : 2 ≤ n+1}
    {C : StructuralConstants (n+1) B} {G : PolynomialGeometryConstants}
    {H : PersistentHistoryConstants (n+1) k} {ell Λ ν : ℝ} {r : ℕ} {b : ℝ} {K : ℝ≥0}
    (Y : SharedRow V q k hd C G H ell Λ ν r b K) : Centered.ReadingAt V.I hd r where
  B := B
  includes := Y.data.motion.ambientContains
  k := k
  C := C
  ell := ell
  Λ := Λ
  ν := ν
  family := Y.family
  level := Y.level
  high := Y.high
  address_eq := Y.address_eq
  chart := Y.chart
  V := Y.patch
  contained := Y.contained
  probe := Y.probe

set_option maxHeartbeats 3900000 in
theorem shared_run [NeZero K] (hd : 2 ≤ n+1) (hq : 0 < q) (hΩ : Ω ≤ B)
    (hK : 0 < (K:ℝ)) (hκ : 0 < κ) (hcost : graphCost (n+1) K ≤ G.transport)
    (L : Scales V A K κ lo up) (X : SeedGrid.ReferenceRun V.R A W.m W.r)
    (hb : Bornology.IsBounded (B : Set (E (n+1))))
    (chart : SeedGrid.Chart V.I)
    (hanc : ∀ j, seedBody A (W.m j) (X.patch j).center ⊆ Centered.hostAt chart (W.m j))
    (high : ∀ j, n+1+5 ≤ W.m j) (recX : Centered.Recorded V.I k W.m W.r X.raw)
    (sz : Sizes V W X κ lo up) (Y : ∀ j, Stage (X.raw j).realization q K)
    {r : ℝ} (ho : ∀ j, EqOn (Y j).home id (ball 0 r)ᶜ)
    (factor : ∀ j, (Y j).home = V.P (V.roots.offset + W.m j))
    (fixed : ∀ j, EqOn (Y j).home id V.core)
    (hc : ∀ j, C1Controlled G B (K+1) (Y j))
    (S : Ready H (Calibration.base H) s g) (hg : 1 ≤ g)
    (hell : 0 < ell) (hΛ : 0 < Λ) (hν : 1 < ν) (paid : W.Paid (charge H Λ ν) ν H.rho) :
    ∀ (u t : ℕ), W.m = siblingLevel (retainedRow (fun _ => 0) u t) →
      ∃ D : SharedRow V q k hd A.structural G H ell Λ ν u r K, ∀ j,
        H.coarseLower * dyadic (D.level j) ≤ (D.family.stage j).maximum ∧
        (D.family.stage j).maximum ≤ H.coarseUpper * dyadic (D.level j) := by
  intro u t hrow
  let D := liftRun (W := W) hd hK hκ L X sz Y fixed (fun j => (hc j).inside)
  obtain ⟨P⟩ := Packets.exists_packets D hd
  let T := P.history hd
  have hf : Tendsto (fun j => (X.raw j).mesh.maxDiameter) atTop (𝓝 0) :=
    T.reference_fine hg
  let Q : LimitComparison T V.R ∅ G := {
    ambientContains := hΩ
    unchanged := fun j => (X.raw j).fixedRefinement
    dense := fun u ε he =>
      (Geometry.PersistentFixed.allLater_H01Approximation (by omega) V.R X.raw hκ sz.shape
        hf k H.degreePositive u ε he).exists
    lift := fun j => (Y j).lift.full k
    physicalCellImage := fun j => (Y j).lift.image_cell
    compatible := fun j => (Y j).conforms
    polynomial := fun j => (Y j).polynomial
    regularCell := fun j => (Y j).regular
    regularInverse := fun j => (Y j).inverse
    forwardNormBound := fun j u => ((Y j).lift.norm_bound k u).trans
      (mul_le_mul_of_nonneg_right hcost (norm_nonneg _))
    inverseNormBound := fun j u => ((Y j).lift.reverse.norm_bound k u).trans
      (mul_le_mul_of_nonneg_right hcost (norm_nonneg _))
    strongTransport := nodal_strong (k := k) (G := G) hd hq hΩ hκ hcost V.R X.raw
      sz.shape hf Y hc (T.fine_of_gap hg)
    supportOriginal := L.support.subset.trans V.I.support_inside
    supportFixed := fun j x hx => fixed j (V.support (L.support.subset hx))
    globalHomeomorphism := fun j => (Y j).home
    globalMap := fun _ => rfl
    domainImage := fun _ => rfl
    seamsClosed := isClosed_empty
    seamsFixed := by simp
    boundaryNodes := fun j => (Y j).boundary_nodes
    commonCharts := fun j => (hc j).charts
    normalized := fun j => (hc j).normalized
    b := fun _ => K+1
    lipschitz := fun j => (hc j).secant }
  let Z := Q.extras S hd hell hΛ hν paid
  let est : PolynomialStagewise.Estimates Z G :=
    ⟨rfl,rfl,rfl,rfl,fun j => (hc j).value,fun r hr _ j => (hc j).forward r hr,
      fun r hr hr' j => (hc j).inverse r hr hr'⟩
  have hm : StrictMono W.m := strictMono_nat_of_lt_succ (fun i =>
    lt_of_lt_of_le (Nat.lt_add_of_pos_right hg) (W.step i))
  let UΩ : SeparatedHosts Ω A.support (Packets.body D) := {
    compact := fun _ => seedBody_compact _ _ _
    inside := fun j => (D.patch j).body
    disjoint := fun i j hij =>
      (Centered.hostAt_disjoint chart chart (high i) (high j) (hm.injective.ne hij)).mono (hanc i) (hanc j)
    limitPoint := Centered.centerLimit chart
    limitInside := Centered.limit_inside _
    avoids := fun j h => Centered.limit_misses chart chart (high j) (hanc j h)
    locallyFinite := by
      intro x hx
      obtain ⟨U,hU,hxU,hf⟩ := Centered.hostAt_finite chart (fun _ => chart) W.m high hm.injective x hx
      refine ⟨U,hU,hxU,hf.subset ?_⟩
      rintro j ⟨y,hy,h⟩
      exact ⟨y,hy,hanc j h⟩ }
  let UB : SeparatedHosts B A.support (Packets.body D) :=
    { UΩ with limitInside := hΩ UΩ.limitInside }
  let hist := Q.lifted S hd hell hΛ hν paid
  let F := T.family S hd hell hΛ hν paid
  refine ⟨⟨T.family S hd hell hΛ hν paid,⟨Z,rfl,est.finish,hist,FitV8.limits Z hb hist,
    fun j => (Y j).lip,fun j => (Y j).invLip,?_,?_,T.grading hΛ hν paid,T.minimum_pos,
    T.growth hd,T.energy S,Packets.body D,UΩ,fun j => (P.here j).input_support.trans
      (Packets.inside D j),?_⟩,ho,W.m,chart,high,⟨t,congrFun hrow⟩,fun j => Twin.localOpen (D.patch j),
    fun j => (Packets.inside D j).trans (hanc j),?_,?_,X.raw,by simpa only [sz.equal] using recX,
    fun _ => rfl,Y,fun _ => HEq.rfl,fun _ => rfl,factor⟩,fun j => D.maximum j⟩
  · exact ⟨V.core,V.opened,L.support.subset.trans V.support,fun j _ hx => fixed j hx⟩
  · exact deformation_derivatives (by omega) hq hκ V.R X.raw sz.shape hf
      (fun j => (Y j).home) (fun j => (Y j).agrees)
  · intro hd3
    exact ⟨P.series hb S UB hd3,rfl,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,
      rfl,rfl,fixedFamilyBasicRates _ hd⟩

  · intro j
    exact Classical.choice (Twin.signed_probe (M := D.mesh j) F j (D.inner j) rfl
      (P.cert j) (P.here j) H.catalogue.reaction_pos ((P.paired j).trans (A.signal_eq j).symm)
      (fun hd3 _ => Twin.probe_energy (A := A) W S hd3 j (norm_nonneg _) (P.energy j)))
  · intro j
    have h := T.minimum j
    unfold Levels.floor at h
    rw [sz.equal] at h
    exact h

end RitzPk.FitV9.Tube.Fold.Match
end
