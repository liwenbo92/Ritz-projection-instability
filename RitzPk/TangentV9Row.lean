import RitzPk.UnionV9Gather
import RitzPk.FitV8COneNormal
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.NodalImage.Tangent
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentFixed FaithfulLift Set Metric MeasureTheory Filter
open scoped Classical NNReal Topology

open PersistentReference QualitativeFlow
open scoped Distributions
variable {n k q : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {P : BoundaryPresentation Ω 1}

variable {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
open Twin (Probe)
open Inputs
structure SharedRow (I : Grid.InitialReservoir R) (q k : ℕ) (hd : 2 ≤ n+1)
    (C : StructuralConstants (n+1) B) (G : PolynomialGeometryConstants)
    (H : PersistentHistoryConstants (n+1) k) (ell Λ ν : ℝ) (r : ℕ) where
  family : StrongFamily B k hd .nonnegative C ell Λ ν
  data : FitV8.Reading R q 2 G family
  level : ℕ → ℕ
  chart : SeedGrid.Chart I
  high : ∀ j, n+1+5 ≤ level j
  address_eq : ∃ t : ℕ, ∀ j, level j = siblingLevel (retainedRow (fun _ => 0) r t) j
  patch : ℕ → TopologicalSpace.Opens (E (n+1))
  contained : ∀ j, (patch j : Set (E (n+1))) ⊆ Centered.hostAt chart (level j)
  probe : ∀ j, Probe family j (patch j)
  minimum : ∀ j, H.minimumPrefactor * retainedHistoryFloor (dyadic ∘ level)
    (dyadic ∘ level) H.rho j ≤ (family.stage j).minimum

  raw : ℕ → RawSubdivision R
  recorded : Centered.Recorded I k level level raw
  follows : ∀ j, Follows I (level j) (raw j)
  reference : ∀ j, (raw j).mesh = data.history.reference j
  stages : ∀ j, Stage (raw j).realization q 2
  actual : ∀ j, HEq (data.motion.mesh j) (stages j).mesh
  same_map : ∀ j, data.motion.globalHomeomorphism j = (stages j).home
  empty : data.motion.originalSeams = ∅
  position : SmallPosition data.motion
  normals : SmallNormals data.motion
  maximum : ∀ j, H.coarseLower * dyadic (level j) ≤ (family.stage j).maximum ∧
        (family.stage j).maximum ≤ H.coarseUpper * dyadic (level j)

def SharedRow.read {q k : ℕ} {hd : 2 ≤ n+1}
    {C : StructuralConstants (n+1) B} {G : PolynomialGeometryConstants}
    {H : PersistentHistoryConstants (n+1) k} {ell Λ ν : ℝ} {r : ℕ}
    (Y : SharedRow I q k hd C G H ell Λ ν r) : Centered.ReadingAt I hd r where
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

set_option maxHeartbeats 5800000 in
theorem c1_placed (hd : 2 ≤ n+1) (hq : 1 ≤ q) (J : P.MixedJoins 1) (hempty : J.selected = ∅)
    (T : ReconstructedBoundaryReference P)
    (I : Grid.InitialReservoir T.realization) (hi : I.support ⊆ interior T.core)
    (ha : T.realization.mesh.WholeMapAffine (I.subdivision.parent I.cell))
    (hc : ∀ i, ∀ x ∈ (T.realization.mesh.T i).refCell,
      ContDiffAt ℝ 1 (T.realization.mesh.T i).forward x)
    (hΩ : Ω ≤ B) (hb : Bornology.IsBounded (B : Set (E (n+1)))) (hB : Buffer Ω B)
    (hk : 1 ≤ k) (seed : EnclosedSeed (n+1) k) {ell : ℝ} (hell : 0 < ell) :
    ∃ (G : PolynomialGeometryConstants) (C : StructuralConstants (n+1) B)
      (H : PersistentHistoryConstants (n+1) k), C.support = I.support ∧
      ∀ r : ℕ, ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
        Nonempty (SharedRow I q k hd C G H ell Λ ν r) := by
  obtain ⟨U⟩ := Centered.located_grid (q := q) T I ha hd hΩ hk seed (fun t => t^q)
    (Centered.local_grids (by omega) I)
  let H := U.H
  let A := U.A
  let κ := U.κ
  have hκ := U.shape_pos
  have hI : A.support ⊆ interior T.core := U.support.subset.trans hi
  obtain ⟨G,m₀,b,hcost,hb₀,lift⟩ :=
    uniform_c1_lift hd hq T.realization P.oneSided hc hB hκ
      (mul_pos (show (0:ℝ) < 2 by norm_num) H.coarseLower_pos) H.coarseUpper_pos
  obtain ⟨s,g,hs,S⟩ := ready_exists H (Calibration.base_nonneg H) (max (max U.first m₀) (n+1+5))
  refine ⟨G,A.structural,H,U.support,?_⟩
  intro r Λ ν hΛ hν
  obtain ⟨t,W,paid,he,haddr⟩ := Twin.anchor_levels (q := q) r
    (charge_pos (ν := ν) H hΛ) H.rho_pos H.rho_lt_one.le hν s g
  have hg' : 1 ≤ g := H.minimumClockGap_pos.trans_le S.separated
  obtain ⟨X,hsz,recX,hfol,_,hanc⟩ := U.place (by omega) S.separated W
  have high (j : ℕ) : n+1+5 ≤ W.m j := by have := W.ready.trans (W.m_mono (Nat.zero_le j)); omega
  have hready (j : ℕ) : m₀ ≤ W.m j := by have := W.ready.trans (W.m_mono (Nat.zero_le j)); omega
  choose Y hY using fun j => lift (W.m j) (hready j) (X.raw j)
    (hsz.shape j) (hsz.maximum j).1 (by
      linarith [(hsz.maximum j).2,mul_pos H.coarseUpper_pos (dyadic_pos (W.m j))])
  have hsub := hI.trans interior_subset
  let Z := makeRun (T := T) (W := W) hd hsub hκ X hsz Y (fun j => (hY j).inside)
  have fix (j : ℕ) (x : E (n+1)) (hx : x ∈ A.support) : (Y j).home x = x :=
    fixes_core T (X.raw j) (Y j) (hsub hx)
  obtain ⟨D⟩ := Packets.exists_packets Z hd
  let L := D.history hd
  let Q : C1Comparison L T.realization ∅ G := {
    ambientContains := hΩ
    bounded := hb
    raw := X.raw
    actual := fun _ => rfl
    κ := κ
    κ_pos := hκ
    referenceShape := hsz.shape
    K := 2
    cost := hcost
    chart := fun j => (Y j).lift
    compatible := fun j => (Y j).conforms
    polynomial := fun j => (Y j).polynomial
    regularCell := fun j => (Y j).regular
    regularInverse := fun j => (Y j).inverse
    supportOriginal := hsub.trans T.coreInside
    supportFixed := fix
    seamsClosed := isClosed_empty
    seamsFixed := by simp
    boundaryNodes := fun j => (Y j).boundary_nodes
    commonCharts := fun j => (hY j).charts
    normalized := fun j => (hY j).normalized
    b := fun j => b (W.m j)
    small := hb₀.comp (W.cofinal hg')
    displacement := fun j => (hY j).value
    lipschitz := fun j => (hY j).secant
    normals := by
      intro j
      obtain ⟨N,hN,hn⟩ := (Y j).matched hd J (b (W.m j)).coe_nonneg (hY j).secant
      refine ⟨N,hN,?_⟩
      intro x hx hy
      have hx' : x ∈ frontier (Ω : Set (E (n+1))) \ J.selected :=
        ⟨hx,by rw [hempty]; simp⟩
      obtain ⟨v,hv,hv'⟩ := hn x hx' hy
      exact ⟨J.normal x,v,J.normalValid x hx',hv,hv'⟩
    forwardDerivatives := fun j hj _ i => (hY i).forward j hj
    inverseDerivatives := fun j hj hj' i => (hY i).inverse j hj hj' }
  let A₀ := Q.comparison hd hg'
  let M := A₀.extras S hd hell hΛ hν paid
  let est : PolynomialStagewise.Estimates M G :=
    ⟨rfl,rfl,rfl,rfl,Q.displacement,Q.forwardDerivatives,Q.inverseDerivatives⟩
  let hist := A₀.lifted S hd hell hΛ hν paid
  have hm : StrictMono W.m := strictMono_nat_of_lt_succ (fun i =>
    lt_of_lt_of_le (Nat.lt_add_of_pos_right hg') (W.step i))
  let UΩ : SeparatedHosts Ω A.support (Packets.body Z) := {
    compact := fun _ => seedBody_compact _ _ _
    inside := fun j => (Z.patch j).body
    disjoint := fun i j hij =>
      (Centered.hostAt_disjoint U.chart U.chart (high i) (high j) (hm.injective.ne hij)).mono (hanc i) (hanc j)
    limitPoint := Centered.centerLimit U.chart
    limitInside := Centered.limit_inside _
    avoids := fun j h => Centered.limit_misses U.chart U.chart (high j) (hanc j h)
    locallyFinite := by
      intro x hx
      obtain ⟨U,hU,hxU,hf⟩ := Centered.hostAt_finite U.chart (fun _ => U.chart) W.m high hm.injective x hx
      refine ⟨U,hU,hxU,hf.subset ?_⟩
      rintro j ⟨y,hy,h⟩
      exact ⟨y,hy,hanc j h⟩ }
  let UB : SeparatedHosts B A.support (Packets.body Z) :=
    { UΩ with limitInside := hΩ UΩ.limitInside }
  have hf : Tendsto (fun j => (X.raw j).mesh.maxDiameter) atTop (𝓝 0) :=
    L.reference_fine hg'
  let F := L.family S hd hell hΛ hν paid
  refine ⟨⟨L.family S hd hell hΛ hν paid,⟨M,rfl,est.finish,hist,FitV8.limits M hb hist,
    fun j => (Y j).lip,fun j => (Y j).invLip,?_,?_,L.grading hΛ hν paid,L.minimum_pos,
    L.growth hd,L.energy S,Packets.body Z,UΩ,fun j => (D.here j).input_support.trans
      (Packets.inside Z j),?_⟩,W.m,U.chart,high,⟨t,congrFun haddr⟩,fun j => Twin.localOpen (Z.patch j),
      fun j => (Packets.inside Z j).trans (hanc j),?_,?_,X.raw,by simpa only [he] using recX,
      by simpa only [he] using hfol,fun _ => rfl,Y,fun _ => HEq.rfl,fun _ => rfl,rfl,?_,?_,Z.maximum⟩⟩
  · exact ⟨interior T.core,isOpen_interior,hI,
      fun j _ hx => fixes_core T (X.raw j) (Y j) (interior_subset hx)⟩
  · exact deformation_derivatives (by omega) hq hκ T.realization X.raw hsz.shape hf
      (fun j => (Y j).home) (fun j => (Y j).agrees)
  · intro hd3
    exact ⟨D.series hb S UB hd3,rfl,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,
      rfl,rfl,fixedFamilyBasicRates _ hd⟩
  · intro j
    exact Classical.choice (Twin.signed_probe (M := Z.mesh j) F j (Z.inner j) rfl
      (D.cert j) (D.here j) H.catalogue.reaction_pos ((D.paired j).trans (A.signal_eq j).symm)
      (fun hd3 _ => Twin.probe_energy (A := A) W S hd3 j (norm_nonneg _) (D.energy j)))
  · intro j
    have h := L.minimum j
    unfold Levels.floor at h
    rw [he] at h
    exact h
  · exact position_limit M T.realization.mesh.bounded Q.b Q.small
      (fun j => (Y j).small_position (hY j).secant) Q.lipschitz
  · exact normal_limit M J hempty Q.b Q.small G.comparison Q.displacement
      (fun j => (Y j).matched hd J (b (W.m j)).coe_nonneg (hY j).secant)

end RitzPk.Completion.Public.PolynomialHistory.NodalImage.Tangent
