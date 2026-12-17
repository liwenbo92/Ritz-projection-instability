import RitzPk.UnionV9Rated
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.SuppliedNormalized
open RitzPk.Completion.Geometry.PersistentCommonInput
open PersistentReference PersistentFixed SeedGrid Set MeasureTheory Filter
open scoped Classical ENNReal Distributions Topology

variable {n q k s g : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {H : PersistentHistoryConstants (n+1) k} {A : Calibration H B}
  {err : ℝ → ℝ} {W : Levels q err s g}
  {hd : 2 ≤ n+1} {ell Λ ν : ℝ}
  {R : FixedRealization Ω} {seams : Set (E (n+1))} {G : PolynomialGeometryConstants}

open FaithfulLift NodalImage Twin
variable {p : ℕ} {P : BoundaryPresentation Ω p}

def PathG1 {C : StructuralConstants (n+1) B} {F : StrongFamily B k hd .nonnegative C ell Λ ν}
    (Z : MovingPolynomialExtras Ω B q k hd C ell Λ ν F)
    (D : PersistentPolynomialExtras Z H) (R : FixedRealization Ω) : Prop :=
  ∃ (I : Grid.InitialReservoir R) (raw : ℕ → RawSubdivision R)
    (Y : ∀ j, NodalImage.Stage (raw j).realization q),
    C.support = I.support ∧
    Centered.Recorded I k D.coarseLevel D.boundaryLevel raw ∧
    (∀ j, QualitativeFlow.Follows I (D.boundaryLevel j) (raw j)) ∧
    (∀ j, (raw j).mesh = D.reference j) ∧
    (∀ j, HEq (Z.mesh j) (Y j).mesh) ∧
    (∀ j, Z.globalHomeomorphism j = (Y j).home)

structure Run_PowerSupply (hd : 2 ≤ n+1) (R : FixedRealization Ω) (core seams : Set (E (n+1)))
    (B : TopologicalSpace.Opens (E (n+1))) (q k : ℕ) (ω : ℝ → ℝ) where
  C : StructuralConstants (n+1) B
  G : PolynomialGeometryConstants
  H : PersistentHistoryConstants (n+1) k
  support : C.support ⊆ core
  first : ℕ
  gap : ℕ
  separated : H.minimumClockGap ≤ gap
  make : ∀ {ell Λ ν : ℝ}, 0 < ell → 0 < Λ → 1 < ν →
    ∀ W : Levels q ω first gap,
      W.Paid (charge H Λ ν) ν H.rho →
        ∃ (F : StrongFamily B k hd .nonnegative C ell Λ ν) (X : Reading R seams q G H F),
          X.persistent.coarseLevel = W.m ∧ X.persistent.boundaryLevel = W.r ∧
          X.persistent.scaleUnit = 1 ∧ X.persistent.coarseScale = dyadic ∘ W.m ∧
          X.persistent.boundaryScale = dyadic ∘ W.r ∧
          PathG1 X.motion X.persistent R ∧ ∀ j, EqOn (X.motion.globalHomeomorphism j) id core

set_option maxHeartbeats 4200000 in
theorem Run_power_keep_lifts {T : ReconstructedBoundaryReference P}
    {I : Grid.InitialReservoir T.realization} (J : P.MixedJoins q)
    (hI : I.support ⊆ T.core) (hΩ : Ω ≤ B) (hb : Bornology.IsBounded (B : Set (E (n+1))))
    {ω : ℝ → ℝ} (hq : 1 ≤ q)
    (U : Centered.LocatedGrid T I B k q ω)
    (G : PolynomialGeometryConstants) (m₀ : ℕ) (cost : graphCost (n+1) 2 ≤ G.transport)
    (lift : ∀ m l : ℕ, m₀ ≤ m → m ≤ l →
      ω (dyadic l) ≤ (dyadic m)^q →
      ∀ S : RawSubdivision T.realization, RefShape S.mesh U.κ →
        2 * U.H.coarseLower * dyadic m ≤ S.mesh.maxDiameter →
        FineCurved S.mesh U.up (dyadic l) →
          ∃ Y : NodalImage.Stage S.realization q, Controlled J G B Y)
    (hd : 2 ≤ n+1) (rate : U.H.seed.SourceRate U.H.degreePositive U.H.catalogue) :
    ∃ Z : Run_PowerSupply hd T.realization T.core J.selected B q k ω, Z.C.support = I.support := by
  obtain ⟨s,g,hs,S⟩ := ready_exists U.H (Calibration.base_nonneg U.H)
    (max (max U.first m₀) (n+1+5))
  have hs0 : max U.first m₀ ≤ s := (le_max_left _ _).trans hs
  have hs1 : n+1+5 ≤ s := (le_max_right _ _).trans hs
  refine ⟨⟨U.A.structural,G,U.H,U.support.subset.trans hI,s,g,S.separated,?_⟩, U.support⟩
  intro ell Λ ν hell hΛ hν W hpaid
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
  have hm : StrictMono W.m := strictMono_nat_of_lt_succ (fun i =>
    lt_of_lt_of_le (Nat.lt_add_of_pos_right (U.H.minimumClockGap_pos.trans_le S.separated))
      (W.step i))
  obtain ⟨sep⟩ := Packets.centeredSeparated Z U.chart hΩ (fun j => hs1.trans (hr j)) hm.injective hhost
  refine ⟨_,L.read hb S sep X.separated rate A hell hΛ hν hpaid,rfl,rfl,rfl,rfl,rfl,
    ⟨I,X.raw,Y,U.support,recX,hfol,fun _ => rfl,fun _ => HEq.rfl,hQ⟩,?_⟩
  intro j x hx
  change (Q.chart j).home x = x
  rw [hQ j]
  exact fixes_core T (X.raw j) (Y j) hx

set_option maxHeartbeats 2800000 in
theorem Run_power_supply {T : ReconstructedBoundaryReference P}
    {I : Grid.InitialReservoir T.realization} (hI : I.support ⊆ T.core)
    (D : Centered.LocatedGrid T I B k q err)
    (rate : D.H.seed.SourceRate D.H.degreePositive D.H.catalogue)
    (hd : 2 ≤ n+1) (hp : 1 ≤ p) (hq : 1 ≤ q) (hP : P.Holder 1) (J : P.MixedJoins q)
    (hΩ : Ω ≤ B) (hb : Bornology.IsBounded (B : Set (E (n+1)))) (hB : Buffer Ω B)
    (pay : ∀ j : ℕ, (dyadic j)^p ≤ err (dyadic j))
    (jets : ∀ L : ℝ, 0 < L →
      ∃ (A : ℝ) (F I : ℕ → ℝ), 0 < A ∧ (∀ j, 0 < F j) ∧ (∀ j, 0 < I j) ∧
        ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ S : RawSubdivision T.realization,
          RefShape S.mesh D.κ → FineCurved S.mesh D.up h →
          ChartErrorPower S.mesh p q A h ∧
            ∀ Y : Stage S.realization q, Y.mesh.MetricBounds L → DerivativeBounds Y F I) :
    ∃ Z : Run_PowerSupply hd T.realization T.core J.selected B q k err, Z.C.support = I.support := by
  have hlo : 0 < 2*D.H.coarseLower := mul_pos (by norm_num) D.H.coarseLower_pos
  obtain ⟨G,m₀,cost,lift⟩ := uniform_power (T := T) hd hp hq hP J
    (fun S h => FineCurved S.mesh D.up h) hB D.shape_pos hlo (by
      intro L hL
      obtain ⟨A,F,I,hA,hF,hI,hjet⟩ := jets L hL
      obtain ⟨C,hC,hglue⟩ := glue_errors_power p T hq A hA
      refine ⟨C,F,I,hC,hF,hI,?_⟩
      filter_upwards [hjet,self_mem_nhdsWithin] with h he hh
      intro S hs hsize
      obtain ⟨hc,hj⟩ := he S hs hsize
      exact ⟨hglue S h (le_of_lt (show 0 < h from hh)) hc,hj⟩)
  exact Run_power_keep_lifts J hI hΩ hb hq D G m₀ cost
    (fun m n hm hmn hpay => lift m n hm hmn ((pay n).trans hpay)) hd rate

variable {P : BoundaryPresentation Ω q}
set_option maxHeartbeats 3400000 in
theorem Run_core_keep_volume (hd : 2 ≤ n+1) (hq : 1 ≤ q) (J : P.MixedJoins q)
    {T : ReconstructedBoundaryReference P} {I : Grid.InitialReservoir T.realization}
    (hI : I.support ⊆ T.core) (reg : ∀ i, RegularCellExtension (T.realization.mesh.T i) q)
    (hΩ : Ω ≤ B) (hb : Bornology.IsBounded (B : Set (E (n+1)))) (hB : Buffer Ω B)
    (grid : Centered.LocatedGrid T I B k q (polynomialInterpolationError q (dilated T.realization q 1)))
    (rate : grid.H.seed.SourceRate grid.H.degreePositive grid.H.catalogue) :
    ∃ Z : Run_PowerSupply hd T.realization T.core J.selected B q k (polynomialInterpolationError q (dilated T.realization q 1)), Z.C.support = I.support := by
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
  exact Run_power_keep_lifts J hI hΩ hb hq grid G m₀ cost lift hd rate

set_option maxHeartbeats 3200000 in
theorem Run_core_keep_supply (hd : 2 ≤ n+1) (hq : 1 ≤ q) (J : P.MixedJoins q)
    (Y : ProjectedCatalogue hd P)
    (hΩ : Ω ≤ B) (hb : Bornology.IsBounded (B : Set (E (n+1)))) (hB : Buffer Ω B)
    (hk : 1 ≤ k) :
    ∃ Z : Run_PowerSupply hd Y.T.realization Y.T.core J.selected B q k (polynomialInterpolationError q (dilated Y.T.realization q 1)), Z.C.support = Y.I.support := by
  obtain ⟨seed⟩ := enclosedSeedExists (n+1) k hd hk
  obtain ⟨U,rate⟩ := Centered.rated_grid (q := q) Y.T Y.I Y.affine hd hΩ hk seed
    (polynomialInterpolationError q (dilated Y.T.realization q 1)) (Centered.local_grids (by omega) Y.I)
  exact Run_core_keep_volume hd hq J Y.inside Y.regular hΩ hb hB U rate

end RitzPk.Completion.Public.PolynomialHistory
