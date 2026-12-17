import RitzPk.FitV8Exterior
import RitzPk.Completion.Geometry.MovingConvergence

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
variable {P : BoundaryPresentation Ω q}

structure CoreSupply (hd : 2 ≤ n+1) (R : FixedRealization Ω) (core seams : Set (E (n+1)))
    (B : TopologicalSpace.Opens (E (n+1))) (q k : ℕ) (ω : ℝ → ℝ) where
  C : StructuralConstants (n+1) B
  G : PolynomialGeometryConstants
  H : PersistentHistoryConstants (n+1) k
  support : C.support ⊆ core
  first : ℕ
  gap : ℕ
  separated : H.minimumClockGap ≤ gap
  make : ∀ {ell Λ ν : ℝ}, 0 < ell → 0 < Λ → 1 < ν →
    ∀ W : Levels q (polynomialInterpolationError q ω) first gap,
      W.Paid (charge H Λ ν) ν H.rho →
        ∃ (F : StrongFamily B k hd .nonnegative C ell Λ ν) (X : Reading R seams q G H F),
          X.persistent.coarseLevel = W.m ∧ X.persistent.boundaryLevel = W.r ∧
          X.persistent.scaleUnit = 1 ∧ X.persistent.coarseScale = dyadic ∘ W.m ∧
          X.persistent.boundaryScale = dyadic ∘ W.r ∧
          ∀ j, EqOn (X.motion.globalHomeomorphism j) id core

set_option maxHeartbeats 4200000 in
theorem core_keep_lifts {T : ReconstructedBoundaryReference P}
    {I : Grid.InitialReservoir T.realization} (J : P.MixedJoins q)
    (hI : I.support ⊆ T.core) (hΩ : Ω ≤ B) (hb : Bornology.IsBounded (B : Set (E (n+1))))
    {ω : ℝ → ℝ} (hq : 1 ≤ q)
    (U : LocatedGrid T I B k q (polynomialInterpolationError q ω))
    (G : PolynomialGeometryConstants) (m₀ : ℕ) (cost : graphCost (n+1) 2 ≤ G.transport)
    (lift : ∀ m l : ℕ, m₀ ≤ m → m ≤ l →
      polynomialInterpolationError q ω (dyadic l) ≤ (dyadic m)^q →
      ∀ S : RawSubdivision T.realization, RefShape S.mesh U.κ →
        2 * U.H.coarseLower * dyadic m ≤ S.mesh.maxDiameter →
        FineCurved S.mesh U.up (dyadic l) →
          ∃ Y : NodalImage.Stage S.realization q, Controlled J G B Y)
    (hd : 2 ≤ n+1) (rate : U.H.seed.SourceRate U.H.degreePositive U.H.catalogue) :
    ∃ Z : CoreSupply hd T.realization T.core J.selected B q k ω, Z.C.support = I.support := by
  obtain ⟨s,g,hs,S⟩ := ready_exists U.H (Calibration.base_nonneg U.H)
    (max (max U.first m₀) (n+1+5))
  have hs0 : max U.first m₀ ≤ s := (le_max_left _ _).trans hs
  have hs1 : n+1+5 ≤ s := (le_max_right _ _).trans hs
  refine ⟨⟨U.A.structural,G,U.H,U.support.subset.trans hI,s,g,S.separated,?_⟩, U.support⟩
  intro ell Λ ν hell hΛ hν W hpaid
  have hr (j : ℕ) : s ≤ W.m j := W.ready.trans (W.m_mono (Nat.zero_le j))
  obtain ⟨X,sz,hfine,hhost⟩ := U.place ((le_max_left _ _).trans hs0) S.separated W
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
  obtain ⟨sep⟩ := Packets.separated Z U.chart hΩ (fun j => hs1.trans (hr j)) hm.injective hhost
  refine ⟨_,L.read hb S sep X.separated rate A hell hΛ hν hpaid,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro j x hx
  change (Q.chart j).home x = x
  rw [hQ j]
  exact fixes_core T (X.raw j) (Y j) hx

set_option maxHeartbeats 3400000 in
theorem core_keep_volume (hd : 2 ≤ n+1) (hq : 1 ≤ q) (J : P.MixedJoins q)
    {T : ReconstructedBoundaryReference P} {I : Grid.InitialReservoir T.realization}
    (hI : I.support ⊆ T.core) (reg : ∀ i, RegularCellExtension (T.realization.mesh.T i) q)
    (hΩ : Ω ≤ B) (hb : Bornology.IsBounded (B : Set (E (n+1)))) (hB : Buffer Ω B)
    (grid : LocatedGrid T I B k q (polynomialInterpolationError q (dilated T.realization q 1)))
    (rate : grid.H.seed.SourceRate grid.H.degreePositive grid.H.catalogue) :
    ∃ Z : CoreSupply hd T.realization T.core J.selected B q k (dilated T.realization q 1), Z.C.support = I.support := by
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
  exact core_keep_lifts J hI hΩ hb hq grid G m₀ cost lift hd rate

set_option maxHeartbeats 3200000 in
theorem core_keep_supply (hd : 2 ≤ n+1) (hq : 1 ≤ q) (J : P.MixedJoins q)
    (Y : ProjectedCatalogue hd P)
    (hΩ : Ω ≤ B) (hb : Bornology.IsBounded (B : Set (E (n+1)))) (hB : Buffer Ω B)
    (hk : 1 ≤ k) :
    ∃ Z : CoreSupply hd Y.T.realization Y.T.core J.selected B q k
      (dilated Y.T.realization q 1), Z.C.support = Y.I.support := by
  obtain ⟨seed⟩ := enclosedSeedExists (n+1) k hd hk
  obtain ⟨U,rate⟩ := rated_grid (q := q) Y.T Y.I Y.affine hd hΩ hk seed
    (polynomialInterpolationError q (dilated Y.T.realization q 1)) (local_grids (by omega) Y.I)
  exact core_keep_volume hd hq J Y.inside Y.regular hΩ hb hB U rate

namespace CoreSupply
theorem universal {core : Set (E (n+1))} (Z : CoreSupply hd R core seams B q k (fullVolumeModulus R q))
    (K : UniversalReferenceClock R q) (hK : K.scaleUnit = 1)
    (hell : 0 < ell) (hΛ : 0 < Λ) (hν : 1 < ν) :
    ∃ (F : StrongFamily B k hd .nonnegative Z.C ell Λ ν) (X : Reading R seams q Z.G Z.H F),
      Nonempty (PersistentUniversalClock X.persistent (X.original.symm ▸ K)) ∧
      ∀ j, EqOn (X.motion.globalHomeomorphism j) id core := by
  rcases K with ⟨u,hu,reg,hw,L⟩
  change u = 1 at hK
  subst u
  obtain ⟨V,hpaid,N,M,hM,hm,hr⟩ :=
    universal_levels L (charge_pos (ν := ν) Z.H hΛ) Z.H.rho_pos Z.H.rho_lt_one.le hν Z.first Z.gap
  obtain ⟨F,X,hc,hb,hs,_,_,he⟩ := Z.make hell hΛ hν V hpaid
  refine ⟨F,X,bind_universal X _ (Z.separated.trans hM) (hc.trans hm) ?_ hs,he⟩
  rw [hb,hc]
  exact hr

end CoreSupply
end RitzPk.Completion.Public.PolynomialHistory
