import RitzPk.FitV8Core
import RitzPk.Completion.Geometry.MovingConvergence

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.V09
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

/-- Geometry only. No solution degree or grading enters the selection of a level. -/
structure FirstSupply (origin : FixedRealization Ω)
    (B : TopologicalSpace.Opens (E (n+1))) (q k : ℕ) (ω : ℝ → ℝ) (P : BoundaryPresentation Ω q)
    (J : P.MixedJoins q) where
  G : PolynomialGeometryConstants
  H : PersistentHistoryConstants (n+1) k
  κ : ℝ
  hκ : 0 < κ
  first : ℕ
  gap : ℕ
  make : ∀ W : Levels q (polynomialInterpolationError q ω) first gap,
    ∃ (R₀ : RawSubdivision origin) (Y : Stage R₀.realization q), Controlled J G B Y ∧
      Y.mesh.ShapeBound κ ∧
      (H.coarseLower * dyadic (W.m 0) ≤ Y.mesh.maxDiameter ∧
        Y.mesh.maxDiameter ≤ H.coarseUpper * dyadic (W.m 0)) ∧
      H.minimumPrefactor * H.rho * dyadic (W.r 0) ≤ Y.mesh.minDiameter

set_option maxHeartbeats 4200000 in
theorem first_lifts {T : ReconstructedBoundaryReference P}
    {I : Grid.InitialReservoir T.realization} (J : P.MixedJoins q)
    (hI : I.support ⊆ T.core)
    {ω : ℝ → ℝ}
    (U : LocatedGrid T I B k q (polynomialInterpolationError q ω))
    (G : PolynomialGeometryConstants) (m₀ : ℕ)
    (lift : ∀ m l : ℕ, m₀ ≤ m → m ≤ l →
      polynomialInterpolationError q ω (dyadic l) ≤ (dyadic m)^q →
      ∀ S : RawSubdivision T.realization, RefShape S.mesh U.κ →
        2 * U.H.coarseLower * dyadic m ≤ S.mesh.maxDiameter →
        FineCurved S.mesh U.up (dyadic l) →
          ∃ Y : NodalImage.Stage S.realization q, Controlled J G B Y)
    (hd : 2 ≤ n+1) :
    Nonempty (FirstSupply T.realization B q k ω P J) := by
  obtain ⟨s,g,hs,S⟩ := ready_exists U.H (Calibration.base_nonneg U.H)
    (max (max U.first m₀) (n+1+5))
  have hs0 : max U.first m₀ ≤ s := (le_max_left _ _).trans hs
  refine ⟨⟨G,U.H,U.A.shape,U.A.structural.shape_pos,s,g,?_⟩⟩
  intro W
  have hr (j : ℕ) : s ≤ W.m j := W.ready.trans (W.m_mono (Nat.zero_le j))
  obtain ⟨X,sz,hfine,hhost⟩ := U.place ((le_max_left _ _).trans hs0) S.separated W
  choose Y hY using fun j => lift (W.m j) (W.r j)
    (((le_max_right _ _).trans hs0).trans (hr j)) (W.before j) (W.interpolation j)
    (X.raw j) (sz.shape j) (sz.maximum j).1 (hfine j)
  have hu := U.support.subset.trans hI
  let Z := makeRun (T := T) (W := W) hd hu U.shape_pos X sz Y (fun j => (hY j).inside)
  have hmin := (Z.history hd).weak_minimum 0
  rw [pow_zero,mul_one] at hmin
  exact ⟨X.raw 0,Y 0,hY 0,Z.shape 0,Z.maximum 0,hmin⟩

set_option maxHeartbeats 3400000 in
theorem first_volume (hd : 2 ≤ n+1) (hq : 1 ≤ q) (J : P.MixedJoins q)
    {T : ReconstructedBoundaryReference P} {I : Grid.InitialReservoir T.realization}
    (hI : I.support ⊆ T.core) (reg : ∀ i, RegularCellExtension (T.realization.mesh.T i) q)
    (hB : Buffer Ω B)
    (grid : LocatedGrid T I B k q (polynomialInterpolationError q (dilated T.realization q 1))) :
    Nonempty (FirstSupply T.realization B q k (dilated T.realization q 1) P J) := by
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
  exact first_lifts J hI grid G m₀ lift hd

set_option maxHeartbeats 3200000 in
theorem first_supply (hd : 2 ≤ n+1) (hq : 1 ≤ q) (J : P.MixedJoins q)
    (Y : ProjectedCatalogue hd P)
    (hΩ : Ω ≤ B)(hB : Buffer Ω B)
    (hk : 1 ≤ k) :
    Nonempty (FirstSupply Y.T.realization B q k
      (dilated Y.T.realization q 1) P J) := by
  obtain ⟨seed⟩ := enclosedSeedExists (n+1) k hd hk
  obtain ⟨U,rate⟩ := rated_grid (q := q) Y.T Y.I Y.affine hd hΩ hk seed
    (polynomialInterpolationError q (dilated Y.T.realization q 1)) (local_grids (by omega) Y.I)
  exact first_volume hd hq J Y.inside Y.regular hB U

end RitzPk.Completion.Public.PolynomialHistory.V09
