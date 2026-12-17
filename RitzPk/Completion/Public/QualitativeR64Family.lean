import RitzPk.Completion.Public.QualitativeR64Run
import RitzPk.Completion.Public.QualitativeR64Limit

/-!
# Full-space comparison from an aligned original mesh

The pullback constants are bounded. Convergence comes from the original
charts and density, without a small residual or a normal convergence input.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.QualitativeFlow
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentFixed FaithfulLift
open PolynomialHistory PolynomialHistory.NodalImage
open Set Filter Metric MeasureTheory
open scoped NNReal Topology Distributions Classical

section Strong
variable {d k q : ℕ} {Ω B : TopologicalSpace.Opens (E d)} {K : ℝ≥0}
  {G : PolynomialGeometryConstants} {κ : ℝ}

theorem nodal_strong (hd : 2 ≤ d) (hq : 0 < q) (hΩ : Ω ≤ B)
    (hκ : 0 < κ) (hcost : graphCost d K ≤ G.transport)
    (R : FixedRealization Ω) (S : ℕ → RawSubdivision R)
    (hs : ∀ j, RefShape (S j).mesh κ)
    (hf : Tendsto (fun j => (S j).mesh.maxDiameter) atTop (𝓝 0))
    (Y : ∀ j, Stage (S j).realization q K)
    (hc : ∀ j, C1Controlled G B (K+1) (Y j))
    (hf' : Tendsto (fun j => (Y j).mesh.maxDiameter) atTop (𝓝 0)) (u : H01 Ω) :
    Tendsto (fun j => ‖H01_inclusion (hc j).inside (((Y j).lift.transport k).map u) -
      H01_inclusion hΩ u‖) atTop (𝓝 0) := by
  let T : ℕ → H01 Ω →ₗ[ℝ] H01 B := fun j =>
    (H01_inclusion (hc j).inside).toLinearMap.comp ((Y j).lift.transport k).map.toLinearMap
  refine ambient_density hΩ T G.transport_pos.le ?_ ?_ u
  · intro j v
    change ‖H01_inclusion (hc j).inside (((Y j).lift.transport k).map v)‖ ≤ _
    rw [(H01_inclusion (hc j).inside).norm_map]
    exact ((Y j).lift.norm_bound k v).trans (mul_le_mul_of_nonneg_right hcost (norm_nonneg _))
  · intro φ
    have he := deformation_derivatives (by omega) hq hκ R S hs hf
      (fun j => (Y j).home) (fun j => (Y j).agrees)
    have ha : Tendsto (fun j => G.comparison * (Y j).mesh.maxDiameter) atTop (𝓝 0) := by
      simpa only [mul_zero] using hf'.const_mul G.comparison
    exact link_test_limit (U := fun j => (S j).mesh) (V := fun j => (Y j).domain)
      (N := fun j => (Y j).mesh) (K := K) hd k hΩ (fun j => (hc j).inside)
      (fun j => (Y j).lift.link) (fun j => (Y j).lip) ha (fun j => (hc j).value)
      G.transport_pos (fun _ => hcost) he φ
end Strong

namespace Aligned
variable {n k q s g : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {H : PersistentHistoryConstants (n+1) k} {A : Calibration H B}
  {err : ℝ → ℝ} {W : Levels q err s g}
  {V : Aligned Ω} {K : ℝ≥0} {κ lo up : ℝ} {G : PolynomialGeometryConstants}
  {ell Λ ν : ℝ}

set_option maxHeartbeats 3000000 in
theorem on_run [NeZero K] (hd : 2 ≤ n+1) (hq : 0 < q) (hΩ : Ω ≤ B)
    (hK : 0 < (K:ℝ)) (hκ : 0 < κ) (hcost : graphCost (n+1) K ≤ G.transport)
    (L : Scales V A K κ lo up) (X : SeedGrid.ReferenceRun V.R A W.m W.r)
    (sz : Sizes V W X κ lo up) (Y : ∀ j, Stage (X.raw j).realization q K)
    (hc : ∀ j, C1Controlled G B (K+1) (Y j))
    (S : Ready H (Calibration.base H) s g) (hg : 1 ≤ g)
    (hell : 0 < ell) (hΛ : 0 < Λ) (hν : 1 < ν) (paid : W.Paid (charge H Λ ν) ν H.rho) :
    ∃ F : StrongFamily B k hd .nonnegative A.structural ell Λ ν,
      ∃ Z : MovingPolynomialExtras Ω B q k hd A.structural ell Λ ν F,
        Z.original = V.R ∧ Nonempty (QualitativePolynomialRates Z G) := by
  let T := (liftRun (W := W) hd hK hκ L X sz Y (fun j => (hc j).inside)).history hd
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
    supportFixed := fun j x hx => V.support_fixed (S := X.raw j) (Y j) x (L.support.subset hx)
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
  exact ⟨T.family S hd hell hΛ hν paid,Z,rfl,⟨est.finish⟩⟩

set_option maxHeartbeats 2200000 in
theorem single (V : Aligned Ω) (hd : 2 ≤ n+1) (hq : 0 < q) (hΩ : Ω ≤ B)
    (hB : Buffer Ω B) (hk : 1 ≤ k) (seed : EnclosedSeed (n+1) k) (hell : 0 < ell) :
    ∃ G : PolynomialGeometryConstants,
      StrongTheorem B k hd .nonnegative ell (fun C Λ ν F =>
        ∃ Z : MovingPolynomialExtras Ω B q k hd C ell Λ ν F,
          Z.original = V.R ∧ Nonempty (QualitativePolynomialRates Z G)) := by
  obtain ⟨K,hK,lift⟩ := V.uniform_lift hd hq hB
  letI : NeZero K := ⟨fun he => hK.ne' (by rw [he,NNReal.coe_zero])⟩
  obtain ⟨H,A,κ,lo,up,hL,hκ,hlo,hup,run⟩ := V.grid hd hΩ hK hk seed
  obtain ⟨G,m₀,cost,stage⟩ := lift hκ hlo hup
  obtain ⟨s,g,hs,S⟩ := ready_exists H (Calibration.base_nonneg H) (max 1 m₀)
  refine ⟨G,A.structural,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨W,paid,_,_,_,_,he⟩ := single_levels
    (charge_pos (ν := ν) H hΛ) H.rho_pos H.rho_lt_one.le hν q s g
  have hg' : 1 ≤ g := H.minimumClockGap_pos.trans_le S.separated
  obtain ⟨X,sz⟩ := run W he hg' ((le_max_left 1 m₀).trans hs)
  have hready (j : ℕ) : m₀ ≤ W.m j :=
    (le_max_right 1 m₀).trans (hs.trans (W.ready.trans (W.m_mono (Nat.zero_le _))))
  choose Y hc using fun j => stage (W.m j) (hready j) (X.raw j) (sz.follows j)
    (sz.shape j) (sz.maximum j).1 (sz.maximum j).2
  exact on_run (W := W) (G := G) hd hq hΩ hK hκ cost hL X sz Y hc S hg' hell hΛ hν paid

end Aligned
end RitzPk.Completion.Public.QualitativeFlow

namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set
open PolynomialHistory.NodalImage QualitativeFlow

/-- One fixed alignment works simultaneously for all positive geometry
and solution degrees. This conditional theorem has no normal conclusion. -/
theorem P08_aligned {d : ℕ} (hd : 2 ≤ d) {Ω : TopologicalSpace.Opens (E d)}
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (V : Aligned Ω) :
    ∃ B : TopologicalSpace.Opens (E d), Ω ≤ B ∧ Bornology.IsBounded (B : Set (E d)) ∧
      ∀ q : ℕ, 1 ≤ q → ∀ k : ℕ, 1 ≤ k → ∀ ell : ℝ, 0 < ell →
        ∃ G : PolynomialGeometryConstants,
        StrongTheorem B k hd .nonnegative ell (fun C Λ ν F =>
          ∃ X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F,
            X.original = V.R ∧ Nonempty (QualitativePolynomialRates X G)) := by
  obtain ⟨B,hB,hb,hbuf⟩ := PolynomialHistory.NodalImage.buffer_exists hΩ
  refine ⟨B,hB,hb,?_⟩
  intro q hq k hk ell hell
  cases d with
  | zero => omega
  | succ n =>
    obtain ⟨seed⟩ := enclosedSeedExists (n+1) k hd hk
    exact V.single hd hq hB hbuf hk seed hell

end RitzPk.Completion.Public
