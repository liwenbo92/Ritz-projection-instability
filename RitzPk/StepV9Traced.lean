import RitzPk.PrismV9Factor
import RitzPk.StepV9Physical
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.QualitativeFlow
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentFixed FaithfulLift
open PolynomialHistory PolynomialHistory.NodalImage
open Set Filter Metric MeasureTheory
open scoped NNReal Topology Distributions Classical

namespace Aligned
variable {n k q s g : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {H : PersistentHistoryConstants (n+1) k} {A : Calibration H B}
  {err : ℝ → ℝ} {W : Levels q err s g}
  {V : Aligned Ω} {K : ℝ≥0} {κ lo up : ℝ} {G : PolynomialGeometryConstants}
  {ell Λ ν : ℝ}

def Staged (V : Aligned Ω) (q : ℕ) (D T C J : ℝ)
    (m : ℕ → ℕ) (raw : ℕ → RawSubdivision V.R) (Y : ∀ j, Stage (raw j).realization q K) : Prop :=
  ∀ j, Factorization V.P V.Q (raw j).realization q (m j + V.offset) T C J D (Y j).home ∧
    EqOn (Y j).home id (ball 0 D)ᶜ

def Traced {hd : 2 ≤ n+1} {C : StructuralConstants (n+1) B}
    {F : StrongFamily B k hd .nonnegative C ell Λ ν} (V : Aligned Ω) (D T C₀ J : ℝ)
    (Z : MovingPolynomialExtras Ω B q k hd C ell Λ ν F) : Prop :=
  ∃ (H : PersistentHistoryConstants (n+1) k) (A : Calibration H B)
    (s g : ℕ) (W : Levels q (fun t => t^q) s g) (K : ℝ≥0)
    (X : SeedGrid.ReferenceRun V.R A W.m W.r) (Y : ∀ j, Stage (X.raw j).realization q K),
    Staged V q D T C₀ J W.m X.raw Y ∧ (∀ j, Z.globalHomeomorphism j = (Y j).home) ∧
    W.r = W.m ∧ W.Paid (charge H Λ ν) ν H.rho ∧
    Centered.Recorded V.I k W.m W.r X.raw ∧
    (∀ j, Follows V.I (W.r j) (X.raw j)) ∧
    (∀ j, HEq (Z.mesh j) (Y j).mesh) ∧
    (∀ j, H.minimumPrefactor * W.floor H.rho j ≤ (Z.mesh j).minDiameter) ∧
    (∀ j, H.coarseLower * dyadic (W.m j) ≤ (Z.mesh j).maxDiameter ∧
      (Z.mesh j).maxDiameter ≤ H.coarseUpper * dyadic (W.m j))

set_option maxHeartbeats 3000000 in
theorem traced_run [NeZero K] {W : Levels q (fun t => t^q) s g} (hd : 2 ≤ n+1) (hq : 0 < q) (hΩ : Ω ≤ B)
    (hK : 0 < (K:ℝ)) (hκ : 0 < κ) (hcost : graphCost (n+1) K ≤ G.transport)
    (L : Scales V A K κ lo up) (X : SeedGrid.ReferenceRun V.R A W.m W.r)
    (sz : Sizes V W X κ lo up) (Y : ∀ j, Stage (X.raw j).realization q K)
    {D T₀ C₀ J : ℝ} (factor : Staged V q D T₀ C₀ J W.m X.raw Y)
    (recorder : Centered.Recorded V.I k W.m W.r X.raw)
    (hc : ∀ j, C1Controlled G B (K+1) (Y j))
    (S : Ready H (Calibration.base H) s g) (hg : 1 ≤ g)
    (hell : 0 < ell) (hΛ : 0 < Λ) (hν : 1 < ν) (paid : W.Paid (charge H Λ ν) ν H.rho) :
    ∃ F : StrongFamily B k hd .nonnegative A.structural ell Λ ν,
      ∃ Z : MovingPolynomialExtras Ω B q k hd A.structural ell Λ ν F,
        Z.original = V.R ∧ Traced V D T₀ C₀ J Z ∧ Nonempty (QualitativePolynomialRates Z G) := by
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
  refine ⟨T.family S hd hell hΛ hν paid,Z,rfl,?_,⟨est.finish⟩⟩
  refine ⟨H,A,s,g,W,K,X,Y,factor,fun _ => rfl,sz.equal,paid,recorder,?_,fun _ => HEq.rfl,T.minimum,?_⟩
  · intro j
    rw [congrFun sz.equal j]
    exact sz.follows j
  · exact (liftRun (W := W) hd hK hκ L X sz Y (fun j => (hc j).inside)).maximum

set_option maxHeartbeats 2200000 in
theorem traced_single (V : Aligned Ω) (hd : 2 ≤ n+1) (hq : 0 < q) (hΩ : Ω ≤ B)
    (hB : Buffer Ω B) (hk : 1 ≤ k) (seed : EnclosedSeed (n+1) k) (hell : 0 < ell) :
    ∃ (G : PolynomialGeometryConstants) (D T₀ C₀ J : ℝ), 0 < T₀ ∧ 0 < C₀ ∧ 0 < J ∧
      StrongTheorem B k hd .nonnegative ell (fun C Λ ν F =>
        ∃ Z : MovingPolynomialExtras Ω B q k hd C ell Λ ν F,
          Z.original = V.R ∧ Traced V D T₀ C₀ J Z ∧ Nonempty (QualitativePolynomialRates Z G)) := by
  obtain ⟨D,K,hK,lift⟩ := V.factored_lift hd hq hB
  letI : NeZero K := ⟨fun he => hK.ne' (by rw [he,NNReal.coe_zero])⟩
  obtain ⟨H,A,κ,lo,up,hL,hκ,hlo,hup,run⟩ := V.centered_grid hd hΩ hK hk seed
  obtain ⟨G,m₀,T₀,C₀,J,hT,hC,hJ,cost,stage⟩ := lift hκ hlo hup
  obtain ⟨s,g,hs,S⟩ := ready_exists H (Calibration.base_nonneg H) (max H.minimumClockGap m₀)
  refine ⟨G,D,T₀,C₀,J,hT,hC,hJ,A.structural,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨W,paid,_,_,_,_,he⟩ := single_levels
    (charge_pos (ν := ν) H hΛ) H.rho_pos H.rho_lt_one.le hν q s g
  have hg' : 1 ≤ g := H.minimumClockGap_pos.trans_le S.separated
  obtain ⟨X,sz,recorder⟩ := run W he S.separated ((le_max_left H.minimumClockGap m₀).trans hs)
  have hready (j : ℕ) : m₀ ≤ W.m j :=
    (le_max_right H.minimumClockGap m₀).trans (hs.trans (W.ready.trans (W.m_mono (Nat.zero_le _))))
  choose Y hfac hout hc using fun j => stage (W.m j) (hready j) (X.raw j) (sz.follows j)
    (sz.shape j) (sz.maximum j).1 (sz.maximum j).2
  exact traced_run (W := W) (G := G) hd hq hΩ hK hκ cost hL X sz Y (D := D) (T₀ := T₀) (C₀ := C₀) (J := J)
    (fun j => ⟨hfac j,hout j⟩) recorder hc S hg' hell hΛ hν paid

end Aligned
end RitzPk.Completion.Public.QualitativeFlow
