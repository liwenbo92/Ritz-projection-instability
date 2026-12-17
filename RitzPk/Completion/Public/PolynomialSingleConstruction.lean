import RitzPk.Completion.Public.PolynomialSingleEstimates
import RitzPk.Completion.Public.PolynomialCoreReservoir
import RitzPk.Completion.Core.CanonicalProduction

/-!
# One-clock construction on a reconstructed volume

The analytic input is independent of the solution degree, catalogue,
clock, grading, ambient buffer and lower cell-size coefficient. The
public elimination below only uses the original one-clock request.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.NodalImage
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentFixed FaithfulLift Set Metric MeasureTheory Filter
open scoped Classical NNReal Topology

variable {n k q : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {P : BoundaryPresentation Ω q} {T : ReconstructedBoundaryReference P}

/- Choose the reservoir and all grid constants before requesting
an extension. The order of the boundary presentation is independent of
the later interpolation degree. Only equality of the two clocks matters. -/
set_option maxHeartbeats 2200000 in
theorem calibrated_grid (T : ReconstructedBoundaryReference P) (hd : 2 ≤ n+1)
    (hΩ : Ω ≤ B) (hk : 1 ≤ k) (seed : EnclosedSeed (n+1) k) :
    ∃ (H : PersistentHistoryConstants (n+1) k) (A : Calibration H B) (κ lo up : ℝ),
      A.support ⊆ T.core ∧ 0 < κ ∧ 0 < lo ∧ 0 < up ∧
      ∀ {u s g : ℕ} {e : ℝ → ℝ} (W : Levels u e s g), W.r = W.m → 1 ≤ g → 1 ≤ s →
        ∃ X : SeedGrid.ReferenceRun T.realization A W.m W.r,
          Sizes (T := T) (W := W) X κ ∧ ∀ j,
            lo*dyadic (W.m j) ≤ (X.raw j).mesh.maxDiameter ∧
            (X.raw j).mesh.maxDiameter ≤ up*dyadic (W.m j) := by
  obtain ⟨I,hI,ha⟩ := SeedGrid.core_reservoir (by omega) T
  obtain ⟨K⟩ := seed.canonicalInputs hk hd
  have hi : I.support ⊆ (B : Set (E (n+1))) := I.support_inside.trans hΩ
  obtain ⟨D,κ,lo,up,hκ,hlo,hup,grid⟩ := SeedGrid.equal_clock_estimates I ha hi K
  let L := FixedChart.commonChartBound T.realization
  have hL : 0 < L := FixedChart.commonChartBound_pos T.realization
  let p : SeedGrid.Parameters := {
    liftLower := 1/2
    shape := 2*(2*L)^2*κ
    coarseLower := lo/2
    coarseUpper := 2*up
    boundaryLower := lo/2
    boundaryUpper := 2*up
    liftLower_pos := by norm_num
    shape_pos := by positivity
    coarseLower_pos := half_pos hlo
    coarseUpper_pos := by positivity
    boundaryLower_pos := half_pos hlo
    boundaryUpper_pos := by positivity
    minimumClockGap := 1
    minimumClockGap_pos := zero_lt_one }
  let A := D.calibration I hi p
  refine ⟨D.constants p,A,κ,lo,up,hI,hκ,hlo,hup,?_⟩
  intro u s g e W he hg' hs
  have hm : StrictMono W.m := strictMono_nat_of_lt_succ (fun i => by
    have h := W.step i
    omega)
  have hfirst : 1 ≤ W.m 0 := hs.trans W.ready
  obtain ⟨X₀,hX₀⟩ := grid p W.m hm hfirst
  have heq : ∃ X : SeedGrid.ReferenceRun T.realization A W.m W.r, ∀ j,
      RefShape (X.raw j).mesh κ ∧
      (lo*dyadic (W.m j) ≤ (X.raw j).mesh.maxDiameter ∧
        (X.raw j).mesh.maxDiameter ≤ up*dyadic (W.m j)) ∧
      ∀ i, (((X.raw j).mesh.T i).cell ∩ frontier (Ω : Set (E (n+1)))).Nonempty →
        lo*dyadic (W.m j) ≤ diam ((X.raw j).mesh.T i).cell := by
    rw [he]
    exact ⟨X₀,hX₀⟩
  obtain ⟨X,hX⟩ := heq
  have hsz : Sizes (T := T) (W := W) X κ := by
    refine ⟨rfl,rfl,fun j => (hX j).1,?_,?_⟩
    · intro j
      change 2*(lo/2)*dyadic (W.m j) ≤ _ ∧ _ ≤ 2*up*dyadic (W.m j)
      constructor
      · rw [show 2*(lo/2) = lo by ring]
        exact (hX j).2.1.1
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hX j).2.1.2 (by norm_num)
    · intro j i hi'
      change 2*(lo/2)*dyadic (W.r j) ≤ _ ∧ _ ≤ 2*up*dyadic (W.r j)
      have hdij := congrFun he j
      rw [hdij,show 2*(lo/2) = lo by ring]
      refine ⟨(hX j).2.2 i hi',?_⟩
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((CompatibleNodal.cell_diameter_le_maximum (X.raw j).mesh i).trans (hX j).2.1.2) (by norm_num)
  exact ⟨X,hsz,fun j => (hX j).2.1⟩

set_option maxHeartbeats 2200000 in
theorem single_construction (hd : 2 ≤ n+1) (hq : 1 ≤ q) (hp : P.Holder 1)
    (J : P.MixedJoins q) (hT : LocalEstimates T)
    (hΩ : Ω ≤ B) (hb : Bornology.IsBounded (B : Set (E (n+1)))) (hB : Buffer Ω B)
    (hk : 1 ≤ k) (seed : EnclosedSeed (n+1) k) :
    Nonempty (Construction hd T.realization T.core J.selected B k (singleClock q)) := by
  obtain ⟨H,A,κ,lo,up,hI,hκ,hlo,hup,grid⟩ := calibrated_grid T hd hΩ hk seed
  obtain ⟨G,m₀,hcost,lift⟩ := uniform_lift hd hq hp J hT hB hκ hlo hup
  refine ⟨{ H := H, A := A, G := G, support := hI, first := max 1 m₀, run := ?_ }⟩
  intro s g hs hg W req
  obtain ⟨_,_,_,_,he⟩ := req
  have hg' := H.minimumClockGap_pos.trans_le hg
  obtain ⟨X,hsz,hX⟩ := grid W he hg' ((le_max_left 1 m₀).trans hs)
  have hready (j : ℕ) : m₀ ≤ W.m j :=
    (le_max_right 1 m₀).trans (hs.trans (W.ready.trans (W.m_mono (Nat.zero_le _))))
  choose Y hY using fun j => lift (W.m j) (hready j) (X.raw j)
    (hsz.shape j) (hX j).1 (hX j).2
  exact assemble (A := A) (G := G) (J := J) (T := T) (W := W) hd hΩ hb hI hκ hcost X hsz Y hY

end RitzPk.Completion.Public.PolynomialHistory.NodalImage
