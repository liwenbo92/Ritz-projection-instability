import RitzPk.Completion.Public.PolynomialLowerTransfer
import RitzPk.Completion.Public.PolynomialIntrinsicClock

/-!
# A sufficient two-scale reference construction for P05

The raw producer below controls only the fixed domain. The fine
condition is imposed on nonlinear cells, with no fine upper bound
required on affine cells carrying the transition or the amplifier.
No physical comparison, target stage or solution property is an input.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.NodalImage
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentFixed FaithfulLift Set Metric MeasureTheory Filter
open scoped Classical NNReal Topology

variable {n k p q : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {P : BoundaryPresentation Ω p} {T : ReconstructedBoundaryReference P}

structure FineGrid (T : ReconstructedBoundaryReference P)
    (B : TopologicalSpace.Opens (E (n+1))) (k q : ℕ) (err : ℝ → ℝ) where
  H : PersistentHistoryConstants (n+1) k
  A : Calibration H B
  support : A.support ⊆ T.core
  κ : ℝ
  up : ℝ
  shape_pos : 0 < κ
  upper_pos : 0 < up
  first : ℕ
  place : ∀ {s g : ℕ}, first ≤ s → H.minimumClockGap ≤ g → ∀ W : Levels q err s g,
    ∃ X : SeedGrid.ReferenceRun T.realization A W.m W.r,
      Sizes (T := T) (W := W) X κ ∧ ∀ j, FineCurved (X.raw j).mesh up (dyadic (W.r j))

/- The scalar comparison enters once, when choosing each physical stage.
The raw run, ledger, patch, and separation are never chosen again. -/
set_option maxHeartbeats 1900000 in
theorem FineGrid.of_lifts {err : ℝ → ℝ} (D : FineGrid T B k q err)
    (hd : 2 ≤ n+1) (J : P.MixedJoins q)
    (hΩ : Ω ≤ B) (hb : Bornology.IsBounded (B : Set (E (n+1))))
    (G : PolynomialGeometryConstants) (m₀ : ℕ) (cost : graphCost (n+1) 2 ≤ G.transport)
    (lift : ∀ m n : ℕ, m₀ ≤ m → m ≤ n → err (dyadic n) ≤ (dyadic m)^q →
      ∀ S : RawSubdivision T.realization, RefShape S.mesh D.κ →
        2 * D.H.coarseLower * dyadic m ≤ S.mesh.maxDiameter →
        FineCurved S.mesh D.up (dyadic n) →
          ∃ Y : Stage S.realization q, Controlled J G B Y) :
    Nonempty (Construction hd T.realization T.core J.selected B k (everyClock q err)) := by
  refine ⟨{ H := D.H, A := D.A, G := G, support := D.support, first := max D.first m₀,
            run := ?_ }⟩
  intro s g hs hg W _
  obtain ⟨X,sz,hfine⟩ := D.place ((le_max_left _ _).trans hs) hg W
  have hready (j : ℕ) : m₀ ≤ W.m j :=
    (le_max_right D.first m₀).trans (hs.trans (W.ready.trans (W.m_mono (Nat.zero_le _))))
  choose Y hY using fun j => lift (W.m j) (W.r j) (hready j) (W.before j)
    (W.interpolation j) (X.raw j) (sz.shape j) (sz.maximum j).1 (hfine j)
  exact assemble (A := D.A) (G := G) (J := J) (T := T) (W := W)
    hd hΩ hb D.support D.shape_pos cost X sz Y hY

set_option maxHeartbeats 1900000 in
theorem FineGrid.construct {err : ℝ → ℝ} (D : FineGrid T B k q err)
    (hd : 2 ≤ n+1) (hp : 1 ≤ p) (hq : 1 ≤ q) (hP : P.Holder 1) (J : P.MixedJoins q)
    (hΩ : Ω ≤ B) (hb : Bornology.IsBounded (B : Set (E (n+1)))) (hB : Buffer Ω B)
    (pay : ∀ j : ℕ, (dyadic j)^p ≤ err (dyadic j))
    (jets : ∀ L : ℝ, 0 < L →
      ∃ (A : ℝ) (F I : ℕ → ℝ), 0 < A ∧ (∀ j, 0 < F j) ∧ (∀ j, 0 < I j) ∧
        ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ S : RawSubdivision T.realization,
          RefShape S.mesh D.κ → FineCurved S.mesh D.up h →
          ChartErrorPower S.mesh p q A h ∧
            ∀ Y : Stage S.realization q, Y.mesh.MetricBounds L → DerivativeBounds Y F I) :
    Nonempty (Construction hd T.realization T.core J.selected B k (everyClock q err)) := by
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
  exact D.of_lifts hd J hΩ hb G m₀ cost
    (fun m n hm hmn hpay => lift m n hm hmn ((pay n).trans hpay))

/-- The Taylor order is q-1, while the original mixed joins may have
exact degree q. Convert the scalar budget without rounding the slope. -/
theorem lower_construction {P : BoundaryPresentation Ω (q-1)}
    {T : ReconstructedBoundaryReference P} (hd : 2 ≤ n+1) (hq : 2 ≤ q)
    (hP : P.Holder 1) (J : P.MixedJoins q) (hT : TaylorCharts T.realization (q-1))
    (hΩ : Ω ≤ B) (hb : Bornology.IsBounded (B : Set (E (n+1)))) (hB : Buffer Ω B)
    (D : FineGrid T B k q (fun t => t^((q:ℝ)-1))) :
    Nonempty (Construction hd T.realization T.core J.selected B k
      (everyClock q (fun t => t^((q:ℝ)-1)))) := by
  refine D.construct hd (by omega) (by omega) hP J hΩ hb hB ?_ ?_
  · intro j
    have he : (q:ℝ)-1 = ↑(q-1 : ℕ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one]
    change (dyadic j)^(q-1) ≤ (dyadic j)^((q:ℝ)-1)
    rw [he,Real.rpow_natCast]
  · intro L hL
    exact lower_chart (R := T.realization) (by omega) hq hT D.shape_pos D.upper_pos hL

end RitzPk.Completion.Public.PolynomialHistory.NodalImage

namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set
open PolynomialHistory PolynomialHistory.NodalImage
open scoped Classical

variable {n q : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {P : BoundaryPresentation Ω (q-1)}

theorem P05_from_grids (hd : 2 ≤ n+1) (hq : 2 ≤ q) (hP : P.Holder 1)
    (joins : P.MixedJoins q) (T : ReconstructedBoundaryReference P)
    (hT : TopVolume T.realization (q-1))
    (hΩ : Ω ≤ B) (hb : Bornology.IsBounded (B : Set (E (n+1)))) (hB : Buffer Ω B)
    (raw : ∀ k : ℕ, 1 ≤ k →
      Nonempty (FineGrid T B k q (fun t => t^((q:ℝ)-1)))) :
    ∀ k : ℕ, 1 ≤ k → ∀ ell : ℝ, 0 < ell →
      PolynomialStrong T.realization T.core joins.selected B q k hd ell .oneLessLipschitz := by
  intro k hk ell hell
  obtain ⟨D⟩ := raw k hk
  obtain ⟨U⟩ := lower_construction hd hq hP joins (hT.taylor (by omega)) hΩ hb hB D
  exact U.oneLess hq hell

end RitzPk.Completion.Public
