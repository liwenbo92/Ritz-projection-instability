import RitzPk.MatchV9Row
import RitzPk.MatchV9Prepare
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
set_option maxHeartbeats 2200000 in
theorem shared_rows (V : Target Ω q) (hd : 2 ≤ n+1) (hq : 0 < q) (hΩ : Ω ≤ B)
    (hb : Bornology.IsBounded (B : Set (E (n+1)))) (hB : Buffer Ω B) (hk : 1 ≤ k) (seed : EnclosedSeed (n+1) k) (hell : 0 < ell) :
    ∃ (r : ℝ) (K : ℝ≥0) (G : PolynomialGeometryConstants),
      ∃ (C : StructuralConstants (n+1) B) (H : PersistentHistoryConstants (n+1) k),
      C.support = V.I.support ∧ ∀ (u : ℕ) (Λ ν : ℝ), 0 < Λ → 1 < ν →
        ∃ D : SharedRow V q k hd C G H ell Λ ν u r K, ∀ j,
        H.coarseLower * dyadic (D.level j) ≤ (D.family.stage j).maximum ∧
        (D.family.stage j).maximum ≤ H.coarseUpper * dyadic (D.level j) := by
  let K := V.cost
  have hK : 0 < (K:ℝ) := V.positive
  letI : NeZero K := ⟨fun he => hK.ne' (by rw [he,NNReal.coe_zero])⟩
  obtain ⟨H,A,κ,lo,up,hL,hκ,hlo,hup,run⟩ := shared_grid V hd hΩ hK hk seed
  obtain ⟨G,m₀,cost,stage⟩ := prepare V hd hq hB hκ hlo
  obtain ⟨s,g,hs,S⟩ := ready_exists H (Calibration.base_nonneg H) (max (max H.minimumClockGap (n+1+5)) m₀)
  refine ⟨V.r,K,G,A.structural,H,hL.support,?_⟩
  intro u Λ ν hΛ hν
  obtain ⟨t,W,paid,he,hm⟩ := Twin.anchor_levels (q := q) u
    (charge_pos (ν := ν) H hΛ) H.rho_pos H.rho_lt_one.le hν s g
  have hg' : 1 ≤ g := H.minimumClockGap_pos.trans_le S.separated
  obtain ⟨X,sz,recX,chart,hanc⟩ := run W he S.separated (by omega)
  have high (j : ℕ) : n+1+5 ≤ W.m j := by have := W.ready.trans (W.m_mono (Nat.zero_le j)); omega
  have hready (j : ℕ) : m₀ ≤ W.m j :=
    (le_max_right _ m₀).trans (hs.trans (W.ready.trans (W.m_mono (Nat.zero_le _))))
  have ext : Centered.Exterior V.roots W.m X.raw :=
    Eq.mp (congrArg (fun l => Centered.Exterior V.roots l X.raw) he) (recX.exterior V.roots)
  choose Y hfac hfix ho hc using fun j => stage (W.m j) (hready j) (X.raw j) (ext j)
    (sz.shape j) (sz.maximum j).1
  exact shared_run (W := W) (G := G) hd hq hΩ hK hκ cost hL X hb chart hanc high recX sz Y ho
    hfac hfix hc S hg' hell hΛ hν paid u t hm

end RitzPk.FitV9.Tube.Fold.Match
end
