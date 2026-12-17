import RitzPk.Completion.Public.IntrinsicHostConstruction
import RitzPk.Completion.Public.IntrinsicReplacementInterface
import RitzPk.Completion.Core.AffineInsertionScales
import RitzPk.Geometry.LinearClocks

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.IntrinsicHost
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Set Metric Filter
open scoped Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {κ : ℝ}

/-- The compact localization is chosen before B. All adjacent cells
that actually meet the chosen host are affine at the same onset. -/
theorem fixed_ball_hosts (B : AffineInteriorFamily Ω κ)
    (x : E d) (r : ℝ) (hr : 0<r)
    (hball : closedBall x r⊆(Ω : Set (E d))) :
    ∃ N : ℕ, ∃ host : ∀ m, Fin (B.mesh m).n,
      ∀ m, N≤m →
        ((B.mesh m).T (host m)).cell⊆closedBall x r ∧
        (B.mesh m).WholeMapAffine (host m) ∧
        ∀ i : Fin (B.mesh m).n, i≠host m →
          (((B.mesh m).T (host m)).cell ∩ ((B.mesh m).T i).cell).Nonempty →
            (B.mesh m).WholeMapAffine i := by
  have hx : x ∈ (Ω : Set (E d)) := hball (mem_closedBall_self hr.le)
  choose host hhost using fun m => cell_through_point (B.mesh m) hx
  have haffine := B.eventuallyAffine (closedBall x r) (isCompact_closedBall x r) hball
  have hsmall : ∀ᶠ m in atTop, (B.mesh m).maxDiameter<r :=
    B.fine.eventually (Iio_mem_nhds hr)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (haffine.and hsmall)
  refine ⟨N,host,?_⟩
  intro m hm
  have hinside : ((B.mesh m).T (host m)).cell⊆closedBall x r := by
    intro y hy
    change dist y x≤r
    exact ((dist_le_diam_of_mem ((B.mesh m).T (host m)).compactCell.isBounded
      hy (hhost m)).trans (cell_diameter_le_maximum (B.mesh m) (host m))).trans
      (hN m hm).2.le
  refine ⟨hinside,?_,?_⟩
  · apply (hN m hm).1 (host m)
    exact (show (((B.mesh m).T (host m)).cell ∩ closedBall x r).Nonempty from
      ⟨x,hhost m,mem_closedBall_self hr.le⟩).ne_empty
  · intro i hi hinter
    obtain ⟨y,hyhost,hyi⟩ := hinter
    apply (hN m hm).1 i
    exact (show (((B.mesh m).T i).cell ∩ closedBall x r).Nonempty from
      ⟨y,hyi,hinside hyhost⟩).ne_empty

theorem quasiuniform_cell_bounds (B : AffineInteriorFamily Ω κ) (a b : ℝ)
    (hlevels : QuasiuniformLevels B a b) (m : ℕ) (i : Fin (B.mesh m).n) :
    a*dyadic m≤Metric.diam ((B.mesh m).T i).cell ∧
      Metric.diam ((B.mesh m).T i).cell≤b*dyadic m := by
  simpa only [dyadic_eq_rpow_neg] using hlevels m i

/-- Bounds for the actual mesh extrema, not proxy sequences. -/
theorem quasiuniform_mesh_bounds (B : AffineInteriorFamily Ω κ) (a b : ℝ)
    (hlevels : QuasiuniformLevels B a b) (m : ℕ) :
    a*dyadic m≤(B.mesh m).minDiameter ∧
      (B.mesh m).maxDiameter≤b*dyadic m := by
  constructor
  · apply le_csInf (B.mesh m).diameterValues_nonempty
    rintro z ⟨i,rfl⟩
    exact (quasiuniform_cell_bounds B a b hlevels m i).1
  · apply csSup_le (B.mesh m).diameterValues_nonempty
    rintro z ⟨i,rfl⟩
    exact (quasiuniform_cell_bounds B a b hlevels m i).2

end RitzPk.Completion.Public.IntrinsicHost
