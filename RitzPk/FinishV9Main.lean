import RitzPk.FinishV9Jet
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace RitzPk.FitV9.Tube.Fold
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter MeasureTheory
open RitzMain.Geometry.AffineInterpolation
open Completion Completion.Geometry Completion.Public Completion.Geometry.Prism
open QualitativeFlow.OriginalTiles
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {O Ω : TopologicalSpace.Opens (E d)}

open QualitativeFlow PersistentReference PersistentFixed
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
variable {R : FixedRealization Ω}

open PolynomialHistory
variable {n m : ℕ} {D O' : TopologicalSpace.Opens (E (n+1))}
  {M : BoundaryFittedMesh O'} {L : Layer D O' M m} {A : Batch D L.G}

open P18 GaugeLevel Presentation Steps
open PolynomialHistory PolynomialHistory.NodalImage PolynomialHistory.V09
variable {q N : ℕ}

open RitzPk.FitV9.Closed
namespace Finish

def Ready (R : FixedRealization Ω) (q : ℕ) :=
  (∀ i, Nonempty (RegularCellExtension (R.mesh.T i) q)) ∧
  (∀ α : ℝ, 0 < α → α < 1 → ∀ i,
    TopDerivativeHolder q α (R.mesh.T i).forward (R.mesh.T i).refCell) ∧
  SubpowerModulus (fullVolumeModulus R q)

theorem ready (hq : 1 ≤ q) (R : FixedRealization Ω)
    (h : ∀ i, ∀ α : ℝ, 0 < α → α < 1 → Jet q α (R.mesh.T i).forward (R.mesh.T i).refCell) :
    Ready R q := by
  have hh : ∀ α : ℝ, 0 < α → α < 1 → ∀ i,
      TopDerivativeHolder q α (R.mesh.T i).forward (R.mesh.T i).refCell :=
    fun α ha hb i => (h i α ha hb).2
  have reg (i : Fin R.mesh.n) : Nonempty (RegularCellExtension (R.mesh.T i) q) := by
    let V := {x | ContDiffAt ℝ q (R.mesh.T i).forward x}
    have ho : IsOpen V := by
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      exact (show ContDiffAt ℝ q (R.mesh.T i).forward x from hx).eventually
        (fun h => (show (q : ℕ∞) ≠ ⊤ by simp) (WithTop.coe_injective h))
    have hi : (R.mesh.T i).refCell ⊆ V := fun x hx =>
      (h i (1/2) (by norm_num) (by norm_num)).1 x hx
    have hr : ContDiffOn ℝ q (R.mesh.T i).forward V := fun x hx =>
      (show ContDiffAt ℝ q (R.mesh.T i).forward x from hx).contDiffWithinAt
    exact ⟨CellwiseLift.regularCell R i hq V ho hi hr⟩
  exact ⟨reg,hh,fullVolumeModulus_subpower R (fun i => (reg i).some) hh⟩

variable [NeZero d] {B : Data Ω q N} {X : Base Ω} {Y : (projected X B).Flattening}
  {R₀ : ResolvedDomain Y.D Y.tests} {H : AffineHierarchy Y.D R₀.mesh}
  {J : Weld X B Y} {V : Layer Ω Y.D (H.mesh m) m} {A₁ : Batch Ω V.G}

theorem initial (hd : 0 < d) (hq : 1 ≤ q) (ha : Assembly J R₀ H) (hr : V.r = depth X)
    (hc : V.chart = J.prismMap (actual X)) (hp : Protected (H.mesh m)) :
    ∃ A, Nonempty (V.Start A) ∧ Ready A.fixed q := by
  obtain ⟨A,hA⟩ := V.build
  choose f he hj using cell ha hr hc hA
  exact ⟨replace A f he,start hd (built hA f he) hp,ready hq _ hj⟩

theorem mixed_ready (hd : 2 ≤ n+1) (hq : 1 ≤ q) (B : Data D q N) (hh : B.HolderBelowOne) :
    ∃ X : Base D, ∀ ε : ℝ, 0 < ε →
      ∃ (Y : (projected X B).Flattening) (R : ResolvedDomain Y.D Y.tests)
        (J : Weld X B Y) (H : AffineHierarchy Y.D R.mesh),
        (∀ x, ‖Y.F.symm x - x‖ ≤ ε) ∧
        (∀ x y, dist (Y.F.symm x-x) (Y.F.symm y-y) ≤ ε * dist x y) ∧
        Assembly J R H ∧
        (∀ u ∈ carrier B.facets, J.prismMap (actual X) (val Y.P u,0) = B.β u) ∧
        ∀ᶠ m in atTop, Protected (H.mesh m) ∧
        ∃ L : Layer D Y.D (H.mesh m) m,
          L.r = depth X ∧ L.chart = J.prismMap (actual X) ∧ ∃ (A : Batch D L.G) (Y : L.Start A), Ready A.fixed q ∧ Y.Insertions ∧ Foot.Projected Y ∧ Foot.AllNodes Y ∧
          ∀ {K : ℝ≥0} (Z : Height X K), Lifted Y Z (move J.T Z) (J.prismMap Z) := by
  obtain ⟨X,hX⟩ := mixed hd hq B hh
  refine ⟨X,?_⟩
  intro ε hε
  obtain ⟨Y,R,J,H,h₁,h₂,ha,h₃,h⟩ := hX ε hε
  refine ⟨Y,R,J,H,h₁,h₂,ha,h₃,?_⟩
  filter_upwards [h] with m hm
  obtain ⟨hp,L,hr,hc,_⟩ := hm
  obtain ⟨A,⟨Z⟩,hw⟩ := initial (by omega) hq ha hr hc hp
  exact ⟨hp,L,hr,hc,A,Z,hw,Z.insertions hd,Foot.projected_grid Z,Foot.all_nodes Z,
    fun H => lifted (weld_motion J Z hc H)⟩
end Finish
end RitzPk.FitV9.Tube.Fold
end
