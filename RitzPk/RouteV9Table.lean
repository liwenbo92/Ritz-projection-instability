import RitzPk.RouteV9Core
import RitzPk.BraidV9Main
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Twin.Scheduled
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentReference PersistentFrozen PersistentFixed
open Inputs SeedGrid FaithfulLift NodalImage Set Filter MeasureTheory Metric
open scoped Classical Topology NNReal Distributions

variable {n q k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R} {P : BoundaryPresentation Ω q}
  {hd : 2 ≤ n+1} {ell Λ ν : ℝ}
theorem prism_rows_exists (hd : 2 ≤ n+1) (hq : 1 ≤ q) (J : P.MixedJoins q)
    (Y : RitzPk.FitV9.Tube.Fold.Route.Kit P)
    (hΩ : Ω ≤ B) (hb : Bornology.IsBounded (B : Set (E (n+1)))) (hB : Buffer Ω B)
    (hk : 1 ≤ k) (hell : 0 < ell) :
    ∃ C : StructuralConstants (n+1) B, ∃ G : PolynomialGeometryConstants,
    ∃ H : PersistentHistoryConstants (n+1) k, C.support = Y.I.support ∧ ∀ r : ℕ, ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
        ∃ D : Row Y.I J.selected q k hd C G H ell Λ ν r, D.persistent.scaleUnit = 1 ∧ LocalRow D Y.T.core := by
  let T := Y.T
  let D : ℝ := 1
  have hD : 1 ≤ D := le_rfl
  let reg := fun i => Classical.choice (Y.ready.1 i)
  have hs : SubpowerModulus (dilated T.realization q D) := by
    have he : dilated T.realization q D = fullVolumeModulus Y.T.realization q := by
      funext t
      simp only [dilated,D,one_mul,T]
    rw [he]
    exact Y.ready.2.2
  obtain ⟨seed⟩ := enclosedSeedExists (n+1) k hd hk
  obtain ⟨grid⟩ := Centered.located_grid (q := q) T Y.I Y.affine hd hΩ hk seed
    (polynomialInterpolationError q (dilated T.realization q D)) (Centered.local_grids (by omega) Y.I)
  obtain ⟨G,hG⟩ := indexed_volume_rows hd hq J (Y.inside.trans interior_subset) reg hs hΩ hb hB grid hell
  exact ⟨grid.A.structural,G,grid.H,grid.support,hG⟩

theorem prism_table_exists (hd : 2 ≤ n+1) (hq : 1 ≤ q) (J : P.MixedJoins q)
    (Y : RitzPk.FitV9.Tube.Fold.Route.Kit P)
    (hΩ : Ω ≤ B) (hb : Bornology.IsBounded (B : Set (E (n+1))))
    (hB : NodalImage.Buffer Ω B) (hell : 0 < ell) :
    ∃ L : Table Y.I J.selected q hd B ell, ∀ r, (L.row r).persistent.scaleUnit = 1 ∧ LocalRow (L.row r) Y.T.core := by
  choose C G H hC chooseRow using fun s : ℕ =>
    prism_rows_exists (k := s+1) hd hq J Y hΩ hb hB (by omega) hell
  choose row hrow using fun r => chooseRow (Nat.unpair r).1 r _ _
    (demand_pos (Nat.unpair r).2) (slope_gt_one (Nat.unpair r).2)
  exact ⟨⟨hΩ,C,G,H,hC,row⟩,hrow⟩

end RitzPk.Completion.Public.PolynomialHistory.Twin.Scheduled

noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV9.Linked
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Completion Completion.Public Completion.Inputs Completion.Geometry.PersistentReference
open Completion.Public.PolynomialHistory Completion.Public.PolynomialHistory.Twin
open Set Filter MeasureTheory
open scoped Topology NNReal Distributions Classical
variable {n q k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {hd : 2 ≤ n+1} {C : StructuralConstants (n+1) B} {G : PolynomialGeometryConstants}
  {H : PersistentHistoryConstants (n+1) k} {ell ε Λ ν b : ℝ} {K : ℝ≥0}

open QualitativeFlow Presentation Presentation.Refinement
variable {N : ℕ}
open Completion.Geometry Completion.Public.PolynomialHistory.NodalImage
theorem prism_tiled_row {P : BoundaryPresentation Ω q} (A : Data Ω q N) (W : Refinement A P)
    (cov : ∀ σ ∈ A.facets, A.β '' face σ = ⋃ i, ⋃ (_ : (W.part i).σ = σ), physFace P i)
    (Y : RitzPk.FitV9.Tube.Fold.Route.Kit P) {seams : Set (E (n+1))} {r : ℕ}
    (D : Scheduled.Row Y.I seams q k hd C G H ell Λ ν r) (j : ℕ) (σ) (hσ : σ ∈ A.facets) :
    Tiled (D.motion.mesh j) (D.motion.globalHomeomorphism j '' (A.β '' face σ)) := by
  rw [D.same_map, cov σ hσ]
  have he : (D.stages j).domain = (D.family.stage j).trial.D := by
    apply SetLike.ext'
    rw [← D.motion.domainImage, D.same_map]
    rfl
  refine Tiled.move ?_ he (D.actual j)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨h,hx⟩ := mem_iUnion.mp hi
  obtain ⟨c,v,hc,hs⟩ := stage_tiled Y.T (D.raw j) (D.stages j) i _ (mem_image_of_mem _ hx)
  exact ⟨c,v,hc,hs.trans (Set.image_mono (fun _ hy => mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨h,hy⟩⟩))⟩

end RitzPk.FitV9.Linked
end
