import V09Audit.Favorable
import RitzPk.UnionV9Branches

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace RitzPk.FitV8.Weak.History
open RitzMain.Analysis.Sobolev Completion Completion.Public Completion.Geometry
open Completion.Public.PolynomialHistory Completion.Public.PolynomialHistory.Twin
open Set NodalImage
variable {n q : ℕ} {Ω : TopologicalSpace.Opens (E (n+1))}

/-- Select using the actual supplied volume, without a bound on a trace modulus. -/
theorem volume_windows (hd : 2 ≤ n+1) (hq : 1 ≤ q)
    {P : BoundaryPresentation Ω q} (J : P.MixedJoins q)
    (T : ReconstructedBoundaryReference P)
    (reg : ∀ i, RegularCellExtension (T.realization.mesh.T i) q)
    (good : FavorablePowerWindows (fullVolumeModulus T.realization q)) :
    ∃ (B : TopologicalSpace.Opens (E (n+1))), Ω ≤ B ∧ Bornology.IsBounded (B : Set (E (n+1))) ∧
      ∃ K : Set (E (n+1)), IsCompact K ∧ K ⊆ interior T.core ∧
      ∀ k : ℕ, 1 ≤ k → ∃ (C : StructuralConstants (n+1) B) (G : PolynomialGeometryConstants)
        (H : PersistentHistoryConstants (n+1) k) (b M : ℝ), 0 < M ∧ C.support = K ∧
        ∀ ell Λ ν : ℝ, 0 < ell → 0 < Λ → 1 < ν → Result J T C G H hd b M ell Λ ν := by
  obtain ⟨I,hI⟩ := RegularLocalization.initial_inside (by omega) T.realization T.coreInterior T.coreInside
  have hs := hI.trans interior_subset
  have ha : T.realization.mesh.WholeMapAffine (I.subdivision.parent I.cell) := by
    obtain ⟨x,hx⟩ := I.subdivision.mesh.interiorsNonempty I.cell
    have hx' : x ∈ I.support := interior_subset hx
    exact T.coreAffine _ ⟨x,I.subdivision.physical_subset I.cell hx',hs hx'⟩
  obtain ⟨B,hB,hb,hbuf⟩ := buffer_exists P.realization.mesh.bounded
  refine ⟨B,hB,hb,I.support,I.support_compact,hI,?_⟩
  intro k hk
  obtain ⟨seed⟩ := enclosedSeedExists (n+1) k hd hk
  obtain ⟨U,rate⟩ := Centered.rated_grid (q := q) T I ha hd hB hk seed
    (polynomialInterpolationError q (dilated T.realization q 1)) (Centered.local_grids (by omega) I)
  obtain ⟨Z,hZ⟩ := Run_core_keep_volume hd hq J hs reg hB hb hbuf U rate
  obtain ⟨b,M,hM,hcomp⟩ := compact_sharp hq P.realization.mesh.bounded hd Z.G
  refine ⟨Z.C,Z.G,Z.H,b,M,hM,hZ,?_⟩
  intro ell Λ ν hell hΛ hν
  have hm := fullVolumeModulus_monotone T.realization reg
  obtain ⟨W,hW⟩ := scalar_levels hm hq ((favorable_density_iff_windows_of_monotone hm).mpr good)
    zero_lt_one (charge_pos (ν := ν) Z.H hΛ) Z.H.rho_pos hν Z.first Z.gap
  obtain ⟨F,X,_,_,_,_,_,run,hfix⟩ := Z.make hell hΛ hν W hW
  exact finish J T hq hb hcomp F X run hfix
end RitzPk.FitV8.Weak.History
end
