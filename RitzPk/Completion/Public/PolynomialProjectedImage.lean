import RitzPk.Completion.Public.RegularClosedImage
import RitzPk.Completion.Public.PolynomialProjectedCharts
import RitzPk.Completion.Public.PolynomialIntrinsicClock
import RitzPk.Completion.Public.VolumeTraceRefinement

/-!
# Return from the projected charts to the same physical domain

Implement the image on the actual closed cells as in the nodal motion.
Here the ambient homeomorphism fixes the entire exterior and the chosen
ambient representatives carry the prescribed top derivative modulus.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentFixed Set Metric MeasureTheory Filter
open scoped Classical NNReal Topology

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : BoundaryPresentation Ω q} {U : FixedRealization Ω}

/-- A fixed-domain intermediate change, before choosing any solution degree. -/
structure ProjectedImage (P : BoundaryPresentation Ω q) (U : FixedRealization Ω) where
  home : E d ≃ₜ E d
  lip : LipschitzWith 2 home
  invLip : LipschitzWith 2 home.symm
  onto : home '' (Ω : Set (E d)) = (Ω : Set (E d))
  fixed : ∀ x ∈ frontier (Ω : Set (E d)), home x = x
  g : Fin U.mesh.n → E d → E d
  jets : ∀ i, FaceJet.Good P q (U.mesh.T i).refCell (g i)
  chart : ∀ i, ∀ ⦃x⦄, x ∈ (U.mesh.T i).refCell → g i x = home ((U.mesh.T i).forward x)

namespace ProjectedImage
variable (X : ProjectedImage P U)

def asRegularImage : RegularImage q U where
  home := X.home
  lip := X.lip
  invLip := X.invLip
  onto := X.onto
  fixed := X.fixed
  g := X.g
  regular i := (X.jets i).regular
  chart := X.chart

def tile (i : Fin U.mesh.n) : MappedCell d :=
  X.asRegularImage.tile i

def raw : MappedMesh Ω :=
  X.asRegularImage.raw

theorem upper (x y : E d) : dist (X.home x) (X.home y) ≤ 2 * dist x y :=
  X.asRegularImage.upper x y

theorem lower (x y : E d) : dist x y ≤ 2 * dist (X.home x) (X.home y) :=
  X.asRegularImage.lower x y

theorem tile_bound (i : Fin U.mesh.n) {L : ℝ}
    (h : ClosedCellBiLipschitz (U.mesh.T i) L) :
    ClosedCellBiLipschitz (X.tile i) (2*L) :=
  X.asRegularImage.tile_bound i h

theorem raw_face (i : Fin U.mesh.n) (s : Finset (Fin (d+1))) :
    X.raw.physicalFace i s = X.home '' U.mesh.physicalFace i s :=
  X.asRegularImage.raw_face i s

theorem frontier_eq :
    X.home '' frontier (Ω : Set (E d)) = frontier (Ω : Set (E d)) :=
  X.asRegularImage.frontier_eq

def rawRealization : FixedRealization Ω :=
  X.asRegularImage.rawRealization

theorem finite_regular (hq : 1 ≤ q) (i : Fin U.mesh.n) :
    Nonempty (RegularCellExtension (X.raw.T i) q) :=
  X.asRegularImage.finite_regular hq i

def trace (Y : BoundaryTraceRefinement P U) : BoundaryTraceRefinement P X.rawRealization where
  count := Y.count
  positive := Y.positive
  cell := Y.cell
  face := Y.face
  facet := Y.facet
  affine := Y.affine
  referenceInside := Y.referenceInside
  wholeTrace := by
    intro a b x hx
    have hfront : (U.mesh.T (Y.cell a b)).forward x ∈ frontier (Ω : Set (E d)) := by
      rw [← P.cover]
      refine mem_iUnion.mpr ⟨a,?_⟩
      rw [← Y.boundaryCover]
      exact mem_iUnion.mpr ⟨b,x,hx,rfl⟩
    change X.g (Y.cell a b) x = _
    rw [X.chart (Y.cell a b)
      (CompatibleNodal.referenceFace_subset U.mesh (Y.cell a b) (Y.face a b) hx),
      X.fixed _ hfront]
    exact Y.wholeTrace a b hx
  boundaryCover := by
    intro a
    change (⋃ b, X.raw.physicalFace (Y.cell a b) (Y.face a b)) = _
    simp only [X.raw_face,← Set.image_iUnion,Y.boundaryCover]
    have hh : P.realization.mesh.physicalFace (P.cell a) (P.face a) ⊆ frontier (Ω : Set (E d)) :=
      FaceJet.wall_subset P a
    have hf : EqOn X.home id (P.realization.mesh.physicalFace (P.cell a) (P.face a)) :=
      fun x hx => X.fixed x (hh hx)
    exact (Set.image_congr hf).trans (Set.image_id _)

theorem reconstruction (hq : 1 ≤ q) (Y : BoundaryTraceRefinement P U)
    (host : ∃ i, X.raw.WholeMapAffine i) :
    ∃ T : ReconstructedBoundaryReference P,
      (∀ i, Nonempty (RegularCellExtension (T.realization.mesh.T i) q)) ∧
      Nonempty (JetTransfer P T.realization) := by
  obtain ⟨i,hi⟩ := host
  obtain ⟨I⟩ := reservoir_of_whole_cell X.rawRealization i hi
  have hcore (j) (hj : ((X.raw.T j).cell ∩ I.reservoir).Nonempty) : X.raw.WholeMapAffine j := by
    by_cases he : j = I.host
    · subst j
      exact I.affine
    obtain ⟨x,hx,hx'⟩ := hj
    exact (Set.disjoint_left.mp (SuppliedNormalized.original_exterior_disjoint_interior
      X.rawRealization I.host j he) hx (I.hostInside hx')).elim
  let T : ReconstructedBoundaryReference P := {
    realization := X.rawRealization
    boundary := X.trace Y
    core := I.reservoir
    coreCompact := I.compact
    coreInterior := I.interior_nonempty
    coreInside := I.inside
    coreAffine := hcore }
  exact ⟨T,X.finite_regular hq,⟨FaceJet.transfer P X.rawRealization X.jets⟩⟩

end ProjectedImage
end RitzPk.Completion.Public.PolynomialHistory
