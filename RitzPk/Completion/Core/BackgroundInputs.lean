import RitzPk.Completion.Core.AffineSelection
import RitzMain.Geometry.TopCellBoundaryLocality
import RitzMain.Realization.AdmissibleRitzBackground

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open RitzMain.Geometry.Collar
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter Metric
open RitzMain.Analysis.ScaleSelection
open scoped Topology
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def backgroundDomain (G : AdmissibleRitzBackground Ω) (m : ℕ) := G.D (G.start + m)

theorem backgroundDomain_inside (G : AdmissibleRitzBackground Ω) (m : ℕ) :
    backgroundDomain G m ≤ Ω := G.inner _ (Nat.le_add_right _ _)

theorem backgroundDomain_bounded (G : AdmissibleRitzBackground Ω)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (m : ℕ) :
    Bornology.IsBounded (backgroundDomain G m : Set (E d)) :=
  hΩ.subset (backgroundDomain_inside G m)

structure PreservingBackgroundSupply (G : AdmissibleRitzBackground Ω)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (k : ℕ) where
  data : AffineSupplyData Ω (backgroundDomain G) (backgroundDomain_bounded G hΩ) k
  nonempty : ∀ m, data.start ≤ m → (backgroundDomain G m : Set (E d)).Nonempty
  contact : ∀ m (hm : data.start ≤ m) J,
    topCellBoundaryContactFaces d (backgroundDomain G m : Set (E d))
      (data.supply.complete m hm J).mesh.complex =
    topCellBoundaryContactFaces d (backgroundDomain G m : Set (E d))
      (G.mesh (G.start+m) (Nat.le_add_right _ _)).complex

end RitzPk.Completion
