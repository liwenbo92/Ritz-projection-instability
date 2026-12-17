import RitzPk.Completion.HighDim.PacketCompressionBlueprint

/-!
# Actual packet placement, routed regions and the common material mesh

This decomposition exposes the geometric construction rather than
assuming its final output in the spectral theorem. Polyline separation,
positive-volume thickening, full port bases and the final shear are
separate from finite-dimensional normal-gap algebra.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators ENNReal

variable {d k : ℕ} (p : PacketParameters d k)

/-- The outside root routes are explicit even in tangential dimension
two. No generic path-avoidance argument, invalid in that dimension, is
substituted for the source's right/left detours. -/
theorem routedNetworks_exists (P : PacketGeometry p) : Nonempty (RoutedNetworks p P) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, d=n+2 := ⟨d-2,by have := p.dimension; omega⟩
  exact routedNetworks_constructed p P

/-- Link the final routed witness to the actual material mesh. This
link fixes tangential projection and true boundary points; it is not the
facet-repair shear. The source repair shear changes tangential coordinates.
The supported construction selects the routed witness after that actual
shear and may then use the identity for this subsequent link. -/
structure MaterialRealization (P : PacketGeometry p) (R : RoutedNetworks p P) where
  material : MaterialGeometry d k p
  parent_eq : material.G.parent = P.parent
  frame_eq : material.G.frame = P.frame
  shear : E d ≃ₜ E d
  tangentialFixed : ∀ x, p.tangentialProjection (shear x) = p.tangentialProjection x
  trueBoundaryFixed : ∀ x,
    x ∈ frontier (P.parent : Set (E d)) ∪
      ⋃ j, (P.child j).apply '' frontier (P.parent : Set (E d)) → shear x = x
  regionImage : ∀ a,
    interior (⋃ i ∈ material.network a, material.G.cells i) = shear '' (R.region a : Set (E d))
  slabWidth_eq : material.slabWidth = R.slabWidth
  compression : CompressionBlueprint material

theorem materialRealization_exists (P : PacketGeometry p) :
    ∃ R : RoutedNetworks p P, Nonempty (MaterialRealization p P R) := by

  obtain ⟨n,rfl⟩ : ∃ n : ℕ, d=n+2 := ⟨d-2,by have := p.dimension; omega⟩
  obtain ⟨S⟩ := preparedPacketShear_exists P
  obtain ⟨C⟩ := S.mesh.completedPacketCollar_exists
  refine ⟨S.canonicalRouted,⟨{
    material := S.material C
    parent_eq := rfl
    frame_eq := rfl
    shear := Homeomorph.refl (E (n+2))
    tangentialFixed := fun _ => rfl
    trueBoundaryFixed := fun _ _ => rfl
    regionImage := ?_
    slabWidth_eq := S.material_width C
    compression := S.compressionBlueprint C }⟩⟩
  intro a
  change interior (⋃ i ∈ (S.material C).network a,(S.material C).G.cells i)=
    id '' (S.canonicalRouted.region a : Set (E (n+2)))
  rw [Set.image_id]
  exact S.material_region C a

/-- The public material-geometry producer now composes named geometric
leaves. Its proof has no independent assumed geometry or expansion input. -/
theorem materialGeometry_exists (d k : ℕ) (p : PacketParameters d k) :
    Nonempty (MaterialGeometry d k p) := by
  obtain ⟨P⟩ := packetGeometry_exists p
  obtain ⟨R,⟨M⟩⟩ := materialRealization_exists p P
  exact ⟨M.material⟩

/-- The prepared compression data is retained rather than discarded
when the geometric construction is passed to the spectral branch. -/
theorem preparedMaterial_exists (d k : ℕ) (p : PacketParameters d k) :
    ∃ Q : MaterialGeometry d k p, Nonempty (CompressionBlueprint Q) := by
  obtain ⟨P⟩ := packetGeometry_exists p
  obtain ⟨R,⟨M⟩⟩ := materialRealization_exists p P
  exact ⟨M.material, ⟨M.compression⟩⟩

end RitzPk.Completion.HighDim
