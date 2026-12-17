import RitzPk.Completion.HighDim.PacketFrameAssembly

/-!
# Recover the canonical slab width without changing the prepared record

The original preparation retained the actual post-shear regions but
forgot the equality of its routed width with `routingSlabWidth`.  The
record below has exactly those same regions, and re-proves its strict
slab estimate from the actual source carriers and normal preservation.
No width equality is inserted as a producer premise and no old record
is changed.  The mesh ambient complex is the actual assembled frame.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim
open Set RitzMain.Analysis.Sobolev RitzMain.Geometry.Collar
open RitzPk.PacketPacking
open scoped Classical

namespace PreparedPacketShear
variable {n k : ℕ} {p : PacketParameters (n+2) k} {G : PacketGeometry p}
  (S : PreparedPacketShear G)

theorem canonical_slab (a : Fin 3) {x : E (n+2)}
    (hx : x ∈ closure (S.routed.region a : Set (E (n+2)))) :
    |p.normalCoordinate x| < p.ratio*routingSlabWidth p.M/4 := by
  rw [S.closed_region_eq a] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  rw [show p.normalCoordinate (S.map y) = p.normalCoordinate y from S.normalFixed y]
  rw [← constantNetwork_original_normal (p := p)]
  exact S.seed.carrier_slab a hy

/-- Same actual regions and contacts, now with the width used by all
canonical compression maps. -/
def canonicalRouted : RoutedNetworks p G where
  slabWidth := routingSlabWidth p.M
  slabWidth_pos := (routingSlabWidth_bounds p.packing_dimension p.packing_large).1
  slabWidth_small := (routingSlabWidth_bounds p.packing_dimension p.packing_large).2
  region := S.routed.region
  regionSubset := S.routed.regionSubset
  connected := S.routed.connected
  positiveVolume := S.routed.positiveVolume
  projectedDisjoint := S.routed.projectedDisjoint
  slab := fun a x hx => S.canonical_slab a hx
  rootContacts := S.routed.rootContacts
  childContacts := S.routed.childContacts

@[simp] theorem canonicalRouted_width :
    S.canonicalRouted.slabWidth=routingSlabWidth p.M := rfl

@[simp] theorem canonicalRouted_region (a : Fin 3) :
    S.canonicalRouted.region a=S.routed.region a := rfl

/-- Rebase the ambient complex on the actual final frame.  The network
complexes, faces, carriers and region witnesses are literally retained. -/
def canonicalNetworks : RoutedNetworkMesh p G S.canonicalRouted where
  ambientComplex := S.frameMesh.complex
  ambientFinite := S.frameMesh.finite_faces
  networkComplex := S.networks.networkComplex
  networkFinite := S.networks.networkFinite
  network_le := by
    intro a
    rw [S.frameMesh_complex]
    exact S.networks.network_le a
  network_space := S.networks.network_space
  region_regularOpen := S.networks.region_regularOpen

end PreparedPacketShear
end RitzPk.Completion.HighDim
