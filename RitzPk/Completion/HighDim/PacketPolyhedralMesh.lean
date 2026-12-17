import RitzPk.Completion.HighDim.PacketPolyhedralRegions
import RitzMain.Geometry.SimplicialComplexAffineTransport
import RitzMain.Geometry.FiniteDomainComplexPurity

noncomputable section
set_option autoImplicit false

namespace RitzPk.PacketPacking
open RitzMain.Analysis.Sobolev

/-- The existing coordinate homeomorphism is also linear. This is not
a norm-isometry assertion between the product norm and Euclidean norm. -/
def coordLinearEquiv (n : ℕ) : E (n+2) ≃ₗ[ℝ] Ambient n where
  toFun := splitCoord n
  invFun := joinCoord n
  left_inv := join_split n
  right_inv := split_join n
  map_add' x y := by
    apply Prod.ext
    · funext j
      rfl
    · rfl
  map_smul' a x := by
    apply Prod.ext
    · funext j
      rfl
    · rfl

def joinCoordinateAffine (n : ℕ) : Ambient n →ᵃ[ℝ] E (n+2) :=
  (coordLinearEquiv n).symm.toAffineMap

@[simp] theorem joinCoordinateAffine_apply (n : ℕ) (x : Ambient n) :
    joinCoordinateAffine n x=(coordHomeomorph n).symm x := rfl

theorem joinCoordinateAffine_injective (n : ℕ) :
    Function.Injective (joinCoordinateAffine n) := (coordLinearEquiv n).symm.injective

end RitzPk.PacketPacking

namespace RitzPk.Completion.HighDim
open Set RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzPk.PacketPacking RitzPk.Completion.PolyhedralNeighborhoods
open scoped Topology Classical

variable {n k : ℕ}

theorem routedNetworks_of_cubicalSeed (p : PacketParameters (n+2) k)
    (P : PacketGeometry p)
    (Q : CubicalRoutingSeed p.packing_dimension p.packing_large p.packingStage) :
    ∃ R : RoutedNetworks p P, ∀ a,
      (coordHomeomorph n) '' (R.region a : Set (E (n+2)))=Q.region a := by
  apply routedNetworks_of_product_with_regions p P (routingSlabWidth p.M)
    (routingSlabWidth_bounds p.packing_dimension p.packing_large).1
    (routingSlabWidth_bounds p.packing_dimension p.packing_large).2
    Q.region Q.region_open Q.region_connected Q.region_inside
    Q.regions_closure_projected_disjoint
  · intro a x hx
    rw [Q.closure_region a] at hx
    exact Q.carrier_slab a hx
  · exact Q.region_root_contacts
  · intro a j
    simpa only [p.packingStage_eq] using Q.region_child_contacts a (p.packingChildEquiv j)

/-- A finite compatible network triangulation, deliberately separate
from the stronger `MaterialRealization` contract. All fields are outputs
of the construction below. In particular the finite skeleton choices
and their exact relation to the original Euclidean regions are retained. -/
structure RoutedNetworkTriangulation (p : PacketParameters (n+2) k)
    (P : PacketGeometry p) (R : RoutedNetworks p P) where
  cubeSeed : CubicalRoutingSeed p.packing_dimension p.packing_large p.packingStage
  region_image : ∀ a, (coordHomeomorph n) '' (R.region a : Set (E (n+2)))=cubeSeed.region a
  ambientComplex : _root_.Geometry.SimplicialComplex ℝ (E (n+2))
  ambientFinite : ambientComplex.faces.Finite
  networkComplex : Fin 3 → _root_.Geometry.SimplicialComplex ℝ (E (n+2))
  networkFinite : ∀ a, (networkComplex a).faces.Finite
  network_le : ∀ a, networkComplex a ≤ ambientComplex
  network_space : ∀ a, (networkComplex a).space=closure (R.region a : Set (E (n+2)))
  region_regularOpen : ∀ a,
    interior (closure (R.region a : Set (E (n+2))))=(R.region a : Set (E (n+2)))

namespace RoutedNetworkTriangulation
variable {p : PacketParameters (n+2) k} {P : PacketGeometry p} {R : RoutedNetworks p P}
  (T : RoutedNetworkTriangulation p P R)

theorem network_interior (a : Fin 3) :
    interior (T.networkComplex a).space=(R.region a : Set (E (n+2))) := by
  rw [T.network_space,T.region_regularOpen]

theorem face_interior_inside (a : Fin 3) {s : Finset (E (n+2))}
    (hs : s ∈ (T.networkComplex a).faces) :
    interior (convexHull ℝ (s : Set (E (n+2)))) ⊆ (R.region a : Set (E (n+2))) := by
  rw [← T.network_interior a]
  exact interior_mono (_root_.Geometry.SimplicialComplex.convexHull_subset_space hs)

/-- Purity comes from the already verified finite-complex theorem and
the actual open-closure carrier equality, not from a new mesh premise. -/
theorem face_contained_full_cell (a : Fin 3) {s : Finset (E (n+2))}
    (hs : s ∈ (T.networkComplex a).faces) :
    ∃ t ∈ (T.networkComplex a).faces, s ⊆ t ∧ t.card=(n+2)+1 := by
  obtain ⟨t,ht,hst,hcard⟩ := finite_complex_face_contained_full_face_of_open_closure
    (T.networkComplex a) (T.networkFinite a) (R.region a : Set (E (n+2)))
    (R.region a).isOpen (T.network_space a) hs
  exact ⟨t,ht,hst,by simpa [E,finrank_euclideanSpace_fin] using hcard⟩

end RoutedNetworkTriangulation

/-- Joint production of the original routed witness and actual finite
network meshes. It retains the original packet assumptions for every k;
it neither starts from an arbitrary open routed witness nor assumes a
mesh/shear/compression realization of the output. -/
theorem routedNetworkTriangulation_exists (p : PacketParameters (n+2) k)
    (P : PacketGeometry p) :
    ∃ R : RoutedNetworks p P, Nonempty (RoutedNetworkTriangulation p P R) := by
  obtain ⟨Q⟩ := cubicalRoutingSeed_exists p.packing_dimension p.packing_large p.packingStage
  obtain ⟨R,hR⟩ := routedNetworks_of_cubicalSeed p P Q
  obtain ⟨L,hLf,hcover,hfinite⟩ := Q.common_triangulation_exists
  let f := joinCoordinateAffine n
  have hf : Function.Injective f := joinCoordinateAffine_injective n
  let K := simplicialComplexAffineImage L f hf
  let N : Fin 3 → _root_.Geometry.SimplicialComplex ℝ (E (n+2)) := fun a =>
    simplicialComplexAffineImage (hullRestriction L (Q.carrier a)) f hf
  have hregion (a : Fin 3) : (R.region a : Set (E (n+2)))=
      (coordHomeomorph n).symm '' Q.region a := by
    apply (coordHomeomorph n).injective.image_injective
    rw [hR a]
    simp only [Set.image_image,Function.comp_def,
      (coordHomeomorph n).apply_symm_apply]
    exact (Set.image_id _).symm
  have hspace (a : Fin 3) : (N a).space=closure (R.region a : Set (E (n+2))) := by
    dsimp only [N]
    rw [simplicialComplexAffineImage_space,hcover a,hregion a,
      ← (coordHomeomorph n).symm.image_closure,Q.closure_region a]
    rfl
  refine ⟨R,⟨{
    cubeSeed := Q
    region_image := hR
    ambientComplex := K
    ambientFinite := simplicialComplexAffineImage_finite_faces L f hf hLf
    networkComplex := N
    networkFinite := fun a => simplicialComplexAffineImage_finite_faces
      (hullRestriction L (Q.carrier a)) f hf (hfinite a)
    network_le := ?_
    network_space := hspace
    region_regularOpen := ?_ }⟩⟩
  · intro a s hs
    obtain ⟨t,ht,he⟩ := hs
    exact ⟨t,ht.1,he⟩
  · intro a
    apply (coordHomeomorph n).injective.image_injective
    simp only [(coordHomeomorph n).image_interior,(coordHomeomorph n).image_closure,
      hR a,Q.region_regularOpen a]

end RitzPk.Completion.HighDim
