import RitzPk.Completion.HighDim.PacketPolyhedralMesh
import RitzPk.Completion.HighDim.RoutedTransport
import RitzPk.Completion.HighDim.NodalShear
import RitzPk.Completion.HighDim.ShearDirection
import RitzPk.Completion.HighDim.ShearFacetProjection
import RitzMain.Realization.TransportedHostCollar

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim
open Set RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open scoped Classical

/-- Exactly the finite geometric data stable under the later shear.
The same original routed witness occurs in each closure equality. -/
structure RoutedNetworkMesh {d k : ℕ} (p : PacketParameters d k)
    (P : PacketGeometry p) (R : RoutedNetworks p P) where
  ambientComplex : _root_.Geometry.SimplicialComplex ℝ (E d)
  ambientFinite : ambientComplex.faces.Finite
  networkComplex : Fin 3 → _root_.Geometry.SimplicialComplex ℝ (E d)
  networkFinite : ∀ a, (networkComplex a).faces.Finite
  network_le : ∀ a, networkComplex a ≤ ambientComplex
  network_space : ∀ a, (networkComplex a).space=closure (R.region a : Set (E d))
  region_regularOpen : ∀ a, interior (closure (R.region a : Set (E d)))=
    (R.region a : Set (E d))

namespace RoutedNetworkMesh
variable {d k : ℕ} {p : PacketParameters d k} {P : PacketGeometry p}
  {R : RoutedNetworks p P}

/-- This adapter does not invent a post-shear cubical presentation. -/
def ofTriangulation {n : ℕ} {p : PacketParameters (n+2) k}
    {P : PacketGeometry p} {R : RoutedNetworks p P}
    (T : RoutedNetworkTriangulation p P R) : RoutedNetworkMesh p P R where
  ambientComplex := T.ambientComplex
  ambientFinite := T.ambientFinite
  networkComplex := T.networkComplex
  networkFinite := T.networkFinite
  network_le := T.network_le
  network_space := T.network_space
  region_regularOpen := T.region_regularOpen

variable (T : RoutedNetworkMesh p P R)

theorem network_interior (a : Fin 3) :
    interior (T.networkComplex a).space=(R.region a : Set (E d)) := by
  rw [T.network_space,T.region_regularOpen]

theorem face_interior_inside (a : Fin 3) {s : Finset (E d)}
    (hs : s ∈ (T.networkComplex a).faces) :
    interior (convexHull ℝ (s : Set (E d))) ⊆ (R.region a : Set (E d)) := by
  rw [← T.network_interior a]
  exact interior_mono (_root_.Geometry.SimplicialComplex.convexHull_subset_space hs)

theorem face_contained_full_cell (a : Fin 3) {s : Finset (E d)}
    (hs : s ∈ (T.networkComplex a).faces) :
    ∃ t ∈ (T.networkComplex a).faces, s ⊆ t ∧ t.card=d+1 := by
  obtain ⟨t,ht,hst,hcard⟩ := finite_complex_face_contained_full_face_of_open_closure
    (T.networkComplex a) (T.networkFinite a) (R.region a : Set (E d))
    (R.region a).isOpen (T.network_space a) hs
  exact ⟨t,ht,hst,by simpa [E,finrank_euclideanSpace_fin] using hcard⟩

/-- The exact image network is triangulated by the image of the very
same finite complex. New compatibility fields are all proved from
whole-face affinity and the injectivity of the actual homeomorphism. -/
def transport (F : E d ≃ₜ E d) (S : RoutedNetworks p P)
    (hregion : ∀ a, (S.region a : Set (E d))=F '' (R.region a : Set (E d)))
    (ha : IsFaceAffine T.ambientComplex F) : RoutedNetworkMesh p P S := by
  let K := piecewiseAffineComplexImage T.ambientComplex F F.injective ha
  let N : Fin 3 → _root_.Geometry.SimplicialComplex ℝ (E d) := fun a =>
    piecewiseAffineComplexImage (T.networkComplex a) F F.injective (ha.mono (T.network_le a))
  refine {
    ambientComplex := K
    ambientFinite := piecewiseAffineComplexImage_finite_faces _ _ _ _ T.ambientFinite
    networkComplex := N
    networkFinite := fun a => piecewiseAffineComplexImage_finite_faces _ _ _ _ (T.networkFinite a)
    network_le := fun a => piecewiseAffineComplexImage_mono (T.network_le a) F.injective ha
    network_space := ?_
    region_regularOpen := R.transport_regularOpen F S hregion T.region_regularOpen }
  intro a
  dsimp only [N]
  rw [piecewiseAffineComplexImage_space,T.network_space,hregion a,F.image_closure]

/-- Whole protected boundary subcomplexes stay literally unchanged.
The hypothesis is fixation on the whole carrier, not on an unrelated
list of chosen vertices. -/
theorem transported_boundary_restriction (F : E d ≃ₜ E d)
    (S : RoutedNetworks p P)
    (hregion : ∀ a, (S.region a : Set (E d))=F '' (R.region a : Set (E d)))
    (ha : IsFaceAffine T.ambientComplex F) (B : Set (E d))
    (hfix : EqOn F id B) (a : Fin 3) :
    restrictComplex ((T.transport F S hregion ha).networkComplex a) B=
      restrictComplex (T.networkComplex a) B :=
  restrictComplex_piecewiseAffineComplexImage_of_eqOn_id _ F F.injective
    (ha.mono (T.network_le a)) hfix

/-- The complete hull of each original face is the image hull, which is
needed for nonconvex network containment and whole-cell energy work. -/
theorem transported_face_hull (F : E d ≃ₜ E d)
    (ha : IsFaceAffine T.ambientComplex F) (a : Fin 3)
    {s : Finset (E d)} (hs : s ∈ (T.networkComplex a).faces) :
    convexHull ℝ (s.image F : Set (E d))=F '' convexHull ℝ (s : Set (E d)) :=
  (ha.mono (T.network_le a)).hull_image hs

end RoutedNetworkMesh

theorem routedNetworkMesh_exists {d k : ℕ} (p : PacketParameters d k)
    (P : PacketGeometry p) :
    ∃ R : RoutedNetworks p P, Nonempty (RoutedNetworkMesh p P R) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, d=n+2 := ⟨d-2,by have := p.dimension; omega⟩
  obtain ⟨R,⟨T⟩⟩ := routedNetworkTriangulation_exists p P
  exact ⟨R,⟨RoutedNetworkMesh.ofTriangulation T⟩⟩

end RitzPk.Completion.HighDim
