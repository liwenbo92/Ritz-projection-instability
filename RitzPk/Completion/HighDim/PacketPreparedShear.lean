import RitzPk.Completion.HighDim.PacketShearedCompression

/-!
# Constructed packet mesh with simultaneous facet repair and compression

This packet is produced unconditionally at the original high-dimensional
packet hypotheses.  It retains one actual profile, routing seed, common
cap/frame/inner-collar mesh and boundary-fixed nodal shear.  Every h uses
that same final frame, while the cap and collar are the original matching
complexes.  The full projected-facet conclusion and canonical-compression
affinity are simultaneous outputs.  No refinement follows the shear.
The protected outer shell and final physical material record are separate.
-/
noncomputable section
set_option autoImplicit false
open scoped NNReal

namespace RitzPk.Completion.HighDim
open Set RitzMain.Analysis.Sobolev RitzMain.Geometry.Collar
open RitzPk.PacketPacking
open scoped Classical

variable {n k : ℕ} {p : PacketParameters (n+2) k}

/-- An actual intermediate produced below.  It contains neither a
spectral conclusion nor a completed `MaterialGeometry` premise. -/
structure PreparedPacketShear (G : PacketGeometry p) where
  patches : NetworkTrialPatches p.packing_dimension p.packing_large p.packingStage
  seed : CubicalRoutingSeed p.packing_dimension p.packing_large p.packingStage
  carrier_flat : ∀ a, Prod.fst '' seed.carrier a ⊆ patches.flat a
  mesh : ConstantNetworkMesh patches seed (parentWidth n p.M)
    (routingSlabWidth p.M) 1 ∅ (centralStarDiameter p.M)
  L : ℝ≥0
  coefficientLip : LipschitzWith L
    (NodalShear.coefficient mesh.physicalFrame (sourcePhysicalNormal n)
      (⋃ a, mesh.physicalCarrier a))
  vector : Z n
  small : L*‖physicalShearVector vector‖₊ < 1
  faceAffine : IsFaceAffine mesh.physicalFrame
    (LocalizedShear.homeomorph
      (NodalShear.coefficient mesh.physicalFrame (sourcePhysicalNormal n)
        (⋃ a, mesh.physicalCarrier a)) (physicalShearVector vector) coefficientLip small)
  boundaryFixed :
    let F := LocalizedShear.homeomorph
      (NodalShear.coefficient mesh.physicalFrame (sourcePhysicalNormal n)
        (⋃ a, mesh.physicalCarrier a)) (physicalShearVector vector) coefficientLip small
    EqOn F id mesh.physicalBoundary.space
  frameImage :
    let F := LocalizedShear.homeomorph
      (NodalShear.coefficient mesh.physicalFrame (sourcePhysicalNormal n)
        (⋃ a, mesh.physicalCarrier a)) (physicalShearVector vector) coefficientLip small
    F '' (mesh.physicalDomain : Set (E (n+2)))=(mesh.physicalDomain : Set (E (n+2)))
  normalFixed :
    let F := LocalizedShear.homeomorph
      (NodalShear.coefficient mesh.physicalFrame (sourcePhysicalNormal n)
        (⋃ a, mesh.physicalCarrier a)) (physicalShearVector vector) coefficientLip small
    ∀ x, p.normalCoordinate (F x)=p.normalCoordinate x
  constantOpenImage :
    let F := LocalizedShear.homeomorph
      (NodalShear.coefficient mesh.physicalFrame (sourcePhysicalNormal n)
        (⋃ a, mesh.physicalCarrier a)) (physicalShearVector vector) coefficientLip small
    ∀ a, F '' patches.physicalConstantOpen a=patches.physicalConstantOpen a
  trialInvariant :
    let F := LocalizedShear.homeomorph
      (NodalShear.coefficient mesh.physicalFrame (sourcePhysicalNormal n)
        (⋃ a, mesh.physicalCarrier a)) (physicalShearVector vector) coefficientLip small
    patches.physicalFull ∘ F=patches.physicalFull ∧
      patches.physicalFull ∘ F.symm=patches.physicalFull
  routed : RoutedNetworks p G
  networks : RoutedNetworkMesh p G routed
  ambient_eq :
    let F := LocalizedShear.homeomorph
      (NodalShear.coefficient mesh.physicalFrame (sourcePhysicalNormal n)
        (⋃ a, mesh.physicalCarrier a)) (physicalShearVector vector) coefficientLip small
    networks.ambientComplex=piecewiseAffineComplexImage mesh.physicalFrame F F.injective faceAffine
  region_eq :
    let F := LocalizedShear.homeomorph
      (NodalShear.coefficient mesh.physicalFrame (sourcePhysicalNormal n)
        (⋃ a, mesh.physicalCarrier a)) (physicalShearVector vector) coefficientLip small
    ∀ a, (routed.region a : Set (E (n+2)))=F '' interior (mesh.physicalCarrier a)
  facetProjection : ∀ a f, f ∈ (networks.networkComplex a).faces → f.card=n+2 →
    (interior (p.tangentialProjection '' convexHull ℝ (f : Set (E (n+2))))).Nonempty
  compressionAffine : ∀ (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1),
    IsFaceAffine networks.ambientComplex
      (packetPhysicalCompression p.packing_dimension p.packing_large
        (routingSlabWidth p.M) 1 h (routingSlabWidth_bounds p.packing_dimension p.packing_large).1
        (by norm_num) hh hh')

namespace PreparedPacketShear
variable {G : PacketGeometry p} (S : PreparedPacketShear G)

def map : E (n+2) ≃ₜ E (n+2) :=
  LocalizedShear.homeomorph
    (NodalShear.coefficient S.mesh.physicalFrame (sourcePhysicalNormal n)
      (⋃ a, S.mesh.physicalCarrier a)) (physicalShearVector S.vector) S.coefficientLip S.small

theorem source_normal_fixed (x : E (n+2)) :
    sourcePhysicalNormal n (S.map x)=sourcePhysicalNormal n x := by
  simp only [constantNetwork_original_normal (p := p)]
  exact S.normalFixed x

theorem trueBoundary_fixed (x : E (n+2))
    (hx : x ∈ frontier (G.parent : Set (E (n+2))) ∪
      ⋃ i, (G.child i).apply '' frontier (G.parent : Set (E (n+2)))) : S.map x=x :=
  constantNetwork_boundary_fixed_of_trueBoundary G S.mesh S.map S.boundaryFixed x hx

/-- The actual carrier is retained under the shear, including every
boundary port and the complete image network simplices. -/
theorem closed_region_eq (a : Fin 3) :
    closure (S.routed.region a : Set (E (n+2)))=S.map '' S.mesh.physicalCarrier a := by
  have himage : (S.routed.region a : Set (E (n+2))) =
      S.map '' interior (S.mesh.physicalCarrier a) := S.region_eq a
  rw [himage,← S.map.image_closure]
  have hreg : closure (interior (S.mesh.physicalCarrier a))=S.mesh.physicalCarrier a := by
    rw [S.mesh.physicalCarrier_image,← (coordHomeomorph n).symm.image_interior,
      ← (coordHomeomorph n).symm.image_closure]
    rw [← S.seed.closure_region a,S.seed.region_regularOpen a]
  exact congrArg (fun U => S.map '' U) hreg

/-- The thin compression formula is valid on every actual whole network
face of the final image complex. -/
theorem thin_compression (a : Fin 3) {s : Finset (E (n+2))}
    (hs : s ∈ (S.networks.networkComplex a).faces)
    (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1) {x : E (n+2)}
    (hx : x ∈ convexHull ℝ (s : Set (E (n+2)))) :
    packetPhysicalCompression p.packing_dimension p.packing_large
      (routingSlabWidth p.M) 1 h (routingSlabWidth_bounds p.packing_dimension p.packing_large).1
      (by norm_num) hh hh' x=
      RitzPk.Completion.coordinateCompressionLinear (Fin.last (n+1)) h x := by
  apply S.mesh.physicalCompression_on_image_carrier S.map S.frameImage
    S.source_normal_fixed a h (by norm_num) hh hh'
  rw [← S.closed_region_eq a,← S.networks.network_space a]
  exact (S.networks.networkComplex a).convexHull_subset_space hs hx

/-- Terminal cap modes use the original separate cap mesh.  Transporting
the frame does not require transporting an overlapping cap interior. -/
theorem cap_compressionAffine (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1) :
    IsFaceAffine (sourcePhysicalComplex S.mesh.cap)
      (packetPhysicalCompression p.packing_dimension p.packing_large
        (routingSlabWidth p.M) 1 h (routingSlabWidth_bounds p.packing_dimension p.packing_large).1
        (by norm_num) hh hh') :=
  S.mesh.physicalCompression_cap_faceAffine h
    (routingSlabWidth_bounds p.packing_dimension p.packing_large).1 (by norm_num) hh hh'

theorem innerCollar_compressionAffine (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1) :
    IsFaceAffine (sourcePhysicalComplex S.mesh.collar)
      (packetPhysicalCompression p.packing_dimension p.packing_large
        (routingSlabWidth p.M) 1 h (routingSlabWidth_bounds p.packing_dimension p.packing_large).1
        (by norm_num) hh hh') :=
  S.mesh.physicalCompression_collar_faceAffine h
    (routingSlabWidth_bounds p.packing_dimension p.packing_large).1 (by norm_num) hh hh'

end PreparedPacketShear

/-- All choices precede h.  The original facet-avoidance construction is
applied only once, after the diameter margin has already been enforced. -/
theorem preparedPacketShear_exists (G : PacketGeometry p) : Nonempty (PreparedPacketShear G) := by
  obtain ⟨P,Q,hQ,⟨T⟩⟩ := constant_network_geometry_exists
    p.packing_dimension p.packing_large p.packingStage (parentWidth n p.M)
    (routingSlabWidth p.M) 1 ∅ (centralStarDiameter_pos p.packing_dimension p.packing_large)
  obtain ⟨L,hLip,v,_hv,hsmall,ha,hfix,hframe,hnormal,hU,hforward,hinverse,
    R,N,hambient,hregion,hfacets⟩ :=
    constantNetwork_actual_facet_shear G T hQ (ρ := 1) (by norm_num)
  let F := LocalizedShear.homeomorph
    (NodalShear.coefficient T.physicalFrame (sourcePhysicalNormal n)
      (⋃ a, T.physicalCarrier a)) (physicalShearVector v) hLip hsmall
  have hn : ∀ x, sourcePhysicalNormal n (F x)=sourcePhysicalNormal n x := by
    intro x
    simpa only [constantNetwork_original_normal (p := p)] using hnormal x
  refine ⟨{
    patches := P, seed := Q, carrier_flat := hQ, mesh := T
    L := L, coefficientLip := hLip, vector := v, small := hsmall
    faceAffine := ha, boundaryFixed := hfix, frameImage := hframe, normalFixed := hnormal
    constantOpenImage := hU, trialInvariant := ⟨hforward,hinverse⟩
    routed := R, networks := N, ambient_eq := hambient, region_eq := hregion
    facetProjection := hfacets, compressionAffine := ?_ }⟩
  intro h hh hh'
  rw [hambient]
  exact T.physicalCompression_on_sheared_frame le_rfl hLip (physicalShearVector v)
    hsmall ha hframe hn h (by norm_num) hh hh'

end RitzPk.Completion.HighDim
