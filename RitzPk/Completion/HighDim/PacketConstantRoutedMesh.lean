import RitzPk.Completion.HighDim.PacketConstantPhysicalTrial
import RitzPk.Completion.HighDim.NetworkMeshTransport

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim
open Set MeasureTheory RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.Collar RitzPk.PacketPacking
open RitzPk.Completion.PolyhedralNeighborhoods
open scoped Classical Topology

variable {n k : ℕ} {p : PacketParameters (n+2) k} (G : PacketGeometry p)
  {P : NetworkTrialPatches p.packing_dimension p.packing_large p.packingStage}
  {Q : CubicalRoutingSeed p.packing_dimension p.packing_large p.packingStage}
  {A : Z n} {a₀ r₀ ε : ℝ}
  {extra : Finset (AffineExpressions.Form (Ambient n) × AffineExpressions.Form (Ambient n))}
  (T : ConstantNetworkMesh P Q A a₀ r₀ extra ε)

theorem constantNetwork_physicalDomain_eq :
    (T.physicalDomain : Set (E (n+2)))=(G.frame : Set (E (n+2))) := by
  apply (coordHomeomorph n).injective.image_injective
  rw [G.frame_split_image]
  change (coordHomeomorph n) '' ((coordHomeomorph n).symm ''
    packetFrameProduct p.packing_dimension p.packing_large)=_
  simp only [Set.image_image,Function.comp_def,
    (coordHomeomorph n).apply_symm_apply]
  exact Set.image_id _

theorem constantNetwork_boundary_fixed_of_trueBoundary
    (F : E (n+2) → E (n+2)) (hfix : EqOn F id T.physicalBoundary.space) :
    ∀ x, x ∈ frontier (G.parent : Set (E (n+2))) ∪
      ⋃ j, (G.child j).apply '' frontier (G.parent : Set (E (n+2))) → F x=x := by
  intro x hx
  apply hfix
  rw [T.physicalBoundary_space,constantNetwork_physicalDomain_eq G T]
  have hsplit : (coordHomeomorph n) x ∈
      frontier (packetFrameProduct p.packing_dimension p.packing_large) := by
    rw [frontier_packetFrameProduct p.packing_dimension p.packing_large]
    rcases hx with hroot|hchild
    · exact Or.inl (G.frontier_split_mem hroot)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hchild
      apply Or.inr
      refine mem_iUnion.mpr ⟨p.packingChildEquiv j,?_⟩
      rw [← G.child_frontier_split_image j]
      exact ⟨x,hj,rfl⟩
  have hi : (coordHomeomorph n) x ∈
      (coordHomeomorph n) '' frontier (G.frame : Set (E (n+2))) := by
    rw [(coordHomeomorph n).image_frontier,G.frame_split_image]
    exact hsplit
  obtain ⟨y,hy,he⟩ := hi
  simpa only [(coordHomeomorph n).injective he] using hy

theorem constantNetwork_original_normal (x : E (n+2)) :
    sourcePhysicalNormal n x=p.normalCoordinate x := by
  have h := p.normal_join ((coordHomeomorph n) x)
  rw [(coordHomeomorph n).symm_apply_apply] at h
  exact h.symm

/-- All original routed-network fields are outputs of the original
constructor applied to the newly adapted finite seed.  Its network mesh
is now the literal restriction of the one constant-trial frame. -/
theorem constantNetwork_original_routed_mesh :
    ∃ R : RoutedNetworks p G, ∃ N : RoutedNetworkMesh p G R,
      N.ambientComplex=T.physicalFrame ∧
      (∀ a, closure (R.region a : Set (E (n+2)))=T.physicalCarrier a) ∧
      (∀ a, N.networkComplex a=sourcePhysicalComplex
        (hullRestriction T.frame (Q.carrier a))) := by
  obtain ⟨R,hR⟩ := routedNetworks_of_cubicalSeed p G Q
  let N : Fin 3 → _root_.Geometry.SimplicialComplex ℝ (E (n+2)) :=
    fun a => sourcePhysicalComplex (hullRestriction T.frame (Q.carrier a))
  have hregion (a : Fin 3) : (R.region a : Set (E (n+2)))=
      (coordHomeomorph n).symm '' Q.region a := by
    apply (coordHomeomorph n).injective.image_injective
    rw [hR a]
    simp only [Set.image_image,Function.comp_def,
      (coordHomeomorph n).apply_symm_apply]
    exact (Set.image_id _).symm
  have hclosure (a : Fin 3) : closure (R.region a : Set (E (n+2)))=
      T.physicalCarrier a := by
    rw [hregion a,← (coordHomeomorph n).symm.image_closure,Q.closure_region a,
      T.physicalCarrier_image]
  have hspace (a : Fin 3) : (N a).space=closure (R.region a : Set (E (n+2))) := by
    dsimp only [N]
    rw [sourcePhysicalComplex,simplicialComplexAffineImage_space,T.network_space a,
      Q.closure_region a,hclosure a,T.physicalCarrier_image]
    rfl
  refine ⟨R,{
    ambientComplex := T.physicalFrame
    ambientFinite := T.physicalFrame_finite
    networkComplex := N
    networkFinite := fun a => simplicialComplexAffineImage_finite_faces
      (hullRestriction T.frame (Q.carrier a)) (joinCoordinateAffine n)
      (joinCoordinateAffine_injective n) (T.network_finite a)
    network_le := ?_
    network_space := hspace
    region_regularOpen := ?_ },rfl,hclosure,fun _ => rfl⟩
  · intro a s hs
    obtain ⟨t,ht,he⟩ := hs
    exact ⟨t,ht.1,he⟩
  · intro a
    apply (coordHomeomorph n).injective.image_injective
    simp only [(coordHomeomorph n).image_interior,(coordHomeomorph n).image_closure,
      hR a,Q.region_regularOpen a]

/-- Whole constant neighborhoods, not individual chosen nodal values,
protect the disjoint projected closures after the actual shear. -/
theorem constantNetwork_sheared_projection_disjoint
    (hQ : ∀ a, Prod.fst '' Q.carrier a ⊆ P.flat a)
    (R : RoutedNetworks p G)
    (hclosure : ∀ a, closure (R.region a : Set (E (n+2)))=T.physicalCarrier a)
    (F : E (n+2) ≃ₜ E (n+2))
    (hU : ∀ a, F '' P.physicalConstantOpen a=P.physicalConstantOpen a) :
    Pairwise (fun a b => Disjoint
      (p.tangentialProjection '' closure (F '' (R.region a : Set (E (n+2)))))
      (p.tangentialProjection '' closure (F '' (R.region b : Set (E (n+2)))))) := by
  have hflat (a : Fin 3) {x : E (n+2)}
      (hx : x ∈ closure (F '' (R.region a : Set (E (n+2))))) :
      (splitCoord n x).1 ∈ P.flat a := by
    rw [← F.image_closure,hclosure a] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    have hyU : y ∈ P.physicalConstantOpen a := P.carrier_subset_constantOpen Q hQ a hy
    have hFy : F y ∈ P.physicalConstantOpen a := by
      rw [← hU a]
      exact ⟨y,hyU,rfl⟩
    exact hFy.1
  intro a b hab
  apply Set.disjoint_left.mpr
  rintro z ⟨x,hx,hxz⟩ ⟨y,hy,hyz⟩
  have he := p.split_first_eq_of_projection_eq (hxz.trans hyz.symm)
  exact Set.disjoint_left.mp (P.flat_disjoint hab) (hflat a hx)
    (he.symm ▸ hflat b hy)

/-- Rebuild the unchanged original record on actual image regions.
The complete port contacts, Euclidean positive volume, slab and frame
inclusion are all proved; separation is supplied by the preceding
constructed neighborhood argument. -/
theorem constantNetwork_sheared_routed_exists
    (hQ : ∀ a, Prod.fst '' Q.carrier a ⊆ P.flat a)
    (R : RoutedNetworks p G)
    (hclosure : ∀ a, closure (R.region a : Set (E (n+2)))=T.physicalCarrier a)
    (F : E (n+2) ≃ₜ E (n+2))
    (hframe : F '' (T.physicalDomain : Set (E (n+2)))=
      (T.physicalDomain : Set (E (n+2))))
    (hboundary : EqOn F id T.physicalBoundary.space)
    (hnormal : ∀ x, sourcePhysicalNormal n (F x)=sourcePhysicalNormal n x)
    (hU : ∀ a, F '' P.physicalConstantOpen a=P.physicalConstantOpen a) :
    ∃ S : RoutedNetworks p G, S.slabWidth=R.slabWidth ∧
      ∀ a, (S.region a : Set (E (n+2)))=F '' (R.region a : Set (E (n+2))) := by
  let U : Fin 3 → TopologicalSpace.Opens (E (n+2)) := fun a =>
    ⟨F '' (R.region a : Set (E (n+2))),F.isOpenMap _ (R.region a).isOpen⟩
  have hconn (a : Fin 3) : IsConnected (U a : Set (E (n+2))) :=
    (R.connected a).image F F.continuous.continuousOn
  have hfix := constantNetwork_boundary_fixed_of_trueBoundary G T F hboundary
  have hframeG : F '' (G.frame : Set (E (n+2)))=(G.frame : Set (E (n+2))) := by
    simpa only [constantNetwork_physicalDomain_eq G T] using hframe
  refine ⟨{
    slabWidth := R.slabWidth
    slabWidth_pos := R.slabWidth_pos
    slabWidth_small := R.slabWidth_small
    region := U
    regionSubset := ?_
    connected := hconn
    positiveVolume := fun a => (U a).isOpen.measure_pos volume (hconn a).1
    projectedDisjoint := constantNetwork_sheared_projection_disjoint G T hQ R hclosure F hU
    slab := ?_
    rootContacts := ?_
    childContacts := ?_ },rfl,fun _ => rfl⟩
  · intro a x hx
    obtain ⟨y,hy,rfl⟩ := hx
    change F y ∈ (G.frame : Set (E (n+2)))
    rw [← hframeG]
    exact ⟨y,R.regionSubset a hy,rfl⟩
  · intro a x hx
    change x ∈ closure (F '' (R.region a : Set (E (n+2)))) at hx
    rw [← F.image_closure] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    have hn : p.normalCoordinate (F y)=p.normalCoordinate y := by
      simpa only [constantNetwork_original_normal (p := p)] using hnormal y
    rw [hn]
    exact R.slab a y hy
  · intro a
    change closure (F '' (R.region a : Set (E (n+2)))) ∩
      frontier (G.parent : Set (E (n+2)))=_
    rw [closure_image_contact_fixed F _ _ (fun x hx => hfix x (Or.inl hx))]
    exact R.rootContacts a
  · intro a j
    change closure (F '' (R.region a : Set (E (n+2)))) ∩
      ((G.child j).apply '' frontier (G.parent : Set (E (n+2))))=_
    rw [closure_image_contact_fixed F _ _
      (fun x hx => hfix x (Or.inr (mem_iUnion.mpr ⟨j,hx⟩)))]
    exact R.childContacts a j

end RitzPk.Completion.HighDim
