import RitzPk.Completion.HighDim.PacketMaterialAssembly
import RitzPk.Completion.HighDim.Compression

/-!
# The original indexed compression blueprint on the constructed material

The canonical fibre map is used directly in physical Euclidean
coordinates.  Its radius is allowed to vary in the parent.  Whole-parent
invariance, whole-child invariance and the separately proved
whole-frontier child conjugacy are retained exactly.  All meshes,
networks, the trial and the enclosing simplex were chosen before h.
Every original CompressionBlueprint field is constructed below.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim
open Set RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzPk.PacketPacking RitzPk.Completion
open scoped Classical

namespace PacketParameters
variable {n k : ℕ} (p : PacketParameters (n+2) k)

def canonicalCompression (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1) :
    E (n+2) ≃ₜ E (n+2) :=
  packetPhysicalCompression p.packing_dimension p.packing_large
    (routingSlabWidth p.M) 1 h
    (routingSlabWidth_bounds p.packing_dimension p.packing_large).1
    (by norm_num) hh hh'

theorem canonicalWidth_lt_half : routingSlabWidth p.M < 1/2 := by
  have ht := (scale_small_of_large p.packing_dimension p.packing_large).2.1
  have hw := (routingSlabWidth_bounds p.packing_dimension p.packing_large).2
  linarith

theorem canonicalCompression_split (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1)
    (x : E (n+2)) :
    (coordHomeomorph n) (p.canonicalCompression h hh hh' x)=
      ambientCompression p.packing_dimension p.packing_large
        (routingSlabWidth p.M) 1 h
        (routingSlabWidth_bounds p.packing_dimension p.packing_large).1
        (by norm_num) hh hh' ((coordHomeomorph n) x) := by
  change splitCoord n (packetPhysicalCompression p.packing_dimension p.packing_large
    (routingSlabWidth p.M) 1 h
    (routingSlabWidth_bounds p.packing_dimension p.packing_large).1
    (by norm_num) hh hh' x)=_
  rw [split_packetPhysicalCompression]
  rfl

theorem canonicalCompression_split_image (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1)
    (U : Set (E (n+2))) :
    (coordHomeomorph n) '' (p.canonicalCompression h hh hh' '' U)=
      ambientCompression p.packing_dimension p.packing_large
        (routingSlabWidth p.M) 1 h
        (routingSlabWidth_bounds p.packing_dimension p.packing_large).1
        (by norm_num) hh hh' '' ((coordHomeomorph n) '' U) := by
  rw [Set.image_image,Set.image_image]
  congr 1
  funext x
  exact p.canonicalCompression_split h hh hh' x

theorem canonicalCompression_tangential (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1)
    (x : E (n+2)) :
    p.tangentialProjection (p.canonicalCompression h hh hh' x)=p.tangentialProjection x := by
  have hz := congrArg Prod.fst (split_packetPhysicalCompression
    p.packing_dimension p.packing_large (routingSlabWidth p.M) 1 h
    (routingSlabWidth_bounds p.packing_dimension p.packing_large).1
    (by norm_num) hh hh' x)
  ext j
  have hj := congrFun hz j
  simpa [tangentialProjection,packing_tangentialIndex,splitCoord,canonicalCompression] using hj

theorem canonicalCompression_normal (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1)
    (x : E (n+2)) :
    p.normalCoordinate (p.canonicalCompression h hh hh' x)=
      ScaleCompression.phi
        (ambientRadius n p.M (parentWidth n p.M) (routingSlabWidth p.M) 1
          (splitCoord n x).1) h (p.normalCoordinate x) := by
  have hs := congrArg Prod.snd (split_packetPhysicalCompression
    p.packing_dimension p.packing_large (routingSlabWidth p.M) 1 h
    (routingSlabWidth_bounds p.packing_dimension p.packing_large).1
    (by norm_num) hh hh' x)
  change sourcePhysicalNormal n (p.canonicalCompression h hh hh' x)=
    ScaleCompression.phi
      (ambientRadius n p.M (parentWidth n p.M) (routingSlabWidth p.M) 1
        (splitCoord n x).1) h (sourcePhysicalNormal n x) at hs
  simpa only [constantNetwork_original_normal (p := p)] using hs

theorem canonicalCompression_outside_slab (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1)
    (x : E (n+2)) (hx : 2*routingSlabWidth p.M ≤ |p.normalCoordinate x|) :
    p.canonicalCompression h hh hh' x=x := by
  have hb := ambientRadius_bounds p.packing_dimension p.packing_large
    (routingSlabWidth_bounds p.packing_dimension p.packing_large).1
    (by norm_num : (0 : ℝ) < 1) (splitCoord n x).1
  apply (coordHomeomorph n).injective
  rw [p.canonicalCompression_split]
  refine Prod.ext rfl ?_
  change ScaleCompression.phi
    (ambientRadius n p.M (parentWidth n p.M) (routingSlabWidth p.M) 1
      (splitCoord n x).1) h (splitCoord n x).2=(splitCoord n x).2
  apply ScaleCompression.phi_fixed hb.1
  have hn : (splitCoord n x).2=p.normalCoordinate x :=
    constantNetwork_original_normal (p := p) x
  rw [hn]
  linarith [hb.2]

/-- Fixed slab endpoints and strict monotonicity prove the exact
closed-slab equivalence, including both interfaces. -/
theorem canonicalCompression_slab_iff (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1)
    (x : E (n+2)) :
    |p.normalCoordinate (p.canonicalCompression h hh hh' x)| ≤ 2*routingSlabWidth p.M ↔
      |p.normalCoordinate x| ≤ 2*routingSlabWidth p.M := by
  let a := routingSlabWidth p.M
  let b := ambientRadius n p.M (parentWidth n p.M) a 1 (splitCoord n x).1
  have ha : 0 < a := (routingSlabWidth_bounds p.packing_dimension p.packing_large).1
  have hb : 0 ≤ b ∧ b ≤ a :=
    ambientRadius_bounds p.packing_dimension p.packing_large ha
      (by norm_num : (0 : ℝ) < 1) (splitCoord n x).1
  have hL : ScaleCompression.phi b h (-(2*a))= -(2*a) :=
    ScaleCompression.phi_fixed hb.1 (by rw [abs_neg,abs_of_pos (by positivity)]; linarith [hb.2])
  have hR : ScaleCompression.phi b h (2*a)=2*a :=
    ScaleCompression.phi_fixed hb.1 (by rw [abs_of_pos (by positivity)]; linarith [hb.2])
  rw [p.canonicalCompression_normal]
  exact (abs_le).trans ((phi_interval_closed (s := p.normalCoordinate x)
    hb.1 hh hh' hL hR).trans abs_le.symm)

end PacketParameters

namespace PacketGeometry
variable {n k : ℕ} {p : PacketParameters (n+2) k} (G : PacketGeometry p)

theorem canonicalCompression_parent_image (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1) :
    p.canonicalCompression h hh hh' '' (G.parent : Set (E (n+2)))=
      (G.parent : Set (E (n+2))) := by
  apply (coordHomeomorph n).injective.image_injective
  rw [p.canonicalCompression_split_image,G.parent_split_image]
  exact ambientCompression_root_image p.packing_dimension p.packing_large
    (routingSlabWidth p.M) 1 h
    (routingSlabWidth_bounds p.packing_dimension p.packing_large).1
    p.canonicalWidth_lt_half (by norm_num) hh hh'

theorem canonicalCompression_child_image (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1)
    (i : Fin p.childCount) :
    p.canonicalCompression h hh hh' '' ((G.child i).apply '' (G.parent : Set (E (n+2))))=
      (G.child i).apply '' (G.parent : Set (E (n+2))) := by
  have hchild : (G.child i).apply=(p.placedChild i).apply := funext (G.child_apply_placed i)
  apply (coordHomeomorph n).injective.image_injective
  rw [p.canonicalCompression_split_image,hchild,G.parent_eq,p.packing_parent]
  exact childOpenProduct_image p.packing_dimension p.packing_large (p.packingChildEquiv i)
    (routingSlabWidth p.M) 1 h
    (routingSlabWidth_bounds p.packing_dimension p.packing_large).1
    p.canonicalWidth_lt_half (by norm_num) hh hh'

/-- The exact true-frontier conjugacy is transported from the literal
physical-child theorem.  No conjugacy in the parent interior is claimed. -/
theorem canonicalCompression_child_conjugacy (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1)
    (i : Fin p.childCount) (x : E (n+2))
    (hx : x ∈ frontier (G.parent : Set (E (n+2)))) :
    p.canonicalCompression h hh hh' ((G.child i).apply x)=
      (G.child i).apply (p.canonicalCompression h hh hh' x) := by
  have hx' : x ∈ frontier (physicalRoot n p.M) := by
    simpa only [G.parent_eq,p.packing_parent] using hx
  apply (coordHomeomorph n).injective
  rw [p.canonicalCompression_split,G.child_apply_placed,G.child_apply_placed]
  exact child_conjugacy_on_frontier p.packing_dimension p.packing_large
    (p.packingChildEquiv i) (routingSlabWidth p.M) 1 h
    (routingSlabWidth_bounds p.packing_dimension p.packing_large).1
    p.canonicalWidth_lt_half (by norm_num) hh hh' x hx'

end PacketGeometry

namespace PreparedPacketShear
variable {n k : ℕ} {p : PacketParameters (n+2) k} {G : PacketGeometry p}
  (S : PreparedPacketShear G) (C : CompletedPacketCollar S.mesh)

/-- The enclosing open simplex is invariant because every point outside
it is outside the strictly enclosed moving support and hence fixed. -/
theorem canonicalCompression_outer_image (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1) :
    p.canonicalCompression h hh hh' '' ((S.physicalGeometry C).outer : Set (E (n+2)))=
      ((S.physicalGeometry C).outer : Set (E (n+2))) := by
  let F := p.canonicalCompression h hh hh'
  let U : Set (E (n+2)) := (S.physicalGeometry C).outer
  have hfix (x : E (n+2)) (hx : x ∉ U) : F x=x := by
    apply packetPhysicalCompression_fixed_outside_inner p.packing_dimension p.packing_large h hh hh'
    intro hinner
    apply hx
    exact ⟨splitCoord n x,C.enclosure.innerInside (interior_subset hinner),join_split n x⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    by_contra hout
    have he : F x=x := F.injective (hfix (F x) hout)
    exact hout (he.symm ▸ hx)
  · intro y hy
    refine ⟨F.symm y,?_,F.apply_symm_apply y⟩
    by_contra hout
    have he := hfix (F.symm y) hout
    rw [F.apply_symm_apply] at he
    exact hout (he ▸ hy)

theorem material_thin_compression (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1)
    (a : Fin 3) (i : (S.material C).G.Cell) (hi : i ∈ (S.material C).network a)
    (x : E (n+2)) (hx : x ∈ (S.material C).G.cells i) :
    p.canonicalCompression h hh hh' x=
      x+((h-1)*p.normalCoordinate x) • (S.material C).normalAxis := by
  have hiN : i.val ∈ (S.networks.networkComplex a).faces :=
    (S.canonicalNetworks.mem_selectedCells a i).mp hi
  rw [show p.canonicalCompression h hh hh' x=
      coordinateCompressionLinear (Fin.last (n+1)) h x from
        S.thin_compression a hiN h hh hh' hx,
    coordinateCompressionLinear_apply,normalAxis_eq_basisFun,p.packing_normalIndex]
  rfl

/-- The original compression blueprint, indexed by the already built
material.  Delta = 1 is selected after all geometry is fixed and before
positive h.  The cap remains the original separate cap mesh. -/
def compressionBlueprint : CompressionBlueprint (S.material C) where
  delta := 1
  delta_pos := by norm_num
  delta_le_one := le_rfl
  map := fun h hh hs => p.canonicalCompression h hh hs.le
  tangentialFixed := fun h hh hs x => p.canonicalCompression_tangential h hh hs.le x
  outsideSlab := fun h hh hs x hx => p.canonicalCompression_outside_slab h hh hs.le x hx
  slabInvariant := fun h hh hs x => p.canonicalCompression_slab_iff h hh hs.le x
  thinAffine := fun h hh hs a i hi x hx => S.material_thin_compression C h hh hs.le a i hi x hx
  frameCellAffine := by
    intro h hh hs i
    apply faceAffine_top_equivalences S.frameMesh.complex (p.canonicalCompression h hh hs.le)
    rw [S.frameMesh_complex]
    exact S.compressionAffine h hh hs.le
  capCellAffine := by
    intro h hh hs i
    exact faceAffine_top_equivalences (sourcePhysicalComplex S.mesh.cap)
      (p.canonicalCompression h hh hs.le) (S.cap_compressionAffine h hh hs.le) i
  collarCellAffine := by
    intro h hh hs i
    exact faceAffine_top_equivalences (sourcePhysicalComplex C.complex)
      (p.canonicalCompression h hh hs.le) (C.compression_faceAffine h hh hs.le) i
  parentImage := fun h hh hs => G.canonicalCompression_parent_image h hh hs.le
  outerImage := fun h hh hs => S.canonicalCompression_outer_image C h hh hs.le
  childImage := fun h hh hs i => G.canonicalCompression_child_image h hh hs.le i
  childConjugacy := fun h hh hs i x hx => G.canonicalCompression_child_conjugacy h hh hs.le i x hx

end PreparedPacketShear
end RitzPk.Completion.HighDim
