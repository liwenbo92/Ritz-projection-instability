import RitzPk.Completion.HighDim.PacketRoutingData
import RitzPk.Completion.Core.SkeletonThickening

/-!
# Exact transport of routed regions to the original Euclidean packet

The product coordinates are used only for topology and finite routing.
The original Euclidean norm, volume, packet parameters, whole ports and
literal child similarities are retained. In particular no product-norm
energy or measure is substituted for the original Euclidean one.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim
open Set MeasureTheory RitzMain.Analysis.Sobolev
open scoped Topology ENNReal

namespace PacketGeometry
variable {n k : ℕ} {p : PacketParameters (n+2) k} (P : PacketGeometry p)

/-- A packet record cannot change any literal child map. -/
theorem child_apply_placed (j : Fin p.childCount) (x : E (n+2)) :
    (P.child j).apply x=(p.placedChild j).apply x := by
  simp only [ChildSimilarity.apply,P.childRatio,P.childRotation,P.childTranslation,
    p.placedChild_ratio,p.placedChild_rotation,p.placedChild_translation]

theorem frame_placed : (P.frame : Set (E (n+2)))=p.placedFrameSet := by
  have hchild (j : Fin p.childCount) : (P.child j).apply=(p.placedChild j).apply :=
    funext (P.child_apply_placed j)
  rw [P.frame_eq,P.parent_eq]
  simp only [PacketParameters.placedFrameSet,hchild]

theorem parent_split_image :
    (PacketPacking.coordHomeomorph n) '' (P.parent : Set (E (n+2)))=
      PacketPacking.rootOpen n p.M := by
  rw [P.parent_eq,p.packing_parent,PacketPacking.root_split_image]

theorem frame_split_image :
    (PacketPacking.coordHomeomorph n) '' (P.frame : Set (E (n+2)))=
      PacketPacking.packetFrameProduct p.packing_dimension p.packing_large := by
  rw [P.frame_placed,p.placedFrame_eq,PacketPacking.packetFrame_split_image]

theorem child_split_apply (j : Fin p.childCount) (x : E (n+2)) :
    (PacketPacking.coordHomeomorph n) ((P.child j).apply x)=
      PacketPacking.childProduct p.packing_dimension p.packing_large
        (p.packingChildEquiv j) ((PacketPacking.coordHomeomorph n) x) := by
  rw [P.child_apply_placed]
  simp [PacketPacking.childProduct,PacketParameters.placedChild,Homeomorph.trans_apply]
  rfl

theorem child_split_image (j : Fin p.childCount) (A : Set (E (n+2))) :
    (PacketPacking.coordHomeomorph n) '' ((P.child j).apply '' A)=
      PacketPacking.childProduct p.packing_dimension p.packing_large
        (p.packingChildEquiv j) '' ((PacketPacking.coordHomeomorph n) '' A) := by
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,(P.child_split_apply j x).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,P.child_split_apply j x⟩

theorem child_frontier_split_image (j : Fin p.childCount) :
    (PacketPacking.coordHomeomorph n) ''
        ((P.child j).apply '' frontier (P.parent : Set (E (n+2))))=
      PacketPacking.childProduct p.packing_dimension p.packing_large
        (p.packingChildEquiv j) '' frontier (PacketPacking.rootOpen n p.M) := by
  rw [P.child_split_image,(PacketPacking.coordHomeomorph n).image_frontier,
    P.parent_split_image]

theorem child_port_split_image (j : Fin p.childCount) (i : Fin 2) :
    (PacketPacking.coordHomeomorph n) '' ((P.child j).apply '' p.port i)=
      PacketPacking.childProduct p.packing_dimension p.packing_large
        (p.packingChildEquiv j) '' PacketPacking.routingPortBase n i := by
  rw [P.child_split_image,p.packing_port_base]

end PacketGeometry

namespace PacketParameters
variable {n k : ℕ} (p : PacketParameters (n+2) k)

/-- Exactly the original parity assignment, with only the proved child
index equivalence used to express it in the product-coordinate library. -/
def packingStage (j : Fin (PacketPacking.childCount n p.M)) : Bool :=
  p.stage (p.packingChildEquiv.symm j)

@[simp] theorem packingStage_eq (j : Fin p.childCount) :
    p.packingStage (p.packingChildEquiv j)=p.stage j := by
  simp only [packingStage,Equiv.symm_apply_apply]

@[simp] theorem normal_join (x : PacketPacking.Ambient n) :
    p.normalCoordinate ((PacketPacking.coordHomeomorph n).symm x)=x.2 := by
  simp [normalCoordinate,packing_normalIndex,PacketPacking.coordHomeomorph,
    PacketPacking.joinCoord]

@[simp] theorem projection_join (x : PacketPacking.Ambient n) :
    p.tangentialProjection ((PacketPacking.coordHomeomorph n).symm x)=
      WithLp.toLp 2 x.1 := by
  ext j
  simp [tangentialProjection,packing_tangentialIndex,PacketPacking.coordHomeomorph,
    PacketPacking.joinCoord]

theorem split_first_eq_of_projection_eq {x y : E (n+2)}
    (h : p.tangentialProjection x=p.tangentialProjection y) :
    ((PacketPacking.coordHomeomorph n) x).1=
      ((PacketPacking.coordHomeomorph n) y).1 := by
  funext j
  have hj := congrArg (fun z : E (n+1) => z j) h
  simpa [tangentialProjection,packing_tangentialIndex,PacketPacking.coordHomeomorph,
    PacketPacking.splitCoord] using hj

end PacketParameters

theorem routedNetworks_of_product_with_regions {n k : ℕ} (p : PacketParameters (n+2) k)
    (P : PacketGeometry p) (a0 : ℝ) (ha0 : 0 < a0)
    (ha0small : a0 < PacketPacking.scale p.M/4)
    (U : Fin 3 → Set (PacketPacking.Ambient n))
    (hopen : ∀ a, IsOpen (U a)) (hconnected : ∀ a, IsConnected (U a))
    (hsubset : ∀ a, U a ⊆
      PacketPacking.packetFrameProduct p.packing_dimension p.packing_large)
    (hseparate : Pairwise (fun a b =>
      Disjoint (Prod.fst '' closure (U a)) (Prod.fst '' closure (U b))))
    (hslab : ∀ a x, x ∈ closure (U a) →
      |x.2| < PacketPacking.scale p.M*a0/4)
    (hroot : ∀ a, closure (U a) ∩ frontier (PacketPacking.rootOpen n p.M)=
      ⋃ i : Fin 2, if rootNetwork i=a then PacketPacking.routingPortBase n i else ∅)
    (hchild : ∀ (a : Fin 3) (j : Fin p.childCount),
      closure (U a) ∩ (PacketPacking.childProduct p.packing_dimension p.packing_large
        (p.packingChildEquiv j) '' frontier (PacketPacking.rootOpen n p.M))=
      ⋃ i : Fin 2, if childNetwork (p.stage j) i=a then
        PacketPacking.childProduct p.packing_dimension p.packing_large
          (p.packingChildEquiv j) '' PacketPacking.routingPortBase n i else ∅) :
    ∃ R : RoutedNetworks p P, ∀ a,
      (PacketPacking.coordHomeomorph n) '' (R.region a : Set (E (n+2)))=U a := by
  let e := PacketPacking.coordHomeomorph n
  let V : Fin 3 → TopologicalSpace.Opens (E (n+2)) := fun a =>
    ⟨e.symm '' U a,e.symm.isOpenMap _ (hopen a)⟩
  have himage (a : Fin 3) : e '' (V a : Set (E (n+2)))=U a := by
    change e '' (e.symm '' U a)=U a
    simp only [Set.image_image,Function.comp_def,e.apply_symm_apply]
    exact Set.image_id _
  have hclosure (a : Fin 3) : e '' closure (V a : Set (E (n+2)))=closure (U a) := by
    rw [e.image_closure,himage]
  have hconn (a : Fin 3) : IsConnected (V a : Set (E (n+2))) :=
    (hconnected a).image e.symm e.symm.continuous.continuousOn
  have hsub (a : Fin 3) : (V a : Set (E (n+2))) ⊆ (P.frame : Set (E (n+2))) := by
    intro x hx
    have hxU : e x ∈ U a := by rw [← himage a]; exact ⟨x,hx,rfl⟩
    have hxframe : e x ∈ e '' (P.frame : Set (E (n+2))) := by
      rw [P.frame_split_image]
      exact hsubset a hxU
    obtain ⟨y,hy,he⟩ := hxframe
    have hyx := e.injective he
    simpa only [hyx] using hy
  refine ⟨{
    slabWidth := a0
    slabWidth_pos := ha0
    slabWidth_small := ha0small
    region := V
    regionSubset := hsub
    connected := hconn
    positiveVolume := fun a => (V a).isOpen.measure_pos volume (hconn a).1
    projectedDisjoint := ?_
    slab := ?_
    rootContacts := ?_
    childContacts := ?_ },?_⟩
  · intro a b hab
    apply Set.disjoint_left.mpr
    rintro z ⟨x,hx,hxz⟩ ⟨y,hy,hyz⟩
    have hxU : e x ∈ closure (U a) := by rw [← hclosure a]; exact ⟨x,hx,rfl⟩
    have hyU : e y ∈ closure (U b) := by rw [← hclosure b]; exact ⟨y,hy,rfl⟩
    have hxy : (e x).1=(e y).1 :=
      p.split_first_eq_of_projection_eq (hxz.trans hyz.symm)
    exact Set.disjoint_left.mp (hseparate hab) ⟨e x,hxU,rfl⟩ ⟨e y,hyU,hxy.symm⟩
  · intro a x hx
    have hxU : e x ∈ closure (U a) := by rw [← hclosure a]; exact ⟨x,hx,rfl⟩
    have hs := hslab a (e x) hxU
    simpa [e,PacketParameters.normalCoordinate,PacketParameters.packing_normalIndex,
      PacketParameters.ratio,PacketPacking.coordHomeomorph,PacketPacking.splitCoord,
      PacketPacking.scale] using hs
  · intro a
    apply e.injective.image_injective
    rw [Set.image_inter e.injective,e.image_closure,himage,
      e.image_frontier,P.parent_split_image,hroot a,Set.image_iUnion]
    congr 1
    funext i
    split_ifs
    · exact (p.packing_port_base i).symm
    · simp
  · intro a j
    apply e.injective.image_injective
    rw [Set.image_inter e.injective,e.image_closure,himage,
      P.child_frontier_split_image,hchild a j,Set.image_iUnion]
    congr 1
    funext i
    split_ifs
    · exact (P.child_port_split_image j i).symm
    · simp
  · intro a
    exact himage a

theorem routedNetworks_of_product {n k : ℕ} (p : PacketParameters (n+2) k)
    (P : PacketGeometry p) (a0 : ℝ) (ha0 : 0 < a0)
    (ha0small : a0 < PacketPacking.scale p.M/4)
    (U : Fin 3 → Set (PacketPacking.Ambient n))
    (hopen : ∀ a, IsOpen (U a)) (hconnected : ∀ a, IsConnected (U a))
    (hsubset : ∀ a, U a ⊆
      PacketPacking.packetFrameProduct p.packing_dimension p.packing_large)
    (hseparate : Pairwise (fun a b =>
      Disjoint (Prod.fst '' closure (U a)) (Prod.fst '' closure (U b))))
    (hslab : ∀ a x, x ∈ closure (U a) →
      |x.2| < PacketPacking.scale p.M*a0/4)
    (hroot : ∀ a, closure (U a) ∩ frontier (PacketPacking.rootOpen n p.M)=
      ⋃ i : Fin 2, if rootNetwork i=a then PacketPacking.routingPortBase n i else ∅)
    (hchild : ∀ (a : Fin 3) (j : Fin p.childCount),
      closure (U a) ∩ (PacketPacking.childProduct p.packing_dimension p.packing_large
        (p.packingChildEquiv j) '' frontier (PacketPacking.rootOpen n p.M))=
      ⋃ i : Fin 2, if childNetwork (p.stage j) i=a then
        PacketPacking.childProduct p.packing_dimension p.packing_large
          (p.packingChildEquiv j) '' PacketPacking.routingPortBase n i else ∅) :
    Nonempty (RoutedNetworks p P) := by
  obtain ⟨R,_⟩ := routedNetworks_of_product_with_regions p P a0 ha0 ha0small
    U hopen hconnected hsubset hseparate hslab hroot hchild
  exact ⟨R⟩

end RitzPk.Completion.HighDim
