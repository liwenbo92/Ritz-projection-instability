import RitzPk.Completion.HighDim.PacketCoordinateTransport
import RitzPk.Completion.HighDim.PacketCarriers

/-!
# Whole-entrance neighborhoods and exact original contacts

Root and child entrance labels are combined into one finite index type.
The owner function is exactly the original root/stage assignment. Every
open entrance, its entire closed pyramid, and its actual apex are kept.
The common-radius construction attaches these entrances to finite routed
carriers and transports the resulting regions to the original packet.

`routedNetworks_of_skeleton` is the geometric constructor. Its compact
separated skeleton inputs are discharged below by the explicit tracks,
connectors and full-pyramid separation certificate. The resulting
`routedNetworks_constructed` supplies the original unconditional region
producer. Finite material meshing remains a separate open construction.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.PacketPacking
open Set RitzMain.Analysis.Sobolev
open RitzPk.Completion.HighDim RitzPk.Completion.RoutingNeighborhoods
open scoped Topology

abbrev RoutingEntranceIndex (n M : ℕ) :=
  (Fin 2) ⊕ (Fin (childCount n M) × Fin 2)

variable {n M : ℕ} (hn : 0 < n) (hlarge : 100*100^n < M)

def routingEntranceOwner (σ : Fin (childCount n M) → Bool) : RoutingEntranceIndex n M → Fin 3
  | Sum.inl i => rootNetwork i
  | Sum.inr ji => childNetwork (σ ji.1) ji.2

def routingEntranceOpen : RoutingEntranceIndex n M → Set (Ambient n)
  | Sum.inl i => rootEntranceInterior n M i
  | Sum.inr ji => childEntranceInterior hn hlarge ji.1 ji.2

def routingEntranceClosed : RoutingEntranceIndex n M → Set (Ambient n)
  | Sum.inl i => rootEntrance n M i
  | Sum.inr ji => childEntrance hn hlarge ji.1 ji.2

def routingEntranceTip : RoutingEntranceIndex n M → Ambient n
  | Sum.inl i => rootRouteTip (M := M) i
  | Sum.inr ji => childConnectorTip hn ji.1 ji.2

def routingBoundary : Option (Fin (childCount n M)) → Set (Ambient n)
  | none => frontier (rootOpen n M)
  | some j => childProduct hn hlarge j '' frontier (rootOpen n M)

include hn hlarge

theorem routingEntrance_closure (b : RoutingEntranceIndex n M) :
    closure (routingEntranceOpen hn hlarge b)=routingEntranceClosed hn hlarge b := by
  cases b with
  | inl i => exact closure_rootEntranceInterior hn hlarge i
  | inr ji => exact closure_childEntranceInterior hn hlarge ji.1 ji.2

theorem routingEntrance_open (b : RoutingEntranceIndex n M) :
    IsOpen (routingEntranceOpen hn hlarge b) := by
  cases b with
  | inl i => exact rootEntranceInterior_open i
  | inr ji => exact childEntranceInterior_open hn hlarge ji.1 ji.2

theorem routingEntrance_connected (b : RoutingEntranceIndex n M) :
    IsConnected (routingEntranceOpen hn hlarge b) := by
  cases b with
  | inl i => exact rootEntranceInterior_connected hn hlarge i
  | inr ji => exact childEntranceInterior_connected hn hlarge ji.1 ji.2

theorem routingEntrance_compact (b : RoutingEntranceIndex n M) :
    IsCompact (closure (routingEntranceOpen hn hlarge b)) := by
  rw [routingEntrance_closure hn hlarge]
  cases b with
  | inl i => exact rootEntrance_compact hn hlarge i
  | inr ji => exact childEntrance_compact hn hlarge ji.1 ji.2

theorem routingEntrance_inside (b : RoutingEntranceIndex n M) :
    routingEntranceOpen hn hlarge b ⊆ packetFrameProduct hn hlarge := by
  cases b with
  | inl i => exact rootEntranceInterior_in_frame hn hlarge i
  | inr ji => exact childEntranceInterior_in_frame hn hlarge ji.1 ji.2

theorem routingEntrance_slab (b : RoutingEntranceIndex n M) :
    closure (routingEntranceOpen hn hlarge b) ⊆
      {x : Ambient n | |x.2| < scale M*routingSlabWidth M/4} := by
  rw [routingEntrance_closure hn hlarge]
  cases b with
  | inl i => exact fun _ hx => rootEntrance_thin hn hlarge i hx
  | inr ji => exact fun _ hx => childEntrance_thin hn hlarge ji.1 ji.2 hx

theorem routingEntrance_tip_mem_closure (b : RoutingEntranceIndex n M) :
    routingEntranceTip hn b ∈ closure (routingEntranceOpen hn hlarge b) := by
  rw [routingEntrance_closure hn hlarge]
  cases b with
  | inl i =>
      exact boxPyramid_tip _ _ _
        (neg_ne_zero.mpr (ne_of_gt (routingDepth_bounds hn hlarge).1))
  | inr ji => exact childConnectorTip_mem_entrance hn hlarge ji.1 ji.2

/-- The actual open junction has positive volume after transport to
Euclidean coordinates. Mere intersection of closed carriers is not used
as a substitute for a full-dimensional overlap. -/
theorem routingEntrance_overlap_positive (K : Set (Ambient n))
    (b : RoutingEntranceIndex n M) (htip : routingEntranceTip hn b ∈ K)
    {δ : ℝ} (hδ : 0 < δ) :
    0 < MeasureTheory.volume ((coordHomeomorph n).symm ''
      (Metric.thickening δ K ∩ routingEntranceOpen hn hlarge b)) := by
  have hopen : IsOpen ((coordHomeomorph n).symm ''
      (Metric.thickening δ K ∩ routingEntranceOpen hn hlarge b)) :=
    (coordHomeomorph n).symm.isOpenMap _
      (Metric.isOpen_thickening.inter (routingEntrance_open hn hlarge b))
  have hmeet := tube_meets_entrance htip
    (routingEntrance_tip_mem_closure hn hlarge b) hδ
  exact hopen.measure_pos MeasureTheory.volume (hmeet.image _)

theorem packetFrameProduct_open : IsOpen (packetFrameProduct hn hlarge) := by
  rw [← packetFrame_split_image hn hlarge]
  exact (coordHomeomorph n).isOpenMap _ (packetFrame_isOpen hn hlarge)

theorem packetFrameProduct_boundary_disjoint (b : Option (Fin (childCount n M))) :
    Disjoint (packetFrameProduct hn hlarge) (routingBoundary hn hlarge b) := by
  apply Set.disjoint_left.mpr
  intro x hx hb
  cases b with
  | none =>
      change x ∈ frontier (rootOpen n M) at hb
      rw [frontier,(rootOpen_isOpen n M).interior_eq] at hb
      exact hb.2 hx.1
  | some j =>
      obtain ⟨y,hy,rfl⟩ := hb
      exact hx.2 (mem_iUnion.mpr ⟨j,⟨y,frontier_subset_closure hy,rfl⟩⟩)

/-- Every assigned root base is present; no child entrance contributes
an extra root-boundary contact. The equality includes all base edges. -/
theorem assigned_root_contacts (σ : Fin (childCount n M) → Bool) (a : Fin 3) :
    (⋃ b : {b // routingEntranceOwner σ b=a},
      closure (routingEntranceOpen hn hlarge b.val) ∩ frontier (rootOpen n M))=
      ⋃ i : Fin 2, if rootNetwork i=a then routingPortBase n i else ∅ := by
  ext x
  constructor
  · intro hx
    obtain ⟨⟨b,hb⟩,hx⟩ := mem_iUnion.mp hx
    rw [routingEntrance_closure hn hlarge] at hx
    cases b with
    | inl i =>
        change rootNetwork i=a at hb
        change x ∈ rootEntrance n M i ∩ frontier (rootOpen n M) at hx
        rw [rootEntrance_root_contact hn hlarge] at hx
        exact mem_iUnion.mpr ⟨i,by simpa only [if_pos hb] using hx⟩
    | inr ji =>
        change x ∈ childEntrance hn hlarge ji.1 ji.2 ∩ frontier (rootOpen n M) at hx
        rw [childEntrance_no_root_contact hn hlarge] at hx
        exact False.elim hx
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    by_cases hiown : rootNetwork i=a
    · rw [if_pos hiown] at hi
      refine mem_iUnion.mpr ⟨⟨Sum.inl i,hiown⟩,?_⟩
      rw [routingEntrance_closure hn hlarge]
      exact (Set.ext_iff.mp (rootEntrance_root_contact hn hlarge i) x).mpr hi
    · rw [if_neg hiown] at hi
      exact False.elim hi

/-- Exactly the assigned complete bases of this child occur; all root
entrances and all other child entrances have empty contact here. -/
theorem assigned_child_contacts (σ : Fin (childCount n M) → Bool)
    (a : Fin 3) (j : Fin (childCount n M)) :
    (⋃ b : {b // routingEntranceOwner σ b=a},
      closure (routingEntranceOpen hn hlarge b.val) ∩
        (childProduct hn hlarge j '' frontier (rootOpen n M)))=
      ⋃ i : Fin 2, if childNetwork (σ j) i=a then
        childProduct hn hlarge j '' routingPortBase n i else ∅ := by
  ext x
  constructor
  · intro hx
    obtain ⟨⟨b,hb⟩,hx⟩ := mem_iUnion.mp hx
    rw [routingEntrance_closure hn hlarge] at hx
    cases b with
    | inl i =>
        change x ∈ rootEntrance n M i ∩
          (childProduct hn hlarge j '' frontier (rootOpen n M)) at hx
        rw [rootEntrance_no_child_contact hn hlarge] at hx
        exact False.elim hx
    | inr ji =>
        rcases ji with ⟨l,i⟩
        change childNetwork (σ l) i=a at hb
        change x ∈ childEntrance hn hlarge l i ∩
          (childProduct hn hlarge j '' frontier (rootOpen n M)) at hx
        by_cases hlj : l=j
        · subst l
          rw [childEntrance_child_contact hn hlarge] at hx
          exact mem_iUnion.mpr ⟨i,by simpa only [if_pos hb] using hx⟩
        · rw [childEntrance_no_other_contact hn hlarge l j hlj i] at hx
          exact False.elim hx
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    by_cases hiown : childNetwork (σ j) i=a
    · rw [if_pos hiown] at hi
      refine mem_iUnion.mpr ⟨⟨Sum.inr (j,i),hiown⟩,?_⟩
      rw [routingEntrance_closure hn hlarge]
      exact (Set.ext_iff.mp (childEntrance_child_contact hn hlarge j i) x).mpr hi
    · rw [if_neg hiown] at hi
      exact False.elim hi

/-- These two finite label libraries retain exactly the same owners. -/
theorem routingEntranceOwner_eq_packetRouteOwner
    (σ : Fin (childCount n M) → Bool) :
    routingEntranceOwner σ=packetRouteOwner σ := by
  funext b
  cases b <;> rfl

theorem routingEntranceTip_eq_packetRouteTip :
    routingEntranceTip hn (M := M)=packetRouteTip hn (M := M) := by
  funext b
  cases b <;> rfl

theorem routingEntranceClosed_eq_packetRouteEntrance :
    routingEntranceClosed hn hlarge=packetRouteEntrance hn hlarge := by
  funext b
  cases b <;> rfl

/-- The generic separation set is exactly the proved complete skeleton
hull; no closed entrance or boundary subface is dropped. -/
theorem routingSkeleton_projectedHull_eq (σ : Fin (childCount n M) → Bool) (a : Fin 3) :
    projectedHull (routingEntranceOwner σ) (routingSkeleton hn σ)
      (routingEntranceOpen hn hlarge) a=routingSkeletonHull hn hlarge σ a := by
  rw [routingEntranceOwner_eq_packetRouteOwner hn hlarge]
  simp only [projectedHull,routingSkeletonHull,
    routingEntrance_closure hn hlarge,
    routingEntranceClosed_eq_packetRouteEntrance hn hlarge]

end RitzPk.PacketPacking

namespace RitzPk.Completion.HighDim
open Set RitzMain.Analysis.Sobolev
open RitzPk.PacketPacking RitzPk.Completion.RoutingNeighborhoods
open scoped Topology

/-- Apply the single-radius construction to original full entrances,
then prove every field of the original Euclidean `RoutedNetworks`.
The input skeleton retains all assigned apex incidences and includes
whole closed entrance projections in its separation condition. -/
theorem routedNetworks_of_skeleton {n k : ℕ} (p : PacketParameters (n+2) k)
    (P : PacketGeometry p) (K : Fin 3 → Set (Ambient n))
    (hcompact : ∀ a, IsCompact (K a)) (hconnected : ∀ a, IsConnected (K a))
    (hinside : ∀ a, K a ⊆ packetFrameProduct p.packing_dimension p.packing_large)
    (hslab : ∀ a x, x ∈ K a → |x.2| < scale p.M*routingSlabWidth p.M/4)
    (htips : ∀ b : RoutingEntranceIndex n p.M, routingEntranceTip p.packing_dimension b ∈
      K (routingEntranceOwner p.packingStage b))
    (hseparate : Pairwise (fun a b => Disjoint
      (projectedHull (routingEntranceOwner p.packingStage) K
        (routingEntranceOpen p.packing_dimension p.packing_large) a)
      (projectedHull (routingEntranceOwner p.packingStage) K
        (routingEntranceOpen p.packing_dimension p.packing_large) b))) :
    Nonempty (RoutedNetworks p P) := by
  let owner := routingEntranceOwner p.packingStage
  let entrances := routingEntranceOpen p.packing_dimension p.packing_large
  let slab := {x : Ambient n | |x.2| < scale p.M*routingSlabWidth p.M/4}
  obtain ⟨δ,hδ,hopen,hconn,hsub,hcl,hsep,hcontact⟩ :=
    exists_separated_attached_regions owner K entrances
      (packetFrameProduct p.packing_dimension p.packing_large) slab
      (routingBoundary p.packing_dimension p.packing_large)
      (packetFrameProduct_open p.packing_dimension p.packing_large)
      (show IsOpen slab from isOpen_lt continuous_snd.abs continuous_const)
      hcompact hconnected (fun a x hx => ⟨hinside a hx,hslab a x hx⟩)
      (routingEntrance_open p.packing_dimension p.packing_large)
      (routingEntrance_connected p.packing_dimension p.packing_large)
      (routingEntrance_compact p.packing_dimension p.packing_large)
      (routingEntrance_inside p.packing_dimension p.packing_large)
      (routingEntrance_slab p.packing_dimension p.packing_large)
      (routingEntranceTip p.packing_dimension) htips
      (routingEntrance_tip_mem_closure p.packing_dimension p.packing_large)
      hseparate (packetFrameProduct_boundary_disjoint p.packing_dimension p.packing_large)
  apply routedNetworks_of_product p P (routingSlabWidth p.M)
    (routingSlabWidth_bounds p.packing_dimension p.packing_large).1
    (routingSlabWidth_bounds p.packing_dimension p.packing_large).2
    (familyRegion owner δ K entrances) hopen hconn hsub hsep
    (fun a x hx => hcl a hx)
  · intro a
    exact (hcontact a none).trans
      (assigned_root_contacts p.packing_dimension p.packing_large p.packingStage a)
  · intro a j
    have h := (hcontact a (some (p.packingChildEquiv j))).trans
      (assigned_child_contacts p.packing_dimension p.packing_large
        p.packingStage a (p.packingChildEquiv j))
    simp only [p.packingStage_eq] at h
    exact h

/-- All geometric inputs are now the actual coordinate constructions.
This producer retains the exact original stage vector, whole ports,
frame, Euclidean volume and strict slab/closed-projection conditions. -/
theorem routedNetworks_constructed {n k : ℕ} (p : PacketParameters (n+2) k)
    (P : PacketGeometry p) : Nonempty (RoutedNetworks p P) := by
  obtain ⟨hcompact,hconnected,hinside,hslab,htips,hseparate⟩ :=
    routingSkeleton_certificate p.packing_dimension p.packing_large p.packingStage
  apply routedNetworks_of_skeleton p P
    (routingSkeleton p.packing_dimension p.packingStage)
    hcompact hconnected hinside hslab
  · intro b
    simpa only [routingEntranceTip_eq_packetRouteTip p.packing_dimension p.packing_large,
      routingEntranceOwner_eq_packetRouteOwner p.packing_dimension p.packing_large] using htips b
  · intro a b hab
    rw [routingSkeleton_projectedHull_eq p.packing_dimension p.packing_large,
      routingSkeleton_projectedHull_eq p.packing_dimension p.packing_large]
    exact hseparate hab

end RitzPk.Completion.HighDim
