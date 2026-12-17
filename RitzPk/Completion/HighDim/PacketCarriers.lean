import RitzPk.Completion.HighDim.PacketTrackSeparation
import RitzPk.Completion.Core.SkeletonThickening

noncomputable section
set_option autoImplicit false

namespace RitzPk.PacketPacking
open Set RitzMain.Analysis.Sobolev
open RitzPk.Completion.HighDim
open scoped Topology Classical

abbrev PacketRouteIndex (n M : ℕ) := Fin 2 ⊕ (Fin (childCount n M) × Fin 2)

variable {n M : ℕ} (hn : 0 < n) (hlarge : 100*100^n < M)

def packetRouteOwner (σ : Fin (childCount n M) → Bool) : PacketRouteIndex n M → Fin 3
  | .inl a => rootNetwork a
  | .inr (i,a) => childNetwork (σ i) a

def packetRouteAttachment (σ : Fin (childCount n M) → Bool) :
    PacketRouteIndex n M → Set (Ambient n)
  | .inl a => rootRoute hn (M := M) a
  | .inr (i,a) => childConnector hn σ i a

def packetRouteEntrance : PacketRouteIndex n M → Set (Ambient n)
  | .inl a => rootEntrance n M a
  | .inr (i,a) => childEntrance hn hlarge i a

def packetRouteTip : PacketRouteIndex n M → Ambient n
  | .inl a => rootRouteTip (M := M) a
  | .inr (i,a) => childConnectorTip hn i a

/-- Literal finite union with the original two assignment functions. -/
def routingSkeleton (σ : Fin (childCount n M) → Bool) (a : Fin 3) : Set (Ambient n) :=
  fullTrack hn σ a ∪
    ⋃ e : {e : PacketRouteIndex n M // packetRouteOwner σ e=a}, packetRouteAttachment hn σ e.val

/-- The projected hull already includes every assigned CLOSED pyramid,
including all faces of its complete port base. -/
def routingSkeletonHull (σ : Fin (childCount n M) → Bool) (a : Fin 3) : Set (Z n) :=
  Prod.fst '' routingSkeleton hn σ a ∪
    ⋃ e : {e : PacketRouteIndex n M // packetRouteOwner σ e=a},
      Prod.fst '' packetRouteEntrance hn hlarge e.val

theorem packetRouteAttachment_compact (σ : Fin (childCount n M) → Bool)
    (e : PacketRouteIndex n M) : IsCompact (packetRouteAttachment hn σ e) := by
  cases e with
  | inl a => exact rootRoute_compact hn a
  | inr e => exact childConnector_compact hn σ e.1 e.2

theorem packetRouteAttachment_connected (σ : Fin (childCount n M) → Bool)
    (e : PacketRouteIndex n M) : IsConnected (packetRouteAttachment hn σ e) := by
  cases e with
  | inl a => exact rootRoute_connected hn a
  | inr e => exact childConnector_connected hn σ e.1 e.2

include hlarge in
theorem packetRouteAttachment_meets_track (σ : Fin (childCount n M) → Bool)
    (e : PacketRouteIndex n M) :
    (fullTrack hn σ (packetRouteOwner σ e) ∩ packetRouteAttachment hn σ e).Nonempty := by
  cases e with
  | inl a =>
      refine ⟨rootRouteStart hn (M := M) a,?_,closedPolyline_start _ _⟩
      simpa only [packetRouteOwner,fullTrack_root] using outsideTrack_contains_rootStart hn hlarge a
  | inr e =>
      exact ⟨childConnectorEnd hn σ e.1 e.2,
        childConnector_end_on_assigned hn hlarge σ e.1 e.2,
        childConnector_contains_end hn σ e.1 e.2⟩

theorem packetRouteAttachment_in_frame (σ : Fin (childCount n M) → Bool)
    (e : PacketRouteIndex n M) : packetRouteAttachment hn σ e ⊆ packetFrameProduct hn hlarge := by
  cases e with
  | inl a => exact rootRoute_in_frame hn hlarge a
  | inr e => exact childConnector_in_frame hn hlarge σ e.1 e.2

include hlarge in
theorem packetRouteAttachment_thin (σ : Fin (childCount n M) → Bool)
    (e : PacketRouteIndex n M) {z : Ambient n} (hz : z ∈ packetRouteAttachment hn σ e) :
    |z.2| < scale M*routingSlabWidth M/4 := by
  cases e with
  | inl a => exact rootRoute_thin hn hlarge a (subset_closure hz)
  | inr e => exact childConnector_thin hn hlarge σ e.1 e.2 hz

theorem packetRouteTip_mem_attachment (σ : Fin (childCount n M) → Bool)
    (e : PacketRouteIndex n M) : packetRouteTip hn e ∈ packetRouteAttachment hn σ e := by
  cases e with
  | inl a => exact rootRoute_contains_tip hn a
  | inr e => exact childConnector_contains_tip hn σ e.1 e.2

theorem packetRouteTip_mem_entrance (e : PacketRouteIndex n M) :
    packetRouteTip hn e ∈ packetRouteEntrance hn hlarge e := by
  cases e with
  | inl a =>
      exact boxPyramid_tip _ _ _ (neg_ne_zero.mpr (ne_of_gt (routingDepth_bounds hn hlarge).1))
  | inr e => exact childConnectorTip_mem_entrance hn hlarge e.1 e.2

theorem packetRouteEntrance_compact (e : PacketRouteIndex n M) :
    IsCompact (packetRouteEntrance hn hlarge e) := by
  cases e with
  | inl a => exact rootEntrance_compact hn hlarge a
  | inr e => exact childEntrance_compact hn hlarge e.1 e.2

theorem routingSkeleton_contains_track (σ : Fin (childCount n M) → Bool) (a : Fin 3) :
    fullTrack hn σ a ⊆ routingSkeleton hn σ a := subset_union_left

theorem routingSkeleton_contains_attachment (σ : Fin (childCount n M) → Bool)
    (e : PacketRouteIndex n M) :
    packetRouteAttachment hn σ e ⊆ routingSkeleton hn σ (packetRouteOwner σ e) := by
  intro z hz
  exact Or.inr (mem_iUnion.mpr ⟨⟨e,rfl⟩,hz⟩)

theorem routingSkeleton_contains_tip (σ : Fin (childCount n M) → Bool)
    (e : PacketRouteIndex n M) :
    packetRouteTip hn e ∈ routingSkeleton hn σ (packetRouteOwner σ e) :=
  routingSkeleton_contains_attachment hn σ e (packetRouteTip_mem_attachment hn σ e)

theorem routingSkeleton_compact (σ : Fin (childCount n M) → Bool) (a : Fin 3) :
    IsCompact (routingSkeleton hn σ a) :=
  (fullTrack_compact hn σ a).union
    (isCompact_iUnion (fun e => packetRouteAttachment_compact hn σ e.val))

include hlarge in
theorem routingSkeleton_connected (σ : Fin (childCount n M) → Bool) (a : Fin 3) :
    IsConnected (routingSkeleton hn σ a) := by
  apply RitzPk.Completion.RoutingNeighborhoods.connected_attach (fullTrack_connected hn hlarge σ a)
    (fun e : {e : PacketRouteIndex n M // packetRouteOwner σ e=a} =>
      packetRouteAttachment hn σ e.val)
    (fun e => packetRouteAttachment_connected hn σ e.val)
  intro e
  simpa only [e.property] using packetRouteAttachment_meets_track hn hlarge σ e.val

theorem routingSkeleton_in_frame (σ : Fin (childCount n M) → Bool) (a : Fin 3) :
    routingSkeleton hn σ a ⊆ packetFrameProduct hn hlarge := by
  rintro z (hz|hz)
  · exact fullTrack_in_frame hn hlarge σ a hz
  · obtain ⟨e,he⟩ := mem_iUnion.mp hz
    exact packetRouteAttachment_in_frame hn hlarge σ e.val he

include hlarge in
theorem routingSkeleton_thin (σ : Fin (childCount n M) → Bool) (a : Fin 3)
    {z : Ambient n} (hz : z ∈ routingSkeleton hn σ a) :
    |z.2| < scale M*routingSlabWidth M/4 := by
  rcases hz with hz|hz
  · exact fullTrack_thin hn hlarge σ a hz
  · obtain ⟨e,he⟩ := mem_iUnion.mp hz
    exact packetRouteAttachment_thin hn hlarge σ e.val he

include hlarge in
theorem packetRouteAttachments_projected_disjoint
    (σ : Fin (childCount n M) → Bool) (e f : PacketRouteIndex n M)
    (hef : packetRouteOwner σ e≠packetRouteOwner σ f) :
    Disjoint (Prod.fst '' packetRouteAttachment hn σ e)
      (Prod.fst '' packetRouteAttachment hn σ f) := by
  cases e with
  | inl a =>
      cases f with
      | inl b =>
          have hab : a≠b := by intro he; subst b; exact hef rfl
          simpa only [(rootRoute_compact hn a).isClosed.closure_eq,
            (rootRoute_compact hn b).isClosed.closure_eq,packetRouteAttachment] using
            rootRoute_projected_disjoint hn hlarge hab
      | inr f => exact rootRoute_childConnector_projected_disjoint hn hlarge σ a f.2 f.1
  | inr e =>
      cases f with
      | inl b => exact (rootRoute_childConnector_projected_disjoint hn hlarge σ b e.2 e.1).symm
      | inr f =>
          have hne : e≠f := by intro he; subst f; exact hef rfl
          exact childConnector_projected_pairwise hn hlarge σ hne

theorem packetRouteEntrances_projected_disjoint
    (σ : Fin (childCount n M) → Bool) (e f : PacketRouteIndex n M)
    (hef : packetRouteOwner σ e≠packetRouteOwner σ f) :
    Disjoint (Prod.fst '' packetRouteEntrance hn hlarge e)
      (Prod.fst '' packetRouteEntrance hn hlarge f) := by
  cases e with
  | inl a =>
      cases f with
      | inl b =>
          have hab : a≠b := by intro he; subst b; exact hef rfl
          exact rootEntrance_projected_disjoint hab
      | inr f => exact root_child_entrances_projected_disjoint hn hlarge a f.2 f.1
  | inr e =>
      cases f with
      | inl b => exact (root_child_entrances_projected_disjoint hn hlarge b e.2 e.1).symm
      | inr f =>
          rcases e with ⟨i,a⟩
          rcases f with ⟨j,b⟩
          by_cases hij : i=j
          · subst j
            have hab : a≠b := by intro he; subst b; exact hef rfl
            exact childEntrance_same_projected_disjoint hn hlarge i hab
          · exact childEntrance_distinct_projected_disjoint hn hlarge i j hij a b

include hlarge in
theorem packetTrack_attachment_projected_disjoint
    (σ : Fin (childCount n M) → Bool) (a : Fin 3) (e : PacketRouteIndex n M)
    (hae : a≠packetRouteOwner σ e) :
    Disjoint (Prod.fst '' fullTrack hn σ a) (Prod.fst '' packetRouteAttachment hn σ e) := by
  cases e with
  | inl b => exact (rootRoute_wrong_track_projected_disjoint hn hlarge σ b a hae.symm).symm
  | inr e => exact (childConnector_wrong_track_projected_disjoint hn hlarge σ e.1 e.2 a hae.symm).symm

theorem packetTrack_entrance_projected_disjoint
    (σ : Fin (childCount n M) → Bool) (a : Fin 3) (e : PacketRouteIndex n M) :
    Disjoint (Prod.fst '' fullTrack hn σ a) (Prod.fst '' packetRouteEntrance hn hlarge e) := by
  cases e with
  | inl b => exact fullTrack_rootEntrance_projected_disjoint hn hlarge σ a b
  | inr e => exact fullTrack_childEntrance_projected_disjoint hn hlarge σ a e.1 e.2

theorem packetAttachment_entrance_projected_disjoint
    (σ : Fin (childCount n M) → Bool) (e f : PacketRouteIndex n M)
    (hef : packetRouteOwner σ e≠packetRouteOwner σ f) :
    Disjoint (Prod.fst '' packetRouteAttachment hn σ e)
      (Prod.fst '' packetRouteEntrance hn hlarge f) := by
  cases e with
  | inl a =>
      cases f with
      | inl b =>
          have hab : a≠b := by intro he; subst b; exact hef rfl
          simpa only [(rootRoute_compact hn a).isClosed.closure_eq,packetRouteAttachment,
            packetRouteEntrance] using rootRoute_other_rootEntrance_projected_disjoint hn hlarge a b hab
      | inr f =>
          simpa only [(rootRoute_compact hn a).isClosed.closure_eq,packetRouteAttachment,
            packetRouteEntrance] using rootRoute_childEntrance_projected_disjoint hn hlarge a f.2 f.1
  | inr e =>
      cases f with
      | inl b => exact childConnector_root_entrance_disjoint hn hlarge σ e.1 e.2 b
      | inr f =>
          have hne : e≠f := by intro he; subst f; exact hef rfl
          exact childConnector_wrong_entrance_disjoint hn hlarge σ e.1 f.1 e.2 f.2 hne

theorem mem_routingSkeleton_projection (σ : Fin (childCount n M) → Bool)
    (a : Fin 3) (z : Z n) :
    z ∈ Prod.fst '' routingSkeleton hn σ a ↔
      z ∈ Prod.fst '' fullTrack hn σ a ∨
        ∃ e : PacketRouteIndex n M, packetRouteOwner σ e=a ∧
          z ∈ Prod.fst '' packetRouteAttachment hn σ e := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    rcases hu with ht|he
    · exact Or.inl ⟨u,ht,rfl⟩
    · obtain ⟨e,he⟩ := mem_iUnion.mp he
      exact Or.inr ⟨e.val,e.property,u,he,rfl⟩
  · rintro (⟨u,hu,rfl⟩|⟨e,he,u,hu,rfl⟩)
    · exact ⟨u,Or.inl hu,rfl⟩
    · exact ⟨u,Or.inr (mem_iUnion.mpr ⟨⟨e,he⟩,hu⟩),rfl⟩

include hlarge in
theorem routingSkeletons_projected_disjoint (σ : Fin (childCount n M) → Bool) :
    Pairwise (fun a b : Fin 3 => Disjoint (Prod.fst '' routingSkeleton hn σ a)
      (Prod.fst '' routingSkeleton hn σ b)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  intro z hza hzb
  rcases (mem_routingSkeleton_projection hn σ a z).mp hza with ht|⟨e,he,hze⟩
  · rcases (mem_routingSkeleton_projection hn σ b z).mp hzb with ht'|⟨f,hf,hzf⟩
    · exact Set.disjoint_left.mp (fullTracks_projected_disjoint hn hlarge σ hab) ht ht'
    · exact Set.disjoint_left.mp
        (packetTrack_attachment_projected_disjoint hn hlarge σ a f (by simpa only [hf] using hab)) ht hzf
  · rcases (mem_routingSkeleton_projection hn σ b z).mp hzb with ht'|⟨f,hf,hzf⟩
    · exact Set.disjoint_left.mp
        (packetTrack_attachment_projected_disjoint hn hlarge σ b e (by simpa only [he] using hab.symm)) ht' hze
    · exact Set.disjoint_left.mp
        (packetRouteAttachments_projected_disjoint hn hlarge σ e f (by simpa only [he,hf] using hab)) hze hzf

theorem routingSkeleton_wrong_entrance_projected_disjoint
    (σ : Fin (childCount n M) → Bool) (a : Fin 3) (f : PacketRouteIndex n M)
    (haf : a≠packetRouteOwner σ f) :
    Disjoint (Prod.fst '' routingSkeleton hn σ a) (Prod.fst '' packetRouteEntrance hn hlarge f) := by
  apply Set.disjoint_left.mpr
  intro z hza hzf
  rcases (mem_routingSkeleton_projection hn σ a z).mp hza with ht|⟨e,he,hze⟩
  · exact Set.disjoint_left.mp (packetTrack_entrance_projected_disjoint hn hlarge σ a f) ht hzf
  · exact Set.disjoint_left.mp
      (packetAttachment_entrance_projected_disjoint hn hlarge σ e f (by simpa only [he] using haf)) hze hzf

theorem routingSkeletonHull_compact (σ : Fin (childCount n M) → Bool) (a : Fin 3) :
    IsCompact (routingSkeletonHull hn hlarge σ a) :=
  ((routingSkeleton_compact hn σ a).image continuous_fst).union
    (isCompact_iUnion (fun e => (packetRouteEntrance_compact hn hlarge e.val).image continuous_fst))

/-- The separation needed before choosing a SINGLE positive tube width:
the complete projected skeleton and every assigned CLOSED entrance. -/
theorem routingSkeletonHulls_disjoint (σ : Fin (childCount n M) → Bool) :
    Pairwise (fun a b : Fin 3 => Disjoint (routingSkeletonHull hn hlarge σ a)
      (routingSkeletonHull hn hlarge σ b)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  rintro z (hka|hea) (hkb|heb)
  · exact Set.disjoint_left.mp (routingSkeletons_projected_disjoint hn hlarge σ hab) hka hkb
  · obtain ⟨f,hf⟩ := mem_iUnion.mp heb
    exact Set.disjoint_left.mp
      (routingSkeleton_wrong_entrance_projected_disjoint hn hlarge σ a f.val
        (by simpa only [f.property] using hab)) hka hf
  · obtain ⟨e,he⟩ := mem_iUnion.mp hea
    exact Set.disjoint_left.mp
      (routingSkeleton_wrong_entrance_projected_disjoint hn hlarge σ b e.val
        (by simpa only [e.property] using hab.symm)) hkb he
  · obtain ⟨e,he⟩ := mem_iUnion.mp hea
    obtain ⟨f,hf⟩ := mem_iUnion.mp heb
    exact Set.disjoint_left.mp
      (packetRouteEntrances_projected_disjoint hn hlarge σ e.val f.val
        (by simpa only [e.property,f.property] using hab)) he hf

/-- A single explicit carrier family, together with its whole-entrance
separation certificate.  All fields are proved above from coordinates. -/
theorem routingSkeleton_certificate (σ : Fin (childCount n M) → Bool) :
    (∀ a, IsCompact (routingSkeleton hn σ a)) ∧
    (∀ a, IsConnected (routingSkeleton hn σ a)) ∧
    (∀ a, routingSkeleton hn σ a ⊆ packetFrameProduct hn hlarge) ∧
    (∀ a z, z ∈ routingSkeleton hn σ a → |z.2| < scale M*routingSlabWidth M/4) ∧
    (∀ e, packetRouteTip hn e ∈ routingSkeleton hn σ (packetRouteOwner σ e)) ∧
    Pairwise (fun a b : Fin 3 => Disjoint (routingSkeletonHull hn hlarge σ a)
      (routingSkeletonHull hn hlarge σ b)) :=
  ⟨routingSkeleton_compact hn σ,routingSkeleton_connected hn hlarge σ,
    routingSkeleton_in_frame hn hlarge σ,
    fun a _ hz => routingSkeleton_thin hn hlarge σ a hz,
    routingSkeleton_contains_tip hn σ,routingSkeletonHulls_disjoint hn hlarge σ⟩

end RitzPk.PacketPacking
