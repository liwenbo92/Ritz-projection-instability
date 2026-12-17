import RitzPk.Completion.HighDim.PolyhedralEntrances
import RitzPk.Completion.HighDim.FinitePolytopeTriangulation
import RitzPk.Completion.HighDim.PacketFrameRegularity

noncomputable section
set_option autoImplicit false

namespace RitzPk.PacketPacking
open Set Metric
open RitzPk.Completion.RoutingNeighborhoods
open RitzPk.Completion.PolyhedralNeighborhoods
open scoped Topology Classical

variable {n M : ℕ}

/-- Finite choices made after the literal compact carriers have been
proved. Existence below discharges every field at the original packet
assumptions; this is not a new input to material realization. -/
structure CubicalRoutingSeed (hn : 0 < n) (hlarge : 100*100^n < M)
    (σ : Fin (childCount n M) → Bool) where
  radius : ℝ
  radius_pos : 0 < radius
  centres : Fin 3 → Finset (Ambient n)
  centre_mem : ∀ a c, c ∈ centres a → c ∈ routingSkeleton hn σ a
  cover : ∀ a, routingSkeleton hn σ a ⊆ openCubes (centres a) radius
  thickening_inside : ∀ a, cthickening radius (routingSkeleton hn σ a) ⊆
    packetFrameProduct hn hlarge ∩
      {x : Ambient n | |x.2| < scale M*routingSlabWidth M/4}
  separated : Pairwise (fun a b : Fin 3 =>
    Disjoint (cthickening radius (routingSkeletonHull hn hlarge σ a))
      (cthickening radius (routingSkeletonHull hn hlarge σ b)))

theorem cubicalRoutingSeed_exists (hn : 0 < n) (hlarge : 100*100^n < M)
    (σ : Fin (childCount n M) → Bool) : Nonempty (CubicalRoutingSeed hn hlarge σ) := by
  obtain ⟨hcompact,hconnected,hinside,hslab,htips,hseparate⟩ :=
    routingSkeleton_certificate hn hlarge σ
  obtain ⟨r,hr,hsep⟩ := finite_common_cthickening
    (routingSkeletonHull hn hlarge σ) (routingSkeletonHull_compact hn hlarge σ) hseparate
  let O := packetFrameProduct hn hlarge ∩
    {x : Ambient n | |x.2| < scale M*routingSlabWidth M/4}
  have hO : IsOpen O := (packetFrameProduct_open hn hlarge).inter
    (isOpen_lt continuous_snd.abs continuous_const)
  obtain ⟨s,hs,hsub⟩ := finite_common_containment (routingSkeleton hn σ) O
    hcompact hO (fun a x hx => ⟨hinside a hx,hslab a x hx⟩)
  let δ := min r s
  have hδ : 0 < δ := lt_min hr hs
  choose S hcentre hcover using fun a => exists_finite_cube_cover (hcompact a) hδ
  refine ⟨{
    radius := δ
    radius_pos := hδ
    centres := S
    centre_mem := hcentre
    cover := hcover
    thickening_inside := fun a =>
      (cthickening_mono (min_le_right r s) _).trans (hsub a)
    separated := ?_ }⟩
  intro a b hab
  exact (hsep hab).mono (cthickening_mono (min_le_left r s) _)
    (cthickening_mono (min_le_left r s) _)

namespace CubicalRoutingSeed
variable {hn : 0 < n} {hlarge : 100*100^n < M}
  {σ : Fin (childCount n M) → Bool} (Q : CubicalRoutingSeed hn hlarge σ)

abbrev EntranceIndex (_Q : CubicalRoutingSeed hn hlarge σ) (a : Fin 3) :=
  {b : RoutingEntranceIndex n M // routingEntranceOwner σ b=a}

def entrances (a : Fin 3) : Q.EntranceIndex a → Set (Ambient n) :=
  fun b => routingEntranceOpen hn hlarge b.val

def carrier (a : Fin 3) : Set (Ambient n) :=
  closedCarrier (Q.centres a) Q.radius (Q.entrances a)

def region (a : Fin 3) : Set (Ambient n) :=
  regularRegion (Q.centres a) Q.radius (Q.entrances a)

theorem region_eq_interior_carrier (a : Fin 3) : Q.region a=interior (Q.carrier a) := rfl

theorem region_open (a : Fin 3) : IsOpen (Q.region a) := isOpen_interior

theorem closure_region (a : Fin 3) : closure (Q.region a)=Q.carrier a :=
  closure_regularRegion (Q.centres a) Q.radius_pos (Q.entrances a)
    (fun b => routingEntrance_open hn hlarge b.val)

theorem carrier_regularClosed (a : Fin 3) : closure (interior (Q.carrier a))=Q.carrier a :=
  Q.closure_region a

theorem region_regularOpen (a : Fin 3) : interior (closure (Q.region a))=Q.region a := by
  rw [Q.closure_region]
  rfl

theorem carrier_compact (a : Fin 3) : IsCompact (Q.carrier a) :=
  closedCarrier_compact (Q.centres a) Q.radius (Q.entrances a)
    (fun b => routingEntrance_compact hn hlarge b.val)

theorem region_connected (a : Fin 3) : IsConnected (Q.region a) := by
  apply regularRegion_connected (routingSkeleton_connected hn hlarge σ a)
    (Q.centres a) Q.radius_pos (Q.centre_mem a) (Q.cover a) (Q.entrances a)
    (fun b => routingEntrance_open hn hlarge b.val)
    (fun b => routingEntrance_connected hn hlarge b.val)
    (fun b => routingEntranceTip hn b.val) ?_
    (fun b => routingEntrance_tip_mem_closure hn hlarge b.val)
  intro b
  have ht : routingEntranceTip hn b.val ∈
      routingSkeleton hn σ (routingEntranceOwner σ b.val) := by
    simpa only [routingEntranceTip_eq_packetRouteTip hn hlarge,
      routingEntranceOwner_eq_packetRouteOwner hn hlarge] using
      routingSkeleton_contains_tip hn σ b.val
  simpa only [b.property] using ht

theorem region_inside (a : Fin 3) : Q.region a ⊆ packetFrameProduct hn hlarge :=
  regularRegion_subset_frame (Q.centre_mem a) (Q.entrances a)
    (fun x hx => (Q.thickening_inside a hx).1)
    (fun b => routingEntrance_inside hn hlarge b.val)
    (packetFrameProduct_regularOpen hn hlarge)

theorem carrier_slab (a : Fin 3) : Q.carrier a ⊆
    {x : Ambient n | |x.2| < scale M*routingSlabWidth M/4} :=
  closedCarrier_subset (Q.centre_mem a) (Q.entrances a)
    (fun x hx => (Q.thickening_inside a hx).2)
    (fun b => routingEntrance_slab hn hlarge b.val)

theorem projected_carrier_subset (a : Fin 3) :
    Prod.fst '' Q.carrier a ⊆ cthickening Q.radius (routingSkeletonHull hn hlarge σ a) := by
  rw [← routingSkeleton_projectedHull_eq hn hlarge σ a]
  rintro z ⟨x,hx,rfl⟩
  rcases hx with hcube|hentrance
  · apply cthickening_subset_of_subset Q.radius
      (show Prod.fst '' routingSkeleton hn σ a ⊆
        projectedHull (routingEntranceOwner σ) (routingSkeleton hn σ)
          (routingEntranceOpen hn hlarge) a from subset_union_left)
    apply fst_cthickening_subset Q.radius_pos.le (routingSkeleton_compact hn σ a)
    exact ⟨x,closedCubes_subset_cthickening (Q.centre_mem a) Q.radius hcube,rfl⟩
  · obtain ⟨b,hb⟩ := mem_iUnion.mp hentrance
    apply self_subset_cthickening
      (projectedHull (routingEntranceOwner σ) (routingSkeleton hn σ)
        (routingEntranceOpen hn hlarge) a)
    exact Or.inr (mem_iUnion.mpr ⟨b,⟨x,hb,rfl⟩⟩)

theorem carriers_projected_disjoint : Pairwise (fun a b : Fin 3 =>
    Disjoint (Prod.fst '' Q.carrier a) (Prod.fst '' Q.carrier b)) := by
  intro a b hab
  exact (Q.separated hab).mono (Q.projected_carrier_subset a) (Q.projected_carrier_subset b)

theorem regions_closure_projected_disjoint : Pairwise (fun a b : Fin 3 =>
    Disjoint (Prod.fst '' closure (Q.region a)) (Prod.fst '' closure (Q.region b))) := by
  simpa only [Q.closure_region] using Q.carriers_projected_disjoint

theorem region_contact (a : Fin 3) (b : Option (Fin (childCount n M))) :
    closure (Q.region a) ∩ routingBoundary hn hlarge b=
      ⋃ e : Q.EntranceIndex a, closure (Q.entrances a e) ∩ routingBoundary hn hlarge b := by
  apply regularRegion_contact Q.radius_pos (Q.centre_mem a) (Q.entrances a)
    (fun e => routingEntrance_open hn hlarge e.val) (routingBoundary hn hlarge b)
  exact (packetFrameProduct_boundary_disjoint hn hlarge b).mono
    (fun x hx => (Q.thickening_inside a hx).1) Subset.rfl

theorem region_root_contacts (a : Fin 3) :
    closure (Q.region a) ∩ frontier (rootOpen n M)=
      ⋃ i : Fin 2, if RitzPk.Completion.HighDim.rootNetwork i=a then routingPortBase n i else ∅ :=
  (Q.region_contact a none).trans (assigned_root_contacts hn hlarge σ a)

theorem region_child_contacts (a : Fin 3) (j : Fin (childCount n M)) :
    closure (Q.region a) ∩ (childProduct hn hlarge j '' frontier (rootOpen n M))=
      ⋃ i : Fin 2, if RitzPk.Completion.HighDim.childNetwork (σ j) i=a then
        childProduct hn hlarge j '' routingPortBase n i else ∅ :=
  (Q.region_contact a (some j)).trans (assigned_child_contacts hn hlarge σ a j)

theorem carrier_finite_vertex_cover (a : Fin 3) :
    ∃ C : Finset (Finset (Ambient n)), Q.carrier a=⋃ V ∈ C, convexHull ℝ (V : Set (Ambient n)) :=
  closedCarrier_finite_vertex_cover (Q.centres a) Q.radius_pos.le (Q.entrances a)
    (fun b => routingEntrance_finite_vertex_hull hn hlarge b.val)

/-- The two actual kinds of finite closed cells: skeleton-centred cubes
and complete assigned entrance pyramids. -/
abbrev PieceIndex (a : Fin 3) := (Q.centres a) ⊕ Q.EntranceIndex a

def piece : (a : Fin 3) → Q.PieceIndex a → Set (Ambient n)
  | _,Sum.inl c => closedBall (c : Ambient n) Q.radius
  | a,Sum.inr b => closure (Q.entrances a b)

theorem carrier_eq_union_pieces (a : Fin 3) :
    Q.carrier a=⋃ b : Q.PieceIndex a, Q.piece a b := by
  ext x
  constructor
  · rintro (hx|hx)
    · obtain ⟨c,hc⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨Sum.inl c,hc⟩
    · obtain ⟨b,hb⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨Sum.inr b,hb⟩
  · intro hx
    obtain ⟨b,hb⟩ := mem_iUnion.mp hx
    cases b with
    | inl c => exact Or.inl (mem_iUnion.mpr ⟨c,hb⟩)
    | inr b => exact Or.inr (mem_iUnion.mpr ⟨b,hb⟩)

theorem piece_finite_vertex_hull (a : Fin 3) (b : Q.PieceIndex a) :
    ∃ V : Finset (Ambient n), convexHull ℝ (V : Set (Ambient n))=Q.piece a b := by
  cases b with
  | inl c => exact closedBall_finite_vertex_hull (c : Ambient n) Q.radius_pos.le
  | inr b => exact routingEntrance_finite_vertex_hull hn hlarge b.val

theorem piece_interior_nonempty (a : Fin 3) (b : Q.PieceIndex a) :
    (interior (Q.piece a b)).Nonempty := by
  cases b with
  | inl c =>
      refine ⟨c,?_⟩
      exact interior_maximal ball_subset_closedBall isOpen_ball
        (mem_ball_self Q.radius_pos)
  | inr b => exact routingEntrance_interior_nonempty hn hlarge b.val

/-- One actual mesh is shared by all three finite carriers. The three
subcomplexes therefore inherit exact common-face incidence. The complete
closure, including every port base, is covered. -/
theorem common_triangulation_exists :
    ∃ L : _root_.Geometry.SimplicialComplex ℝ (Ambient n), L.faces.Finite ∧
      (∀ a, (hullRestriction L (Q.carrier a)).space=Q.carrier a) ∧
      (∀ a, (hullRestriction L (Q.carrier a)).faces.Finite) := by
  let P : (Σ a : Fin 3, Q.PieceIndex a) → Set (Ambient n) := fun b => Q.piece b.1 b.2
  obtain ⟨L,hLf,hpiece,_⟩ := finite_polytope_common_triangulation P
    (fun b => Q.piece_finite_vertex_hull b.1 b.2)
    (fun b => Q.piece_interior_nonempty b.1 b.2)
  refine ⟨L,hLf,?_,fun a => hullRestriction_finite L (Q.carrier a) hLf⟩
  intro a
  rw [Q.carrier_eq_union_pieces a]
  exact hullRestriction_space_iUnion L (Q.piece a) (fun b => hpiece ⟨a,b⟩)

end CubicalRoutingSeed

theorem packet_polyhedral_regions_and_mesh (hn : 0 < n) (hlarge : 100*100^n < M)
    (σ : Fin (childCount n M) → Bool) :
    ∃ Q : CubicalRoutingSeed hn hlarge σ,
      ∃ L : _root_.Geometry.SimplicialComplex ℝ (Ambient n), L.faces.Finite ∧
        (∀ a, (hullRestriction L (Q.carrier a)).space=closure (Q.region a)) ∧
        (∀ a, IsConnected (Q.region a)) ∧
        (∀ a, Q.region a ⊆ packetFrameProduct hn hlarge) ∧
        Pairwise (fun a b : Fin 3 =>
          Disjoint (Prod.fst '' closure (Q.region a)) (Prod.fst '' closure (Q.region b))) := by
  obtain ⟨Q⟩ := cubicalRoutingSeed_exists hn hlarge σ
  obtain ⟨L,hLf,hcover,hfinite⟩ := Q.common_triangulation_exists
  exact ⟨Q,L,hLf,fun a => (hcover a).trans (Q.closure_region a).symm,
    Q.region_connected,Q.region_inside,Q.regions_closure_projected_disjoint⟩

end RitzPk.PacketPacking
