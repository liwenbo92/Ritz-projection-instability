import RitzPk.Completion.HighDim.PacketNetworkProfile
import RitzPk.Completion.HighDim.RelativeSmallStars

noncomputable section
set_option autoImplicit false

namespace RitzPk.PacketPacking
open Set Metric RitzPk.AffineExpressions RitzPk.Completion.HighDim
open RitzPk.Completion.RoutingNeighborhoods RitzPk.Completion.PolyhedralNeighborhoods
open RitzPk.Completion.HighDim.SourceRelative
open scoped Classical

variable {p M : ℕ}

/-- The original finite routing construction can be made at any smaller
positive radius, with new skeleton-centred cubes and the same entrances. -/
theorem cubicalRoutingSeed_exists_radius_le (hp : 0 < p)
    (hlarge : 100*100^p < M) (σ : Fin (childCount p M) → Bool)
    {η : ℝ} (hη : 0 < η) :
    ∃ Q : CubicalRoutingSeed hp hlarge σ, Q.radius ≤ η := by
  obtain ⟨Q₀⟩ := cubicalRoutingSeed_exists hp hlarge σ
  let δ := min Q₀.radius η
  have hδ : 0 < δ := lt_min Q₀.radius_pos hη
  choose S hcentre hcover using fun a =>
    exists_finite_cube_cover (routingSkeleton_compact hp σ a) hδ
  refine ⟨{
    radius := δ
    radius_pos := hδ
    centres := S
    centre_mem := hcentre
    cover := hcover
    thickening_inside := fun a =>
      (cthickening_mono (min_le_left Q₀.radius η) _).trans (Q₀.thickening_inside a)
    separated := ?_ },min_le_right _ _⟩
  intro a b hab
  exact (Q₀.separated hab).mono
    (cthickening_mono (min_le_left Q₀.radius η) _)
    (cthickening_mono (min_le_left Q₀.radius η) _)

namespace NetworkTrialPatches
variable {hp : 0 < p} {hlarge : 100*100^p < M}
  {σ : Fin (childCount p M) → Bool} (P : NetworkTrialPatches hp hlarge σ)

/-- This is a newly constructed seed, not a smallness premise imposed on
an arbitrary previously chosen routed region. -/
theorem adapted_cubical_seed_exists :
    ∃ Q : CubicalRoutingSeed hp hlarge σ,
      ∀ a, Prod.fst '' Q.carrier a ⊆ P.flat a := by
  have hclear (a : Fin 3) : ∃ δ > 0,
      cthickening δ (routingSkeletonHull hp hlarge σ a) ⊆ P.flat a :=
    (routingSkeletonHull_compact hp hlarge σ a).exists_cthickening_subset_open
      (P.flat_open a) (P.hull_subset a)
  choose δ hδ hcontain using hclear
  obtain ⟨η,hη,hηδ⟩ := finite_positive_radius Finset.univ δ (fun a _ => hδ a)
  obtain ⟨Q,hQ⟩ := cubicalRoutingSeed_exists_radius_le hp hlarge σ hη
  refine ⟨Q,?_⟩
  intro a
  exact (Q.projected_carrier_subset a).trans
    ((cthickening_mono (hQ.trans (hηδ a (Finset.mem_univ a))) _).trans (hcontain a))

def fullExpr : Expr (Ambient p) :=
  P.profileExpr.intervalClip (rootTrialExpr p) (trialNormalRadiusExpr p M)

def full : Ambient p → ℝ := P.fullExpr.eval

theorem full_formula (x : Ambient p) : P.full x=intervalClip (P.profile x.1)
    (PacketParameters.ridge (x.1 0)) (trialNormalRadius M x.2) := by
  simp only [full,fullExpr,Expr.intervalClip_eval,P.profileExpr_eval,
    rootTrialExpr_eval,trialNormalRadiusExpr_eval]

theorem full_continuous : Continuous P.full := Expr.eval_continuous _

theorem full_mem_unit (x : Ambient p) : P.full x ∈ Icc (0 : ℝ) 1 := by
  rw [P.full_formula]
  exact intervalClip_mem_unit (P.profile_mem_unit x.1) (packet_ridge_mem_unit _)
    (trialNormalRadius_nonneg M x.2)

theorem full_on_slab {x : Ambient p} (hx : |x.2| ≤ 2*scale M) :
    P.full x=P.profile x.1 := by
  rw [P.full_formula]
  exact intervalClip_wide (P.profile_mem_unit x.1) (packet_ridge_mem_unit _)
    (trialNormalRadius_wide hp hlarge hx)

theorem full_on_moving_slab {a₀ : ℝ} (ha : a₀ ≤ scale M)
    {x : Ambient p} (hx : |x.2| ≤ 2*a₀) : P.full x=P.profile x.1 :=
  P.full_on_slab (by linarith)

theorem full_on_root_frontier {x : Ambient p} (hx : x ∈ frontier (rootOpen p M)) :
    P.full x=PacketParameters.ridge (x.1 0) := by
  rw [P.full_formula]
  by_cases hs : 1 ≤ |x.2|
  · rw [trialNormalRadius_zero hp hlarge hs,intervalClip_zero]
  · have hz := frontier_projected_mem_rootSlabProjection hx
      (show |x.2| < 2 by linarith)
    rw [P.profile_on_root_projection hz]
    exact intervalClip_self _ _ (trialNormalRadius_nonneg M x.2)

theorem full_on_closed_child (i : Fin (childCount p M)) {x : Ambient p}
    (hx : x ∈ closure (rootOpen p M)) :
    P.full (childProduct hp hlarge i x)=
      (1/2 : ℝ)*PacketParameters.ridge (x.1 0)+(if σ i then 1/2 else 0) := by
  have hbox := closedChildProduct_subset_box hp hlarge i ⟨x,hx,rfl⟩
  have hslab : |(childProduct hp hlarge i x).2| ≤ 2*scale M :=
    abs_le.mpr ⟨by linarith [hbox.2.1],hbox.2.2⟩
  rw [P.full_on_slab hslab,P.profile_on_child_box i hbox.1,
    childTrialValue_childProduct hp hlarge]

theorem full_on_child_frontier (i : Fin (childCount p M)) {x : Ambient p}
    (hx : x ∈ frontier (rootOpen p M)) :
    P.full (childProduct hp hlarge i x)=
      (1/2 : ℝ)*PacketParameters.ridge (x.1 0)+(if σ i then 1/2 else 0) :=
  P.full_on_closed_child i (frontier_subset_closure hx)

theorem full_compression_invariant (a₀ r₀ h : ℝ)
    (ha : 0 < a₀) (ha' : a₀ ≤ scale M) (hr : 0 < r₀)
    (hh : 0 < h) (hh' : h ≤ 1) :
    P.full ∘ (ambientCompression hp hlarge a₀ r₀ h ha hr hh hh').symm=P.full := by
  apply central_trial_invariance (ambientRadius p M (parentWidth p M) a₀ r₀) a₀ h
    (fun z => (ambientRadius_bounds hp hlarge ha hr z).1)
    (fun z => (ambientRadius_bounds hp hlarge ha hr z).2)
    (ambientRadius_continuous p M _ a₀ r₀) hh hh' P.full
  intro z s t hs ht
  rw [P.full_on_moving_slab ha' hs,P.full_on_moving_slab ha' ht]

def constantOpen (a : Fin 3) : Set (Ambient p) :=
  Prod.fst ⁻¹' P.flat a ∩ {x : Ambient p | |x.2| < 2*scale M}

theorem constantOpen_open (a : Fin 3) : IsOpen (P.constantOpen a) :=
  ((P.flat_open a).preimage continuous_fst).inter
    (isOpen_lt continuous_snd.abs continuous_const)

theorem constantOpen_disjoint : Pairwise (fun a b =>
    Disjoint (P.constantOpen a) (P.constantOpen b)) := by
  intro a b hab
  exact Set.disjoint_left.mpr (fun _ ha hb =>
    Set.disjoint_left.mp (P.flat_disjoint hab) ha.1 hb.1)

theorem full_constant_on_open (a : Fin 3) {x : Ambient p} (hx : x ∈ P.constantOpen a) :
    P.full x=networkOwnerValue a := by
  rw [P.full_on_slab hx.2.le,P.profile_on_flat a hx.1]

/-- The same constant neighborhood is preserved by every admissible
compression.  Its tangential part is fixed and its normal endpoints are
outside the moving support; no positive width is chosen here. -/
theorem constantOpen_compression_mem_iff (a : Fin 3) (a₀ r₀ h : ℝ)
    (ha : 0 < a₀) (ha' : a₀ ≤ scale M) (hr : 0 < r₀)
    (hh : 0 < h) (hh' : h ≤ 1) (x : Ambient p) :
    ambientCompression hp hlarge a₀ r₀ h ha hr hh hh' x ∈ P.constantOpen a ↔
      x ∈ P.constantOpen a := by
  let b := ambientRadius p M (parentWidth p M) a₀ r₀ x.1
  have hb := ambientRadius_bounds hp hlarge ha hr x.1
  have ht := (scale_small_of_large hp hlarge).1
  have hleft : ScaleCompression.phi b h (-2*scale M)= -2*scale M :=
    ScaleCompression.phi_fixed hb.1 (by
      rw [abs_of_nonpos (by linarith)]
      dsimp [b] at hb ⊢
      linarith [hb.2])
  have hright : ScaleCompression.phi b h (2*scale M)=2*scale M :=
    ScaleCompression.phi_fixed hb.1 (by
      rw [abs_of_nonneg (by positivity)]
      dsimp [b] at hb ⊢
      linarith [hb.2])
  change (x.1 ∈ P.flat a ∧ |ScaleCompression.phi b h x.2| < 2*scale M) ↔
    (x.1 ∈ P.flat a ∧ |x.2| < 2*scale M)
  apply and_congr_right'
  simpa only [mem_Ioo,abs_lt,neg_mul,b] using phi_interval_open (s := x.2) hb.1 hh hh' hleft hright

theorem constantOpen_compression_image (a : Fin 3) (a₀ r₀ h : ℝ)
    (ha : 0 < a₀) (ha' : a₀ ≤ scale M) (hr : 0 < r₀)
    (hh : 0 < h) (hh' : h ≤ 1) :
    ambientCompression hp hlarge a₀ r₀ h ha hr hh hh' '' P.constantOpen a=
      P.constantOpen a := by
  let F := ambientCompression hp hlarge a₀ r₀ h ha hr hh hh'
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact (P.constantOpen_compression_mem_iff a a₀ r₀ h ha ha' hr hh hh' x).mpr hx
  · intro y hy
    refine ⟨F.symm y,?_,F.apply_symm_apply y⟩
    apply (P.constantOpen_compression_mem_iff a a₀ r₀ h ha ha' hr hh hh' (F.symm y)).mp
    simpa only [show ambientCompression hp hlarge a₀ r₀ h ha hr hh hh'=F from rfl,
      F.apply_symm_apply] using hy

theorem carrier_subset_constantOpen (Q : CubicalRoutingSeed hp hlarge σ)
    (hQ : ∀ a, Prod.fst '' Q.carrier a ⊆ P.flat a) (a : Fin 3) :
    Q.carrier a ⊆ P.constantOpen a := by
  intro x hx
  refine ⟨hQ a ⟨x,hx,rfl⟩,?_⟩
  have hs := Q.carrier_slab a hx
  have ht := scale_small_of_large hp hlarge
  have hsq := mul_lt_mul_of_pos_left ht.2.1 ht.1
  change |x.2| < scale M*(scale M/8)/4 at hs
  change |x.2| < 2*scale M
  nlinarith [ht.1]

/-- True root and child contacts remain allowed: only relative
clearance in the closed frame is used to control complete vertex stars. -/
theorem constant_network_star_radius (Q : CubicalRoutingSeed hp hlarge σ)
    (hQ : ∀ a, Prod.fst '' Q.carrier a ⊆ P.flat a) :
    ∃ ε > 0, ∀ a, ∀ S : Set (Ambient p),
      S ⊆ closure (packetFrameProduct hp hlarge) →
      (S ∩ Q.carrier a).Nonempty →
      (∀ x ∈ S, ∀ y ∈ S, dist x y < ε) →
      S ⊆ closure (packetFrameProduct hp hlarge) ∩ P.constantOpen a := by
  apply exists_relative_star_radius (closure (packetFrameProduct hp hlarge))
    Q.carrier P.constantOpen Q.carrier_compact P.constantOpen_open
  intro a x hx
  refine ⟨?_,P.carrier_subset_constantOpen Q hQ a hx⟩
  rw [← Q.closure_region a] at hx
  exact closure_mono (Q.region_inside a) hx

end NetworkTrialPatches

/-- Actual joint choice of a full trial and a compatible finite routed
seed, before any triangulation, shear or positive compression width. -/
theorem constant_network_trial_exists (hp : 0 < p) (hlarge : 100*100^p < M)
    (σ : Fin (childCount p M) → Bool) :
    ∃ P : NetworkTrialPatches hp hlarge σ, ∃ Q : CubicalRoutingSeed hp hlarge σ,
      (∀ a, Prod.fst '' Q.carrier a ⊆ P.flat a) ∧
      (∀ a, Q.carrier a ⊆ P.constantOpen a) ∧
      (∀ a x, x ∈ P.constantOpen a → P.full x=networkOwnerValue a) := by
  obtain ⟨P⟩ := networkTrialPatches_exists hp hlarge σ
  obtain ⟨Q,hQ⟩ := P.adapted_cubical_seed_exists
  exact ⟨P,Q,hQ,P.carrier_subset_constantOpen Q hQ,P.full_constant_on_open⟩

end RitzPk.PacketPacking
