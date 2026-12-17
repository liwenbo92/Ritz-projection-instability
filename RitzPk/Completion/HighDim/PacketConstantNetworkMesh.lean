import RitzPk.Completion.HighDim.PacketConstantNetworkTrial
import RitzPk.Completion.HighDim.PacketCommonMaterialMesh
import RitzPk.Completion.HighDim.ResolvedPolytopeRestrictions

noncomputable section
set_option autoImplicit false

namespace RitzPk.PacketPacking
open Set RitzPk.AffineExpressions RitzMain.Geometry.Collar
open RitzPk.Completion.HighDim.SourceRelative RitzPk.Completion.PolyhedralNeighborhoods
open scoped Classical

variable {p M : ℕ} {hp : 0 < p} {hlarge : 100*100^p < M}
  {σ : Fin (childCount p M) → Bool}

def packetNormalSlabTests (p M : ℕ) (a₀ : ℝ) :
    Finset (Form (Ambient p) × Form (Ambient p)) :=
  { (⟨ContinuousLinearMap.snd ℝ (Z p) ℝ,0⟩,⟨0,2*a₀⟩),
    (⟨ContinuousLinearMap.snd ℝ (Z p) ℝ,0⟩,⟨0,-2*a₀⟩),
    (⟨ContinuousLinearMap.snd ℝ (Z p) ℝ,0⟩,⟨0,2*scale M⟩),
    (⟨ContinuousLinearMap.snd ℝ (Z p) ℝ,0⟩,⟨0,-2*scale M⟩) }

/-- Every field is produced below from the actual scalar and finite
carrier constructions.  No full trace gate, spectral fact, shear or
completed material/compression witness is hidden in this intermediate. -/
structure ConstantNetworkMesh (P : NetworkTrialPatches hp hlarge σ)
    (Q : CubicalRoutingSeed hp hlarge σ) (A : Z p) (a₀ r₀ : ℝ)
    (extra : Finset (Form (Ambient p) × Form (Ambient p))) (ε : ℝ) where
  root : _root_.Geometry.SimplicialComplex ℝ (Ambient p)
  cap : _root_.Geometry.SimplicialComplex ℝ (Ambient p)
  frame : _root_.Geometry.SimplicialComplex ℝ (Ambient p)
  collar : _root_.Geometry.SimplicialComplex ℝ (Ambient p)
  outer : _root_.Geometry.SimplicialComplex ℝ (Ambient p)
  root_space : root.space=frontier (rootOpen p M)
  root_finite : root.faces.Finite
  cap_space : cap.space=closure (rootOpen p M)
  cap_finite : cap.faces.Finite
  frame_space : frame.space=closure (packetFrameProduct hp hlarge)
  frame_finite : frame.faces.Finite
  collar_space : collar.space=closure (packetInnerCollar p M)
  collar_finite : collar.faces.Finite
  outer_space : outer.space=frontier (innerCollarOuter p M)
  outer_finite : outer.faces.Finite
  outer_supporting : ∀ s ∈ outer.faces,
    ∃ G ∈ properSupportingFaces (innerCollarOuter p M),
      convexHull ℝ (s : Set (Ambient p)) ⊆ G
  cap_root : restrictComplex cap (frontier (rootOpen p M))=root
  frame_root : restrictComplex frame (frontier (rootOpen p M))=root
  collar_root : restrictComplex collar (frontier (rootOpen p M))=root
  collar_outer : restrictComplex collar (frontier (innerCollarOuter p M))=outer
  child_copies : ∀ i, let Ci := RitzMain.Geometry.simplicialComplexAffineImage cap (childProductAffine hp hlarge i) (childProductAffine_injective hp hlarge i)
    Ci.space=closedChildProduct hp hlarge i ∧ Ci.faces.Finite ∧
    restrictComplex Ci (childProduct hp hlarge i '' frontier (rootOpen p M))=
      childBoundaryCopy hp hlarge root i ∧
    restrictComplex frame (childProduct hp hlarge i '' frontier (rootOpen p M))=
      childBoundaryCopy hp hlarge root i
  network_space : ∀ a,
    (hullRestriction frame (Q.carrier a)).space=closure (Q.region a)
  trial_piece : ∀ K : _root_.Geometry.SimplicialComplex ℝ (Ambient p),
    K=cap ∨ K=frame ∨ K=collar → ∀ s ∈ K.faces,
      ∃ f : Form (Ambient p), ∀ x ∈ convexHull ℝ (s : Set (Ambient p)),P.full x=f.eval x
  compression_piece : ∀ K : _root_.Geometry.SimplicialComplex ℝ (Ambient p),
    K=cap ∨ K=frame ∨ K=collar → ∀ s ∈ K.faces, ∀ h : ℝ,
      ∃ g : Ambient p →ᵃ[ℝ] Ambient p, ∀ x ∈ convexHull ℝ (s : Set (Ambient p)),
        (x.1,ScaleCompression.phi (ambientRadius p M A a₀ r₀ x.1) h x.2)=g x
  comparisons : ∀ K : _root_.Geometry.SimplicialComplex ℝ (Ambient p),
    K=cap ∨ K=frame ∨ K=collar → ∀ s ∈ K.faces,
      ∀ q ∈ extra ∪ packetNormalSlabTests p M a₀,
        UniformComparison (convexHull ℝ (s : Set (Ambient p))) q
  cell_small : ∀ K : _root_.Geometry.SimplicialComplex ℝ (Ambient p),
    K=cap ∨ K=frame ∨ K=collar → ∀ s ∈ K.faces,
      ∀ x ∈ convexHull ℝ (s : Set (Ambient p)),
      ∀ y ∈ convexHull ℝ (s : Set (Ambient p)),dist x y < ε
  carrier_stars : ∀ a, ∀ s ∈ frame.faces,
    (convexHull ℝ (s : Set (Ambient p)) ∩ Q.carrier a).Nonempty →
      convexHull ℝ (s : Set (Ambient p)) ⊆
        closure (packetFrameProduct hp hlarge) ∩ P.constantOpen a

namespace NetworkTrialPatches
variable (P : NetworkTrialPatches hp hlarge σ)

/-- The seed and profile are fixed before this mesh choice.  In
particular the original whole-carrier restrictions and every constant
star belong to the very same frame complex. -/
theorem constant_network_mesh_exists (Q : CubicalRoutingSeed hp hlarge σ)
    (hQ : ∀ a, Prod.fst '' Q.carrier a ⊆ P.flat a)
    (A : Z p) (a₀ r₀ : ℝ)
    (extra : Finset (Form (Ambient p) × Form (Ambient p)))
    {ε : ℝ} (hε : 0 < ε) : Nonempty (ConstantNetworkMesh P Q A a₀ r₀ extra ε) := by
  obtain ⟨δ,hδ,hstar⟩ := P.constant_network_star_radius Q hQ
  let pieces : (Σ a : Fin 3, Q.PieceIndex a) → Set (Ambient p) :=
    fun b => Q.piece b.1 b.2
  obtain ⟨supportTests,hsupport⟩ := finite_polytope_restriction_tests pieces
    (fun b => Q.piece_finite_vertex_hull b.1 b.2)
    (fun b => Q.piece_interior_nonempty b.1 b.2)
  let tests := P.fullExpr.tests ∪ supportTests ∪ (extra ∪ packetNormalSlabTests p M a₀)
  obtain ⟨B,C,F,L,O,hB,hBfin,hC,hCfin,hF,hFfin,hL,hLfin,hO,hOfin,
    hOface,hCB,hFB,hLB,hLO,hchild,hresolved⟩ :=
    packet_common_cap_frame_inner_collar hp hlarge A a₀ r₀ tests (lt_min hε hδ)
  have htestsF : ∀ s ∈ F.faces, ∀ q ∈ supportTests,
      UniformComparison (convexHull ℝ (s : Set (Ambient p))) q := by
    intro s hs q hq
    exact (hresolved F (Or.inr (Or.inl rfl))).2.1 s hs q
      (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hq))))
  have hcarrier (a : Fin 3) : Q.carrier a ⊆ F.space := by
    rw [hF,← Q.closure_region a]
    exact closure_mono (Q.region_inside a)
  have hpieces (a : Fin 3) (b : Q.PieceIndex a) :
      (hullRestriction F (Q.piece a b)).space=Q.piece a b := by
    have hsub : Q.piece a b ⊆ F.space := by
      intro x hx
      apply hcarrier a
      rw [Q.carrier_eq_union_pieces a]
      exact mem_iUnion.mpr ⟨b,hx⟩
    exact (hsupport F htestsF ⟨a,b⟩).trans (inter_eq_right.mpr hsub)
  refine ⟨{
    root := B, cap := C, frame := F, collar := L, outer := O
    root_space := hB, root_finite := hBfin
    cap_space := hC, cap_finite := hCfin
    frame_space := hF, frame_finite := hFfin
    collar_space := hL, collar_finite := hLfin
    outer_space := hO, outer_finite := hOfin
    outer_supporting := hOface
    cap_root := hCB, frame_root := hFB, collar_root := hLB, collar_outer := hLO
    child_copies := hchild
    network_space := ?_
    trial_piece := ?_
    compression_piece := fun K hK => (hresolved K hK).1
    comparisons := ?_
    cell_small := ?_
    carrier_stars := ?_ }⟩
  · intro a
    rw [Q.closure_region a,Q.carrier_eq_union_pieces a]
    exact hullRestriction_space_iUnion F (Q.piece a) (hpieces a)
  · intro K hK s hs
    obtain ⟨f,_hf,hf⟩ := exists_piece_on P.fullExpr (convexHull ℝ (s : Set (Ambient p)))
      (fun q hq => (hresolved K hK).2.1 s hs q
        (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hq)))))
    exact ⟨f,hf⟩
  · intro K hK s hs q hq
    exact (hresolved K hK).2.1 s hs q (Finset.mem_union.mpr (Or.inr hq))
  · intro K hK s hs x hx y hy
    exact ((hresolved K hK).2.2 s hs x hx y hy).trans_le (min_le_left _ _)
  · intro a s hs hmeet
    apply hstar a (convexHull ℝ (s : Set (Ambient p)))
      (by rw [← hF]; exact F.convexHull_subset_space hs) hmeet
    intro x hx y hy
    exact ((hresolved F (Or.inr (Or.inl rfl))).2.2 s hs x hx y hy).trans_le
      (min_le_right _ _)

end NetworkTrialPatches

/-- Unconditional actual output at the packet hypotheses.  The positive
compression parameter is absent from every choice in this theorem. -/
theorem constant_network_geometry_exists (hp : 0 < p) (hlarge : 100*100^p < M)
    (σ : Fin (childCount p M) → Bool) (A : Z p) (a₀ r₀ : ℝ)
    (extra : Finset (Form (Ambient p) × Form (Ambient p)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : NetworkTrialPatches hp hlarge σ, ∃ Q : CubicalRoutingSeed hp hlarge σ,
      (∀ a, Prod.fst '' Q.carrier a ⊆ P.flat a) ∧
      Nonempty (ConstantNetworkMesh P Q A a₀ r₀ extra ε) := by
  obtain ⟨P⟩ := networkTrialPatches_exists hp hlarge σ
  obtain ⟨Q,hQ⟩ := P.adapted_cubical_seed_exists
  exact ⟨P,Q,hQ,P.constant_network_mesh_exists Q hQ A a₀ r₀ extra hε⟩

namespace ConstantNetworkMesh
variable {P : NetworkTrialPatches hp hlarge σ} {Q : CubicalRoutingSeed hp hlarge σ}
  {A : Z p} {a₀ r₀ ε : ℝ} {extra : Finset (Form (Ambient p) × Form (Ambient p))}
  (T : ConstantNetworkMesh P Q A a₀ r₀ extra ε)

theorem trial_constant_on_incident_cell (a : Fin 3) {s : Finset (Ambient p)}
    (hs : s ∈ T.frame.faces)
    (hmeet : (convexHull ℝ (s : Set (Ambient p)) ∩ Q.carrier a).Nonempty) :
    ∀ x ∈ convexHull ℝ (s : Set (Ambient p)),P.full x=networkOwnerValue a := by
  intro x hx
  exact P.full_constant_on_open a (T.carrier_stars a s hs hmeet hx).2

theorem network_finite (a : Fin 3) :
    (hullRestriction T.frame (Q.carrier a)).faces.Finite :=
  hullRestriction_finite T.frame (Q.carrier a) T.frame_finite

end ConstantNetworkMesh
end RitzPk.PacketPacking
