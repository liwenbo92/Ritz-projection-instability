import RitzPk.Completion.HighDim.PacketConstantNetworkMesh

/-!
# Complete true boundary subcomplex and zero normal network contacts

The whole root and every literal copied child boundary cover the true
frame frontier.  Their common-mesh restrictions produce an actual
boundary subcomplex.  Every network contact there lies in an original
complete port base and has normal coordinate zero, including its edges.
These facts are the boundary data for the genuine nodal shear coefficient.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.PacketPacking
open Set RitzMain.Geometry.Collar
open RitzPk.Completion.HighDim.SourceRelative RitzPk.Completion.PolyhedralNeighborhoods
open scoped Classical

variable {p M : ℕ} {hp : 0 < p} {hlarge : 100*100^p < M}
  {σ : Fin (childCount p M) → Bool}

namespace CubicalRoutingSeed
variable (Q : CubicalRoutingSeed hp hlarge σ)

theorem carrier_frontier_normal_zero (a : Fin 3) {x : Ambient p}
    (hx : x ∈ Q.carrier a) (hb : x ∈ frontier (packetFrameProduct hp hlarge)) : x.2=0 := by
  have hxcl : x ∈ closure (Q.region a) := by rwa [Q.closure_region a]
  rw [frontier_packetFrameProduct hp hlarge] at hb
  rcases hb with hroot|hchild
  · have hcontact : x ∈ closure (Q.region a) ∩ frontier (rootOpen p M) := ⟨hxcl,hroot⟩
    rw [Q.region_root_contacts a] at hcontact
    obtain ⟨b,hb⟩ := mem_iUnion.mp hcontact
    split_ifs at hb with he
    · exact hb.1
    · exact False.elim hb
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hchild
    have hcontact : x ∈ closure (Q.region a) ∩
        (childProduct hp hlarge i '' frontier (rootOpen p M)) := ⟨hxcl,hi⟩
    rw [Q.region_child_contacts a i] at hcontact
    obtain ⟨b,hb⟩ := mem_iUnion.mp hcontact
    split_ifs at hb with he
    · obtain ⟨y,hy,rfl⟩ := hb
      rw [childProduct_apply]
      change scale M*y.2=0
      rw [hy.1,mul_zero]
    · exact False.elim hb

end CubicalRoutingSeed

namespace ConstantNetworkMesh
variable {P : NetworkTrialPatches hp hlarge σ} {Q : CubicalRoutingSeed hp hlarge σ}
  {A : Z p} {a₀ r₀ ε : ℝ}
  {extra : Finset (RitzPk.AffineExpressions.Form (Ambient p) × RitzPk.AffineExpressions.Form (Ambient p))}
  (T : ConstantNetworkMesh P Q A a₀ r₀ extra ε)

def trueBoundary : _root_.Geometry.SimplicialComplex ℝ (Ambient p) :=
  hullRestriction T.frame (frontier (packetFrameProduct hp hlarge))

theorem trueBoundary_le : T.trueBoundary ≤ T.frame := fun _ hs => hs.1

theorem trueBoundary_finite : T.trueBoundary.faces.Finite :=
  hullRestriction_finite T.frame _ T.frame_finite

theorem trueBoundary_space : T.trueBoundary.space=frontier (packetFrameProduct hp hlarge) := by
  apply Set.Subset.antisymm (hullRestriction_space_subset T.frame _)
  intro x hx
  rw [frontier_packetFrameProduct hp hlarge] at hx
  have hadd (B : _root_.Geometry.SimplicialComplex ℝ (Ambient p))
      (hBF : B ≤ T.frame) (hB : B.space ⊆ frontier (packetFrameProduct hp hlarge))
      (hxB : x ∈ B.space) : x ∈ T.trueBoundary.space := by
    obtain ⟨s,hs,hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hxB
    exact _root_.Geometry.SimplicialComplex.mem_space_iff.mpr
      ⟨s,⟨hBF hs,(B.convexHull_subset_space hs).trans hB⟩,hxs⟩
  rcases hx with hroot|hchild
  · apply hadd T.root (le_of_restrictComplex_eq T.frame T.root _ T.frame_root)
    · rw [T.root_space,frontier_packetFrameProduct hp hlarge]
      exact subset_union_left
    · rwa [T.root_space]
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hchild
    let B := childBoundaryCopy hp hlarge T.root i
    have hBF : B ≤ T.frame := le_of_restrictComplex_eq T.frame B _ (T.child_copies i).2.2.2
    have hBspace : B.space=childProduct hp hlarge i '' frontier (rootOpen p M) := by
      dsimp only [B]
      rw [childBoundaryCopy_space,T.root_space]
    apply hadd B hBF
    · rw [hBspace,frontier_packetFrameProduct hp hlarge]
      exact (subset_iUnion (fun j => childProduct hp hlarge j '' frontier (rootOpen p M)) i).trans
        subset_union_right
    · rwa [hBspace]

theorem trueBoundary_vertices_normal_zero (s : Finset (Ambient p))
    (hs : s ∈ T.trueBoundary.faces) (x : Ambient p) (hx : x ∈ s)
    (hm : x ∈ ⋃ a, Q.carrier a) : x.2=0 := by
  obtain ⟨a,ha⟩ := mem_iUnion.mp hm
  apply Q.carrier_frontier_normal_zero a ha
  rw [← T.trueBoundary_space]
  exact T.trueBoundary.convexHull_subset_space hs (subset_convexHull ℝ _ hx)

end ConstantNetworkMesh
end RitzPk.PacketPacking
