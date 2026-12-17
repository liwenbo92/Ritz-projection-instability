import RitzPk.Completion.HighDim.PacketCommonFrameCap
import RitzPk.Completion.HighDim.PacketInnerCollarMesh
import RitzMain.Geometry.CommonSubcomplexGluing

noncomputable section
set_option autoImplicit false

namespace RitzPk.PacketPacking
open Set RitzPk.AffineExpressions RitzMain.Geometry.Collar
open RitzPk.Completion.HighDim.SourceRelative
open scoped Classical

theorem packet_common_cap_frame_inner_collar {p M : ℕ}
    (hp : 0 < p) (hlarge : 100*100^p < M)
    (A : Z p) (a₀ r₀ : ℝ)
    (extra : Finset (Form (Ambient p) × Form (Ambient p)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B C F L O : _root_.Geometry.SimplicialComplex ℝ (Ambient p),
      B.space=frontier (rootOpen p M) ∧ B.faces.Finite ∧
      C.space=closure (rootOpen p M) ∧ C.faces.Finite ∧
      F.space=closure (packetFrameProduct hp hlarge) ∧ F.faces.Finite ∧
      L.space=closure (packetInnerCollar p M) ∧ L.faces.Finite ∧
      O.space=frontier (innerCollarOuter p M) ∧ O.faces.Finite ∧
      (∀ s ∈ O.faces, ∃ G ∈ properSupportingFaces (innerCollarOuter p M),
        convexHull ℝ (s : Set (Ambient p)) ⊆ G) ∧
      restrictComplex C (frontier (rootOpen p M))=B ∧
      restrictComplex F (frontier (rootOpen p M))=B ∧
      restrictComplex L (frontier (rootOpen p M))=B ∧
      restrictComplex L (frontier (innerCollarOuter p M))=O ∧
      (∀ i, let Ci := RitzMain.Geometry.simplicialComplexAffineImage C (childProductAffine hp hlarge i) (childProductAffine_injective hp hlarge i)
        Ci.space=closedChildProduct hp hlarge i ∧ Ci.faces.Finite ∧
        restrictComplex Ci (childProduct hp hlarge i '' frontier (rootOpen p M))=
          childBoundaryCopy hp hlarge B i ∧
        restrictComplex F (childProduct hp hlarge i '' frontier (rootOpen p M))=
          childBoundaryCopy hp hlarge B i) ∧
      (∀ K : _root_.Geometry.SimplicialComplex ℝ (Ambient p), K=C ∨ K=F ∨ K=L →
        (∀ s ∈ K.faces, ∀ h : ℝ, ∃ g : Ambient p →ᵃ[ℝ] Ambient p,
          ∀ x ∈ convexHull ℝ (s : Set (Ambient p)),
            (x.1,ScaleCompression.phi (ambientRadius p M A a₀ r₀ x.1) h x.2)=g x) ∧
        (∀ s ∈ K.faces, ∀ q ∈ extra,
          UniformComparison (convexHull ℝ (s : Set (Ambient p))) q) ∧
        (∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set (Ambient p)),
          ∀ y ∈ convexHull ℝ (s : Set (Ambient p)), dist x y < ε)) := by
  obtain ⟨tests,O,hOspace,hOfinite,hOsub,hextra,extendCollar⟩ :=
    prepared_packet_inner_collar hp hlarge A a₀ r₀ extra hε
  obtain ⟨B,C,F,hBspace,hBfinite,hCspace,hCfinite,hFspace,hFfinite,
      hCroot,hFroot,hchild,hCaffine,hFaffine,hCsign,hFsign,hCsmall,hFsmall⟩ :=
    packet_common_cap_frame hp hlarge A a₀ r₀ tests hε
  have hBC : B ≤ C := le_of_restrictComplex_eq C B (frontier (rootOpen p M)) hCroot
  have hBsign : ∀ s ∈ B.faces, ∀ q ∈ tests,
      UniformComparison (convexHull ℝ (s : Set (Ambient p))) q :=
    fun s hs q hq => hCsign s (hBC hs) q hq
  obtain ⟨L,hLspace,hLfinite,hLroot,hLouter,hLaffine,hLsign,hLsmall⟩ :=
    extendCollar B hBspace hBfinite hBsign
  refine ⟨B,C,F,L,O,hBspace,hBfinite,hCspace,hCfinite,hFspace,hFfinite,
    hLspace,hLfinite,hOspace,hOfinite,hOsub,hCroot,hFroot,hLroot,hLouter,hchild,?_⟩
  intro K hK
  rcases hK with rfl|rfl|rfl
  · exact ⟨hCaffine,fun s hs q hq => hCsign s hs q (hextra hq),hCsmall⟩
  · exact ⟨hFaffine,fun s hs q hq => hFsign s hs q (hextra hq),hFsmall⟩
  · exact ⟨hLaffine,hLsign,hLsmall⟩

end RitzPk.PacketPacking
