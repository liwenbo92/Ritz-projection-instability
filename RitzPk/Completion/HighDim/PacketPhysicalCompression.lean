import RitzPk.Completion.HighDim.PacketCentralStars
import RitzPk.Completion.Core.CoordinateCompressionEnergy

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim
open Set RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzPk.PacketPacking
open scoped Classical

/-- A finite complex filling an actual open closure needs affine
formulas only on whole top cells.  Injectivity on their nonempty interiors
forces injective ambient affine representatives, including all lower faces. -/
theorem faceAffine_of_open_closure_top_pieces {d : ℕ}
    (K : _root_.Geometry.SimplicialComplex ℝ (E d))
    (hfinite : K.faces.Finite) (U : Set (E d)) (hU : IsOpen U)
    (hspace : K.space=closure U) (F : E d → E d) (hF : Function.Injective F)
    (hpiece : ∀ s : simplicialTopCells K,
      ∃ a : E d →ᵃ[ℝ] E d, EqOn F a (simplicialTopCellHull K s)) :
    IsFaceAffine K F := by
  intro s hs
  obtain ⟨t,ht,hst,hcard⟩ := finite_complex_face_contained_full_face_of_open_closure
    K hfinite U hU hspace hs
  let T : simplicialTopCells K := ⟨t,ht,by simpa [E,finrank_euclideanSpace_fin] using hcard⟩
  obtain ⟨a,ha⟩ := hpiece T
  have hint : (interior (simplicialTopCellHull K T)).Nonempty := by
    change (interior (convexHull ℝ (T.val : Set (E d)))).Nonempty
    rw [← range_physicalTopCellBasis K T]
    exact affineBasisHull_interior_nonempty (physicalTopCellBasis K T)
  exact ⟨a,affineMap_injective_of_eqOn_of_interior_nonempty hF a hint ha,
    ha.mono (convexHull_mono hst)⟩

end RitzPk.Completion.HighDim

namespace RitzPk.PacketPacking
open Set RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzPk.Completion RitzPk.Completion.HighDim
open scoped Classical

variable {n M : ℕ}

/-- The original canonical ambient compression in actual Euclidean
coordinates.  No new material or mesh assumption is built into this map. -/
def packetPhysicalCompression (hp : 0 < n) (hlarge : 100*100^n < M)
    (a₀ r₀ h : ℝ) (ha : 0 < a₀) (hr : 0 < r₀) (hh : 0 < h) (hh' : h ≤ 1) :
    E (n+2) ≃ₜ E (n+2) :=
  ((coordHomeomorph n).trans
    (ambientCompression hp hlarge a₀ r₀ h ha hr hh hh')).trans (coordHomeomorph n).symm

@[simp] theorem packetPhysicalCompression_apply
    (hp : 0 < n) (hlarge : 100*100^n < M)
    (a₀ r₀ h : ℝ) (ha : 0 < a₀) (hr : 0 < r₀) (hh : 0 < h) (hh' : h ≤ 1)
    (x : E (n+2)) :
    packetPhysicalCompression hp hlarge a₀ r₀ h ha hr hh hh' x=
      joinCoord n ((splitCoord n x).1,
        ScaleCompression.phi (ambientRadius n M (parentWidth n M) a₀ r₀
          (splitCoord n x).1) h (splitCoord n x).2) := rfl

@[simp] theorem split_packetPhysicalCompression
    (hp : 0 < n) (hlarge : 100*100^n < M)
    (a₀ r₀ h : ℝ) (ha : 0 < a₀) (hr : 0 < r₀) (hh : 0 < h) (hh' : h ≤ 1)
    (x : E (n+2)) :
    splitCoord n (packetPhysicalCompression hp hlarge a₀ r₀ h ha hr hh hh' x)=
      ((splitCoord n x).1,
        ScaleCompression.phi (ambientRadius n M (parentWidth n M) a₀ r₀
          (splitCoord n x).1) h (splitCoord n x).2) := by
  rw [packetPhysicalCompression_apply,split_join]

/-- The fixed coordinate image of a source affine representative. -/
def physicalAffineFormula (g : Ambient n →ᵃ[ℝ] Ambient n) :
    E (n+2) →ᵃ[ℝ] E (n+2) :=
  (coordLinearEquiv n).symm.toAffineEquiv.toAffineMap.comp
    (g.comp (coordLinearEquiv n).toAffineEquiv.toAffineMap)

@[simp] theorem physicalAffineFormula_apply
    (g : Ambient n →ᵃ[ℝ] Ambient n) (x : E (n+2)) :
    physicalAffineFormula g x=joinCoord n (g (splitCoord n x)) := rfl

/-- Exact central identity, valid at the closed interfaces as well. -/
theorem packetPhysicalCompression_central
    (hp : 0 < n) (hlarge : 100*100^n < M)
    (a₀ r₀ h : ℝ) (ha : 0 < a₀) (hr : 0 < r₀) (hh : 0 < h) (hh' : h ≤ 1)
    {x : E (n+2)}
    (hz : (splitCoord n x).1 ∈ rootBox n (parentWidth n M) 0)
    (hs : |sourcePhysicalNormal n x| ≤ scale M*a₀) :
    packetPhysicalCompression hp hlarge a₀ r₀ h ha hr hh hh' x=
      coordinateCompressionLinear (Fin.last (n+1)) h x := by
  have hrad := ambientRadius_lower_on_rootBox hp hlarge a₀ r₀ ha hz
  have hcentral : |(splitCoord n x).2| ≤
      ambientRadius n M (parentWidth n M) a₀ r₀ (splitCoord n x).1 := hs.trans hrad
  rw [packetPhysicalCompression_apply,ScaleCompression.phi_central hcentral]
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [joinCoord,coordinateCompressionLinear_apply_coordinate,splitCoord]
  · simp [joinCoord,coordinateCompressionLinear_apply_coordinate,splitCoord,
      Fin.castSucc_ne_last]

/-- Source comparison data are transported to literal physical top cells.
The map remains the same canonical ambient homeomorphism on all cells. -/
theorem physicalCompression_faceAffine_of_source
    (hp : 0 < n) (hlarge : 100*100^n < M)
    (a₀ r₀ h : ℝ) (ha : 0 < a₀) (hr : 0 < r₀) (hh : 0 < h) (hh' : h ≤ 1)
    (K : _root_.Geometry.SimplicialComplex ℝ (Ambient n)) (hKfin : K.faces.Finite)
    (U : Set (Ambient n)) (hU : IsOpen U) (hKspace : K.space=closure U)
    (hpiece : ∀ s ∈ K.faces, ∃ g : Ambient n →ᵃ[ℝ] Ambient n,
      ∀ x ∈ convexHull ℝ (s : Set (Ambient n)),
        (x.1,ScaleCompression.phi (ambientRadius n M (parentWidth n M) a₀ r₀ x.1) h x.2)=g x) :
    IsFaceAffine (sourcePhysicalComplex K)
      (packetPhysicalCompression hp hlarge a₀ r₀ h ha hr hh hh') := by
  let C := packetPhysicalCompression hp hlarge a₀ r₀ h ha hr hh hh'
  have hspace : (sourcePhysicalComplex K).space=
      closure ((coordHomeomorph n).symm '' U) := by
    rw [sourcePhysicalComplex,simplicialComplexAffineImage_space,hKspace]
    exact (coordHomeomorph n).symm.image_closure U
  apply faceAffine_of_open_closure_top_pieces (sourcePhysicalComplex K)
    (simplicialComplexAffineImage_finite_faces K (joinCoordinateAffine n)
      (joinCoordinateAffine_injective n) hKfin)
    ((coordHomeomorph n).symm '' U) ((coordHomeomorph n).symm.isOpenMap U hU)
    hspace C C.injective
  intro s
  obtain ⟨t,ht,hts⟩ := (simplicialComplexAffineImage_mem_faces K
    (joinCoordinateAffine n) (joinCoordinateAffine_injective n) s.val).mp s.property.1
  obtain ⟨g,hg⟩ := hpiece t ht
  refine ⟨physicalAffineFormula g,?_⟩
  intro x hx
  change x ∈ convexHull ℝ (s.val : Set (E (n+2))) at hx
  rw [hts,convexHull_finset_affineImage] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  change joinCoord n ((splitCoord n (joinCoord n y)).1,
      ScaleCompression.phi (ambientRadius n M (parentWidth n M) a₀ r₀
        (splitCoord n (joinCoord n y)).1) h (splitCoord n (joinCoord n y)).2)=
    joinCoord n (g (splitCoord n (joinCoord n y)))
  rw [split_join,hg y hy]

namespace ConstantNetworkMesh
variable {hp : 0 < n} {hlarge : 100*100^n < M}
  {σ : Fin (childCount n M) → Bool}
  {P : NetworkTrialPatches hp hlarge σ} {Q : CubicalRoutingSeed hp hlarge σ}
  {a₀ r₀ ε : ℝ}
  {extra : Finset (AffineExpressions.Form (Ambient n) × AffineExpressions.Form (Ambient n))}
  (T : ConstantNetworkMesh P Q (parentWidth n M) a₀ r₀ extra ε)

theorem physicalCompression_cap_faceAffine
    (h : ℝ) (ha : 0 < a₀) (hr : 0 < r₀) (hh : 0 < h) (hh' : h ≤ 1) :
    IsFaceAffine (sourcePhysicalComplex T.cap)
      (packetPhysicalCompression hp hlarge a₀ r₀ h ha hr hh hh') :=
  physicalCompression_faceAffine_of_source hp hlarge a₀ r₀ h ha hr hh hh'
    T.cap T.cap_finite (rootOpen n M) (rootOpen_isOpen n M) T.cap_space
    (fun s hs => T.compression_piece T.cap (Or.inl rfl) s hs h)

theorem physicalCompression_frame_faceAffine
    (h : ℝ) (ha : 0 < a₀) (hr : 0 < r₀) (hh : 0 < h) (hh' : h ≤ 1) :
    IsFaceAffine T.physicalFrame
      (packetPhysicalCompression hp hlarge a₀ r₀ h ha hr hh hh') :=
  physicalCompression_faceAffine_of_source hp hlarge a₀ r₀ h ha hr hh hh'
    T.frame T.frame_finite (packetFrameProduct hp hlarge)
    (packetFrameProduct_isOpen hp hlarge) T.frame_space
    (fun s hs => T.compression_piece T.frame (Or.inr (Or.inl rfl)) s hs h)

theorem physicalCompression_collar_faceAffine
    (h : ℝ) (ha : 0 < a₀) (hr : 0 < r₀) (hh : 0 < h) (hh' : h ≤ 1) :
    IsFaceAffine (sourcePhysicalComplex T.collar)
      (packetPhysicalCompression hp hlarge a₀ r₀ h ha hr hh hh') :=
  physicalCompression_faceAffine_of_source hp hlarge a₀ r₀ h ha hr hh hh'
    T.collar T.collar_finite (packetInnerCollar n M) (packetInnerCollar_isOpen n M) T.collar_space
    (fun s hs => T.compression_piece T.collar (Or.inr (Or.inr rfl)) s hs h)

end ConstantNetworkMesh
end RitzPk.PacketPacking
