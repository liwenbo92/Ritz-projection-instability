import RitzPk.Completion.HighDim.PacketPhysicalCompression

/-!
# Canonical compression is affine on the same facet-repaired mesh

Every active source top cell lies wholly inside the uniform central slab.
The shear preserves its normal coordinate and the actual frame.  Hence
canonical compression on its complete image is the single fixed map
(z,s) ↦ (z,h*s).  An inactive top cell is fixed pointwise and retains its
old compression formula.  This proves every actual image face affine for
all positive h on the same final mesh, without further subdivision.
The cap remains its original separate parent triangulation; it is not
mistakenly declared fixed by a shear supported in the frame it overlaps.
The common root and all child traces are fixed by the shear.
-/
noncomputable section
set_option autoImplicit false
open scoped NNReal

namespace RitzPk.PacketPacking.ConstantNetworkMesh
open Set RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzPk.Completion RitzPk.Completion.HighDim
open scoped Classical

variable {n M : ℕ} {hp : 0 < n} {hlarge : 100*100^n < M}
  {σ : Fin (childCount n M) → Bool}
  {P : NetworkTrialPatches hp hlarge σ} {Q : CubicalRoutingSeed hp hlarge σ}
  {r₀ ε : ℝ}
  {extra : Finset (AffineExpressions.Form (Ambient n) × AffineExpressions.Form (Ambient n))}
  (T : ConstantNetworkMesh P Q (parentWidth n M) (routingSlabWidth M) r₀ extra ε)

/-- The original canonical compression, evaluated on the final sheared
frame, has one injective affine formula on every complete actual face.
The normal-coordinate and frame-image assumptions are already outputs
of the actual nodal family, not added geometric existence assumptions. -/
theorem physicalCompression_on_sheared_frame
    (hε : ε ≤ centralStarDiameter M)
    {L : ℝ≥0} (hLip : LipschitzWith L
      (NodalShear.coefficient T.physicalFrame (sourcePhysicalNormal n)
        (⋃ a, T.physicalCarrier a)))
    (v : E (n+2)) (hsmall : L*‖v‖₊ < 1)
    (haF : IsFaceAffine T.physicalFrame
      (LocalizedShear.homeomorph
        (NodalShear.coefficient T.physicalFrame (sourcePhysicalNormal n)
          (⋃ a, T.physicalCarrier a)) v hLip hsmall))
    (hframe :
      let F := LocalizedShear.homeomorph
        (NodalShear.coefficient T.physicalFrame (sourcePhysicalNormal n)
          (⋃ a, T.physicalCarrier a)) v hLip hsmall
      F '' (T.physicalDomain : Set (E (n+2)))=(T.physicalDomain : Set (E (n+2))))
    (hnormal :
      let F := LocalizedShear.homeomorph
        (NodalShear.coefficient T.physicalFrame (sourcePhysicalNormal n)
          (⋃ a, T.physicalCarrier a)) v hLip hsmall
      ∀ x, sourcePhysicalNormal n (F x)=sourcePhysicalNormal n x)
    (h : ℝ) (hr : 0 < r₀) (hh : 0 < h) (hh' : h ≤ 1) :
    let F := LocalizedShear.homeomorph
      (NodalShear.coefficient T.physicalFrame (sourcePhysicalNormal n)
        (⋃ a, T.physicalCarrier a)) v hLip hsmall
    IsFaceAffine (piecewiseAffineComplexImage T.physicalFrame F F.injective haF)
      (packetPhysicalCompression hp hlarge (routingSlabWidth M) r₀ h
        (routingSlabWidth_bounds hp hlarge).1 hr hh hh') := by
  let F := LocalizedShear.homeomorph
    (NodalShear.coefficient T.physicalFrame (sourcePhysicalNormal n)
      (⋃ a, T.physicalCarrier a)) v hLip hsmall
  let C := packetPhysicalCompression hp hlarge (routingSlabWidth M) r₀ h
    (routingSlabWidth_bounds hp hlarge).1 hr hh hh'
  have hclosed : F '' closure (T.physicalDomain : Set (E (n+2)))=
      closure (T.physicalDomain : Set (E (n+2))) := by
    rw [F.image_closure,hframe]
  change IsFaceAffine (piecewiseAffineComplexImage T.physicalFrame F F.injective haF) C
  intro f hf
  obtain ⟨s,hs,rfl⟩ := hf
  obtain ⟨t,ht,hst,hcard⟩ := finite_complex_face_contained_full_face_of_open_closure
    T.physicalFrame T.physicalFrame_finite (T.physicalDomain : Set (E (n+2)))
    T.physicalDomain.isOpen T.physicalFrame_space hs
  let tF : simplicialTopCells T.physicalFrame :=
    ⟨t,ht,by simpa [E,finrank_euclideanSpace_fin] using hcard⟩
  rcases T.physical_topCell_central_or_fixed hε hLip v hsmall tF with hcentral|hfixed
  · refine ⟨(coordinateCompressionLinear (Fin.last (n+1)) h).toAffineMap,
      coordinateCompressionLinear_injective _ hh.ne',?_⟩
    intro y hy
    rw [haF.hull_image hs] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    have hxT : x ∈ simplicialTopCellHull T.physicalFrame tF := convexHull_mono hst hx
    have hFx : F x ∈ closure (T.physicalDomain : Set (E (n+2))) := by
      rw [← hclosed]
      refine ⟨x,?_,rfl⟩
      rw [← T.physicalFrame_space]
      exact T.physicalFrame.convexHull_subset_space hs hx
    apply packetPhysicalCompression_central hp hlarge (routingSlabWidth M) r₀ h
      (routingSlabWidth_bounds hp hlarge).1 hr hh hh'
      (T.physicalFrame_closure_split_rootBox hFx)
    rw [hnormal]
    have hpos := mul_pos (scale_small_of_large hp hlarge).1
      (routingSlabWidth_bounds hp hlarge).1
    exact (hcentral x hxT).le.trans (by linarith)
  · obtain ⟨a,hai,ha⟩ := T.physicalCompression_frame_faceAffine h
      (routingSlabWidth_bounds hp hlarge).1 hr hh hh' t ht
    refine ⟨a,hai,?_⟩
    intro y hy
    rw [haF.hull_image hs] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    have hxT : x ∈ simplicialTopCellHull T.physicalFrame tF := convexHull_mono hst hx
    rw [hfixed hxT]
    exact ha hxT

/-- Complete network carriers are still inside the exact central range.
This gives the literal diag(I,h) identity required by the normal-energy
argument on all points of every actual image network cell. -/
theorem physicalCompression_on_image_carrier
    (F : E (n+2) ≃ₜ E (n+2))
    (hframe : F '' (T.physicalDomain : Set (E (n+2)))=(T.physicalDomain : Set (E (n+2))))
    (hnormal : ∀ x, sourcePhysicalNormal n (F x)=sourcePhysicalNormal n x)
    (a : Fin 3) (h : ℝ) (hr : 0 < r₀) (hh : 0 < h) (hh' : h ≤ 1)
    {y : E (n+2)} (hy : y ∈ F '' T.physicalCarrier a) :
    packetPhysicalCompression hp hlarge (routingSlabWidth M) r₀ h
      (routingSlabWidth_bounds hp hlarge).1 hr hh hh' y=
      coordinateCompressionLinear (Fin.last (n+1)) h y := by
  obtain ⟨x,hx,rfl⟩ := hy
  have hxcl : x ∈ closure (T.physicalDomain : Set (E (n+2))) := by
    rw [← T.physicalFrame_space]
    rw [physicalFrame,sourcePhysicalComplex,simplicialComplexAffineImage_space,T.frame_space]
    exact ⟨splitCoord n x,closure_mono (Q.region_inside a)
      (by rwa [Q.closure_region a]),join_split n x⟩
  have hFx : F x ∈ closure (T.physicalDomain : Set (E (n+2))) := by
    rw [← hframe,← F.image_closure]
    exact ⟨x,hxcl,rfl⟩
  apply packetPhysicalCompression_central hp hlarge (routingSlabWidth M) r₀ h
    (routingSlabWidth_bounds hp hlarge).1 hr hh hh'
    (T.physicalFrame_closure_split_rootBox hFx)
  rw [hnormal]
  have hslab : |sourcePhysicalNormal n x| < scale M*routingSlabWidth M/4 := Q.carrier_slab a hx
  have hpos := mul_pos (scale_small_of_large hp hlarge).1
    (routingSlabWidth_bounds hp hlarge).1
  exact hslab.le.trans (by linarith)

end RitzPk.PacketPacking.ConstantNetworkMesh
