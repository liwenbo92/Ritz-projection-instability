import RitzPk.Completion.HighDim.PacketConstantFacetShear

/-!
# Whole active shear stars lie in the central compression slab

The routing width is fixed before the triangulation.  The actual closed
carriers satisfy |s| < t*a₀/4.  Choosing the common source diameter at most
t*a₀/4 puts every complete incident simplex in |s| < t*a₀/2.  On the closed
parent the canonical radius is at least t*a₀.  This is the missing margin
for the final shear: it avoids every shoulder seam on each moved cell.
No post-shear refinement, changed radius, or conjugated compression is used.
-/
noncomputable section
set_option autoImplicit false
open scoped NNReal

namespace RitzPk.PacketPacking
open Set RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzPk.Completion.HighDim
open scoped Classical

variable {n M : ℕ} {hp : 0 < n} {hlarge : 100*100^n < M}
  {σ : Fin (childCount n M) → Bool}

/-- The positive lower radius holds on the entire closed parent envelope,
including true ports and child mouths.  No clearance from the true boundary
is needed for the active-star argument. -/
theorem ambientRadius_lower_on_rootBox (hp : 0 < n) (hlarge : 100*100^n < M)
    (a₀ r₀ : ℝ) (ha : 0 < a₀)
    {z : Z n} (hz : z ∈ rootBox n (parentWidth n M) 0) :
    scale M*a₀ ≤ ambientRadius n M (parentWidth n M) a₀ r₀ z := by
  rw [ambientRadius_on_root a₀ r₀ hz]
  exact (packedThickness_bounds (show 0 < M by omega) a₀ ha z).1

/-- One explicit diameter bound is chosen before all mesh and shear data.
It depends on the fixed packet only and not on the compression parameter. -/
def centralStarDiameter (M : ℕ) : ℝ := scale M*routingSlabWidth M/4

theorem centralStarDiameter_pos (hp : 0 < n) (hlarge : 100*100^n < M) :
    0 < centralStarDiameter M :=
  div_pos (mul_pos (scale_small_of_large hp hlarge).1
    (routingSlabWidth_bounds hp hlarge).1) (by norm_num)

namespace ConstantNetworkMesh
variable {P : NetworkTrialPatches hp hlarge σ} {Q : CubicalRoutingSeed hp hlarge σ}
  {A : Z n} {a₀ r₀ ε : ℝ}
  {extra : Finset (AffineExpressions.Form (Ambient n) × AffineExpressions.Form (Ambient n))}
  (T : ConstantNetworkMesh P Q A a₀ r₀ extra ε)

/-- Complete source-cell normal bound from a single actual carrier contact.
The estimate uses the product metric only before Euclidean transport. -/
theorem incident_cell_central (hε : ε ≤ centralStarDiameter M)
    (a : Fin 3) {s : Finset (Ambient n)} (hs : s ∈ T.frame.faces)
    (hmeet : (convexHull ℝ (s : Set (Ambient n)) ∩ Q.carrier a).Nonempty) :
    ∀ x ∈ convexHull ℝ (s : Set (Ambient n)),
      |x.2| < scale M*routingSlabWidth M/2 := by
  obtain ⟨z,hzs,hzQ⟩ := hmeet
  intro x hx
  have hd := T.cell_small T.frame (Or.inr (Or.inl rfl)) s hs x hx z hzs
  have hnormal : |x.2-z.2| ≤ dist x z := by
    rw [← Real.dist_eq,Prod.dist_eq]
    exact le_max_right _ _
  have hz : |z.2| < scale M*routingSlabWidth M/4 := Q.carrier_slab a hzQ
  have htri := abs_add_le (x.2-z.2) z.2
  rw [sub_add_cancel] at htri
  change ε ≤ scale M*routingSlabWidth M/4 at hε
  linarith

/-- The normal estimate survives the exact coordinate image without an
incorrect identification of the product norm with the Euclidean norm. -/
theorem physical_incident_cell_central (hε : ε ≤ centralStarDiameter M)
    (a : Fin 3) {s : Finset (E (n+2))} (hs : s ∈ T.physicalFrame.faces)
    (hmeet : (convexHull ℝ (s : Set (E (n+2))) ∩ T.physicalCarrier a).Nonempty) :
    ∀ x ∈ convexHull ℝ (s : Set (E (n+2))),
      |sourcePhysicalNormal n x| < scale M*routingSlabWidth M/2 := by
  obtain ⟨t,ht,rfl⟩ := (simplicialComplexAffineImage_mem_faces T.frame
    (joinCoordinateAffine n) (joinCoordinateAffine_injective n) s).mp hs
  rw [convexHull_finset_affineImage] at hmeet ⊢
  obtain ⟨y,⟨z,hzt,rfl⟩,hzQ⟩ := hmeet
  have hzQ' : z ∈ Q.carrier a := by
    change splitCoord n (joinCoord n z) ∈ Q.carrier a at hzQ
    rwa [split_join] at hzQ
  rintro x ⟨w,hwt,rfl⟩
  have h := T.incident_cell_central hε a ht ⟨z,hzt,hzQ'⟩ w hwt
  change |(splitCoord n (joinCoord n w)).2| < scale M*routingSlabWidth M/2
  rwa [split_join]

/-- A top simplex either belongs entirely to the central region or its
actual nodal coefficient is identically zero on the whole simplex.
Normal-zero marked vertices are harmless and retained. -/
theorem physical_topCell_central_or_coefficient_zero
    (hε : ε ≤ centralStarDiameter M) (s : simplicialTopCells T.physicalFrame) :
    (∀ x ∈ simplicialTopCellHull T.physicalFrame s,
      |sourcePhysicalNormal n x| < scale M*routingSlabWidth M/2) ∨
    EqOn (NodalShear.coefficient T.physicalFrame (sourcePhysicalNormal n)
      (⋃ a, T.physicalCarrier a)) 0 (simplicialTopCellHull T.physicalFrame s) := by
  by_cases hactive : ∃ z ∈ s.val,
      NodalShear.nodalValues (sourcePhysicalNormal n) (⋃ a, T.physicalCarrier a) z ≠ 0
  · obtain ⟨z,hzs,hz⟩ := hactive
    have hm : z ∈ ⋃ a, T.physicalCarrier a := by
      by_contra h
      exact hz (by simp only [NodalShear.nodalValues,if_neg h])
    obtain ⟨a,ha⟩ := mem_iUnion.mp hm
    exact Or.inl (T.physical_incident_cell_central hε a s.property.1
      ⟨z,subset_convexHull ℝ _ hzs,ha⟩)
  · right
    have hzero : ∀ z ∈ s.val,
        NodalShear.nodalValues (sourcePhysicalNormal n) (⋃ a, T.physicalCarrier a) z=0 := by
      intro z hz
      by_contra h
      exact hactive ⟨z,hz,h⟩
    have he : EqOn
        (physicalCellNodalAffine T.physicalFrame
          (NodalShear.nodalValues (sourcePhysicalNormal n) (⋃ a, T.physicalCarrier a)) s)
        (AffineMap.const ℝ (E (n+2)) (0 : ℝ)) (s.val : Set (E (n+2))) := by
      intro z hz
      exact (physicalCellNodalAffine_at_vertex T.physicalFrame
        (NodalShear.nodalValues (sourcePhysicalNormal n) (⋃ a, T.physicalCarrier a)) s hz).trans
          (hzero z hz)
    intro x hx
    exact (physicalNodalInterpolant_on_cell T.physicalFrame _ s hx).trans
      (AffineMap.eqOn_affineSpan he (convexHull_subset_affineSpan _ hx))

/-- The same dichotomy is about the actual global homeomorphism, not a
chosen piecewise formula disconnected from the physical deformation. -/
theorem physical_topCell_central_or_fixed
    (hε : ε ≤ centralStarDiameter M)
    {L : ℝ≥0} (hLip : LipschitzWith L
      (NodalShear.coefficient T.physicalFrame (sourcePhysicalNormal n)
        (⋃ a, T.physicalCarrier a)))
    (v : E (n+2)) (hsmall : L*‖v‖₊ < 1)
    (s : simplicialTopCells T.physicalFrame) :
    (∀ x ∈ simplicialTopCellHull T.physicalFrame s,
      |sourcePhysicalNormal n x| < scale M*routingSlabWidth M/2) ∨
    EqOn (LocalizedShear.homeomorph
      (NodalShear.coefficient T.physicalFrame (sourcePhysicalNormal n)
        (⋃ a, T.physicalCarrier a)) v hLip hsmall) id
      (simplicialTopCellHull T.physicalFrame s) := by
  rcases T.physical_topCell_central_or_coefficient_zero hε s with hcentral|hzero
  · exact Or.inl hcentral
  · exact Or.inr (fun x hx => LocalizedShear.fixed_of_coefficient_zero _ _ hLip hsmall (hzero hx))

/-- Fixed closure inclusion supplies the radius bound after any
frame-preserving shear. -/
theorem physicalFrame_closure_split_rootBox {x : E (n+2)}
    (hx : x ∈ closure (T.physicalDomain : Set (E (n+2)))) :
    (splitCoord n x).1 ∈ rootBox n (parentWidth n M) 0 := by
  have hsplit : splitCoord n x ∈ closure (packetFrameProduct hp hlarge) := by
    change x ∈ closure ((coordHomeomorph n).symm '' packetFrameProduct hp hlarge) at hx
    rw [← (coordHomeomorph n).symm.image_closure] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    change splitCoord n (joinCoord n y) ∈ closure (packetFrameProduct hp hlarge)
    rwa [split_join]
  exact (closure_rootOpen_subset_outerClosedBox n M
    (closure_mono (show packetFrameProduct hp hlarge ⊆ rootOpen n M from
      fun _ hy => hy.1) hsplit)).1

end ConstantNetworkMesh
end RitzPk.PacketPacking
