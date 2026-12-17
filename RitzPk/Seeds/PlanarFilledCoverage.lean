import RitzPk.Seeds.PlanarBandCoverage

/-! Assemble the exact coverage of the eighteen frame triangles and
four child cap triangles. This is a coverage theorem; the cross-piece
closed-hull intersection and actual boundary mesh producer remain
separate, unlike the already constructed filled receiver complex. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.PlanarGeometry
open Set AffineMap
open scoped Classical

def linearPlacement (α u ε : ℝ) : Point →ₗ[ℝ] Point where
  toFun z:=ε • receiverJ α u z
  map_add' x y:=by rcases x with ⟨x₀,x₁⟩; rcases y with ⟨y₀,y₁⟩; ext <;> simp [receiverJ,smul_eq_mul] <;> ring
  map_smul' a x:=by rcases x with ⟨x₀,x₁⟩; ext <;> simp [receiverJ,smul_eq_mul] <;> ring

def affinePlacement (α u η ε : ℝ) : Point →ᵃ[ℝ] Point :=
  AffineMap.const ℝ Point (centralChild α u η ε 2-linearPlacement α u ε (receiverOuter η 0))+
    (linearPlacement α u ε).toAffineMap

theorem affinePlacement_apply (α u η ε : ℝ) (x:Point) :
    affinePlacement α u η ε x=placement α u η ε x:=by
  change centralChild α u η ε 2-linearPlacement α u ε (receiverOuter η 0)+linearPlacement α u ε x=
    centralChild α u η ε 2+linearPlacement α u ε (x-receiverOuter η 0)
  rw [map_sub]; abel

theorem triangle_image (F : Point →ᵃ[ℝ] Point) (a b c:Point) :
    F '' triangle a b c=triangle (F a) (F b) (F c):=by
  rw [triangle,F.image_convexHull]
  simp [triangle,Set.image_insert_eq,Set.image_singleton]

theorem placement_image_triangle (α u η ε : ℝ) (a b c:Point) :
    placement α u η ε '' triangle a b c = triangle (placement α u η ε a) (placement α u η ε b) (placement α u η ε c) := by
  have he: (affinePlacement α u η ε : Point→Point)=placement α u η ε := funext (affinePlacement_apply α u η ε)
  simpa only [he] using triangle_image (affinePlacement α u η ε) a b c

def centralCapBody (α u η ε : ℝ) : Set Point :=
  triangle (centralChild α u η ε 0) (centralChild α u η ε 1) (centralChild α u η ε 3) ∪
  triangle (centralChild α u η ε 1) (centralChild α u η ε 2) (centralChild α u η ε 3)

def placedReceiverCapBody (α u η ζ ε : ℝ) : Set Point :=
  triangle (placement α u η ε (receiverChild u η ζ 0)) (placement α u η ε (receiverChild u η ζ 1)) (placement α u η ε (receiverChild u η ζ 3)) ∪
  triangle (placement α u η ε (receiverChild u η ζ 1)) (placement α u η ε (receiverChild u η ζ 2)) (placement α u η ε (receiverChild u η ζ 3))

def frameHull (α u η ζ ε : ℝ) (i:Fin 18) : Set Point :=
  triangle (frameVertices α u η ζ ε (frameFaces i 0)) (frameVertices α u η ζ ε (frameFaces i 1)) (frameVertices α u η ζ ε (frameFaces i 2))

theorem central_homothety_apply (α u η ε : ℝ) (i:Fin 4) :
    AffineMap.homothety (center α u η) (1-ε) (parent u i)=centralChild α u η ε i := by
  simp [AffineMap.homothety_apply,vadd_eq_add,vsub_eq_sub,centralChild,add_comm]

theorem centralCap_star_cover (α u η ε : ℝ) (ha:0<α) (hu:0<u) (hu':u<1)
    (hstar:∀ i:Fin 4,0<starDet α u η i) :
    centralCapBody α u η ε=
      triangle (center α u η) (centralChild α u η ε 0) (centralChild α u η ε 1) ∪
      triangle (center α u η) (centralChild α u η ε 1) (centralChild α u η ε 2) ∪
      triangle (center α u η) (centralChild α u η ε 2) (centralChild α u η ε 3) ∪
      triangle (center α u η) (centralChild α u η ε 3) (centralChild α u η ε 0) := by
  let F:=AffineMap.homothety (center α u η) (1-ε)
  have h:=congrArg (fun S:Set Point=>F '' S) (parent_star_cover α u η ha hu hu' hstar)
  have hf:F (center α u η)=center α u η:=by simp [F,AffineMap.homothety_apply]
  have hv(i:Fin 4):F (parent u i)=centralChild α u η ε i:=central_homothety_apply α u η ε i
  simp only [parentBody,Set.image_union,triangle_image,hf,hv] at h
  unfold centralCapBody
  rw [h]
  rw [triangle_cyclic (center α u η) (centralChild α u η ε 0) (centralChild α u η ε 1),
    triangle_cyclic (center α u η) (centralChild α u η ε 1) (centralChild α u η ε 2),
    triangle_cyclic (center α u η) (centralChild α u η ε 2) (centralChild α u η ε 3),
    triangle_cyclic (center α u η) (centralChild α u η ε 3) (centralChild α u η ε 0)]

/-- The exact placement fills the two removed triangles, including the
nonconvex seam. The two receiver cap triangles remain present. -/
theorem removed_region_filled (α u η ζ ε : ℝ) (hsg:∀ i,0<sortedSigns i*tripleDet u η ζ i) :
    triangle (parent u 2) (centralChild α u η ε 2) (cutMinus α u η ε) ∪
      triangle (centralChild α u η ε 2) (parent u 2) (cutPlus α u η ε) =
      frameHull α u η ζ ε 10∪frameHull α u η ζ ε 11∪frameHull α u η ζ ε 12∪frameHull α u η ζ ε 13∪
      frameHull α u η ζ ε 14∪frameHull α u η ζ ε 15∪frameHull α u η ζ ε 16∪frameHull α u η ζ ε 17∪
      placedReceiverCapBody α u η ζ ε := by
  have h:=congrArg (fun S:Set Point=>placement α u η ε '' S) (receiver_filled_cover_explicit u η ζ hsg)
  obtain ⟨hA,hN,hC,hB⟩:=receiver_placement_vertices α u η ε
  simp only [receiverOuterBody,receiverTri,Set.image_union,placement_image_triangle] at h
  -- Convert the finite table in the actual affine placement, not a second mesh.
  have r0 : receiverVertices u η ζ 0 = receiverOuter η 0 := rfl
  have r1 : receiverVertices u η ζ 1 = receiverOuter η 1 := rfl
  have r2 : receiverVertices u η ζ 2 = receiverOuter η 2 := rfl
  have r3 : receiverVertices u η ζ 3 = receiverOuter η 3 := rfl
  simp only [r0, r1, r2, r3, hA, hN, hC, hB] at h
  have hr:triangle (centralChild α u η ε 2) (cutMinus α u η ε) (parent u 2)=
      triangle (parent u 2) (centralChild α u η ε 2) (cutMinus α u η ε) := triangle_cyclic (parent u 2) (centralChild α u η ε 2) (cutMinus α u η ε)
  rw [hr] at h
  simpa only [placedReceiverCapBody,union_assoc] using! h

theorem planar_filled_coverage (α u η ζ ε : ℝ) (ha:0<α) (hu:0<u) (hu':u<1)
    (he:0<ε) (he':ε<1) (hcut:0<cutWeight α η)
    (hstar:∀ i:Fin 4,0<starDet α u η i) (hf:∀ i:Fin 18,0<frameDet α u η ζ ε i)
    (hsg:∀ i,0<sortedSigns i*tripleDet u η ζ i) :
    parentBody u=(⋃ i:Fin 18,frameHull α u η ζ ε i)∪centralCapBody α u η ε∪placedReceiverCapBody α u η ζ ε := by
  have h:=parent_star_cover α u η ha hu hu' hstar
  have hc:=centralCap_star_cover α u η ε ha hu hu' hstar
  have h0:=actual_band_cover α u η ε he he' 0
  have h1:=actual_band_cover α u η ε he he' 1
  have h2:=actual_band_cover α u η ε he he' 2
  have h3:=actual_band_cover α u η ε he he' 3
  simp only [show (0:Fin 4)+1 = 1 from rfl, show (1:Fin 4)+1 = 2 from rfl,
    show (2:Fin 4)+1 = 3 from rfl, show (3:Fin 4)+1 = 0 from rfl] at h0 h1 h2 h3
  rw [triangle_cyclic (center α u η) (parent u 0) (parent u 1),
    triangle_cyclic (center α u η) (parent u 1) (parent u 2),
    triangle_cyclic (center α u η) (parent u 2) (parent u 3),
    triangle_cyclic (center α u η) (parent u 3) (parent u 0),h0,h1,h2,h3] at h
  obtain ⟨hcut1,hcut2⟩:=actual_cut_cover α u η ζ ε he he' hcut hstar hf
  rw [hcut1,hcut2] at h
  -- Reassociate the explicit finite unions to group the inner four
  -- wedges, the two removed triangles, and the ten retained bands.
  let T:=frameHull α u η ζ ε
  let A:=triangle (parent u 2) (centralChild α u η ε 2) (cutMinus α u η ε)
  let B:=triangle (centralChild α u η ε 2) (parent u 2) (cutPlus α u η ε)
  have hgroup : parentBody u=T 0∪T 1∪T 2∪T 3∪T 4∪T 5∪T 6∪T 7∪T 8∪T 9∪(A∪B)∪centralCapBody α u η ε := by
    rw [hc]
    rw [h]
    have f0 : T 0 = triangle (parent u 0) (parent u 1) (centralChild α u η ε 0) := rfl
    have f1 : T 1 = triangle (parent u 1) (centralChild α u η ε 1) (centralChild α u η ε 0) := rfl
    have f2 : T 2 = triangle (parent u 1) (parent u 2) (centralChild α u η ε 1) := rfl
    have f3 : T 3 = triangle (centralChild α u η ε 2) (centralChild α u η ε 1) (cutMinus α u η ε) := rfl
    have f4 : T 4 = triangle (centralChild α u η ε 1) (parent u 2) (cutMinus α u η ε) := rfl
    have f5 : T 5 = triangle (parent u 2) (parent u 3) (cutPlus α u η ε) := rfl
    have f6 : T 6 = triangle (parent u 3) (centralChild α u η ε 2) (cutPlus α u η ε) := rfl
    have f7 : T 7 = triangle (parent u 3) (centralChild α u η ε 3) (centralChild α u η ε 2) := rfl
    have f8 : T 8 = triangle (parent u 3) (parent u 0) (centralChild α u η ε 3) := rfl
    have f9 : T 9 = triangle (parent u 0) (centralChild α u η ε 0) (centralChild α u η ε 3) := rfl
    simp only [A, B, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9]
    ac_rfl
  have hUnion : (⋃ i : Fin 18, T i) =
      T 0 ∪ T 1 ∪ T 2 ∪ T 3 ∪ T 4 ∪ T 5 ∪ T 6 ∪ T 7 ∪ T 8 ∪
      T 9 ∪ T 10 ∪ T 11 ∪ T 12 ∪ T 13 ∪ T 14 ∪ T 15 ∪ T 16 ∪ T 17 := by
    ext x
    simp [Fin.exists_fin_succ, or_assoc] <;> rfl
  rw [hgroup, hUnion]
  unfold A B
  rw [removed_region_filled α u η ζ ε hsg]
  unfold T
  ac_rfl

/-- Simultaneously select all finite signs, star determinants, positive
frame cells and exact filled coverage in the original parameter order.
This is the geometry-only choice; the spectral limit may shrink these
intervals further. -/
theorem planar_filled_positive_parameters (α u : ℝ) (ha:0<α) (ha':α<2/3) (hu:0<u) (hu':u<1/8) :
    ∃ a>0,∀ η,0<η → η<a → ∃ b>0,∀ ζ,0<ζ → ζ<b → ∀ ε,0<ε → ε<1/4 →
      (∀ i:Fin 18,0<frameDet α u η ζ ε i) ∧
      parentBody u=(⋃ i:Fin 18,frameHull α u η ζ ε i)∪centralCapBody α u η ε∪placedReceiverCapBody α u η ζ ε := by
  let c:=(2/3-α)/((2/3:ℝ)*(1-α))
  have hden:0<(2/3:ℝ)*(1-α):=mul_pos (by norm_num) (by linarith)
  have hc:0<c:=div_pos (by linarith) hden
  obtain ⟨a,ha₀,hA⟩:=receiver_ordered_sign_parameters u hu hu'
  refine ⟨min a (min (1/100) c),lt_min ha₀ (lt_min (by norm_num) hc),?_⟩
  intro η hη hηa
  have hη' : η<1/100:=hηa.trans_le ((min_le_right a _).trans (min_le_left _ _))
  have hηc : η<c:=hηa.trans_le ((min_le_right a _).trans (min_le_right _ _))
  have hs:0<2/3-α-(2/3)*(1-α)*η:=by
    have he:η*((2/3:ℝ)*(1-α))<2/3-α:=(lt_div_iff₀ hden).mp hηc
    linarith
  obtain ⟨b,hb,hB⟩:=hA η hη (hηa.trans_le (min_le_left _ _))
  refine ⟨b,hb,?_⟩
  intro ζ hζ hζb ε he he'
  obtain ⟨hr,hsg⟩:=hB ζ hζ hζb
  have hF:=all_frameDet_positive α u η ζ ε ha ha' hu hu' hη hη' hs hr he he'
  have hstar:=star_positive α u η ha ha' hu hu' hη (by linarith) hs
  have hcut:0<cutWeight α η:=by unfold cutWeight; exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  exact ⟨hF,planar_filled_coverage α u η ζ ε ha hu (by linarith) he (by linarith) hcut hstar hF hsg⟩

end RitzPk.PlanarGeometry
