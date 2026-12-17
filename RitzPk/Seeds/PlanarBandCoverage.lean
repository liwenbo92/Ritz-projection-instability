import RitzPk.Seeds.ReceiverComplex

/-! Actual closed parent coverage and radial band subdivision in the
source's nonconvex four-vertex geometry. These equalities precede any
all-cell intersection argument. The central child and the removed
quadrilateral are genuine regions of the original parent. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.PlanarGeometry
open Set AffineMap
open scoped Classical

def parentBody (u : ℝ) : Set Point :=
  triangle (parent u 0) (parent u 1) (parent u 3) ∪ triangle (parent u 1) (parent u 2) (parent u 3)

theorem starDet_eq_orient (α u η : ℝ) (i : Fin 4) :
    starDet α u η i=orient (parent u i) (parent u (i+1)) (center α u η) := by
  simp only [starDet, orient, det, Prod.fst_sub, Prod.snd_sub]
  ring

theorem parent_cap_dets (u : ℝ) :
    orient (parent u 0) (parent u 1) (parent u 3)=2*u*(1-u)/3 ∧
    orient (parent u 1) (parent u 2) (parent u 3)=u^2 := by
  constructor <;> simp only [parent_coord0, parent_coord1, parent_coord2, parent_coord3,
    s, orient, det, Prod.fst_sub, Prod.snd_sub] <;> ring

theorem center_inside_small_cap (α u η : ℝ) :
    orient (parent u 3) (parent u 1) (center α u η)=α*u^2 := by
  simp only [parent_coord1, parent_coord3, s, center, orient, det, Prod.fst_sub, Prod.snd_sub]
  ring

/-- Obtain the four exact star wedges by inserting O in the small cap
and flipping the old diagonal r--p. This avoids a winding theorem and
also avoids assuming the nonconvex parent is its convex hull. -/
theorem parent_star_cover (α u η : ℝ) (ha:0<α) (hu:0<u) (hu':u<1)
    (hstar:∀ i:Fin 4,0<starDet α u η i) :
    parentBody u = triangle (parent u 0) (parent u 1) (center α u η) ∪
      triangle (parent u 1) (parent u 2) (center α u η) ∪
      triangle (parent u 2) (parent u 3) (center α u η) ∪
      triangle (parent u 3) (parent u 0) (center α u η) := by
  let a:=parent u 0; let r:=parent u 1; let v:=parent u 2; let p:=parent u 3; let O:=center α u η
  have h0:0<orient a r O:=by simpa [a,r,O,starDet_eq_orient] using! hstar 0
  have h1:0<orient r v O:=by simpa [r,v,O,starDet_eq_orient] using! hstar 1
  have h2:0<orient v p O:=by simpa [v,p,O,starDet_eq_orient] using! hstar 2
  have h3:0<orient p a O:=by simpa [p,a,O,starDet_eq_orient] using! hstar 3
  have hsmall:0<orient p r O:=by
    change 0<orient (parent u 3) (parent u 1) (center α u η)
    rw [center_inside_small_cap]; positivity
  have hbig:0<orient a r p:=by
    change 0<orient (parent u 0) (parent u 1) (parent u 3)
    rw [(parent_cap_dets u).1]; exact div_pos (mul_pos (mul_pos (by norm_num) hu) (sub_pos.mpr hu')) (by norm_num)
  have hrvp:0<orient r v p:=by
    change 0<orient (parent u 1) (parent u 2) (parent u 3)
    rw [(parent_cap_dets u).2]; positivity
  have hinsert:=triangle_stellar_cover r v p O hrvp h1 h2 hsmall
  have hf:=triangle_flip_cover r p a O
    (by rwa [orient_cyclic a r p]) (by rw [orient_swap p r O]; linarith)
    (by rw [orient_swap O a r,orient_cyclic r O a,orient_cyclic a r O]; linarith [h0])
    (by simpa only [orient_cyclic p a O] using h3)
  change triangle a r p ∪ triangle r v p=triangle a r O∪triangle r v O∪triangle v p O∪triangle p a O
  rw [hinsert,← triangle_cyclic a r p,← triangle_swap p r O]
  calc
    triangle r p a∪(triangle r v O∪triangle v p O∪triangle r p O)=
        (triangle r p a∪triangle r p O)∪(triangle r v O∪triangle v p O) := by ac_rfl
    _ = _ := by rw [hf,← triangle_swap_last a O r,triangle_cyclic p a O]; ac_rfl

/-- The inner radial point has the exact line-map parameter 1-ε. -/
theorem centralChild_lineMap (α u η ε : ℝ) (i : Fin 4) :
    centralChild α u η ε i=lineMap (center α u η) (parent u i) (1-ε) := by
  rw [centralChild, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, add_comm]

/-- Exact decomposition of a radial wedge into its two band triangles
and the inner wedge. The proof uses two trusted edge splits. -/
theorem radial_wedge_cover (O A B : Point) (ε : ℝ) (he:0<ε) (he':ε<1) :
    let C:=lineMap O A (1-ε)
    let D:=lineMap O B (1-ε)
    triangle O A B=triangle A B C∪triangle B D C∪triangle O C D := by
  dsimp only
  let C:=lineMap O A (1-ε); let D:=lineMap O B (1-ε)
  have hpos:0<1-ε:=by linarith
  have hlt:1-ε<1:=by linarith
  have h₁:=triangle_split_edge O A B hpos hlt
  have h₂:=triangle_split_edge O B C hpos hlt
  change triangle O A B=triangle A B C∪triangle B D C∪triangle O C D
  change triangle O A B=triangle O C B∪triangle C A B at h₁
  change triangle O B C=triangle O D C∪triangle D B C at h₂
  rw [h₁,← triangle_swap_last O C B,h₂,← triangle_cyclic C A B,
    ← triangle_swap D B C,← triangle_swap_last O D C]
  ac_rfl

/-- At every literal sector the uncut band plus its central wedge is
exactly the original wedge, with no missing points on radial edges. -/
theorem actual_band_cover (α u η ε : ℝ) (he:0<ε) (he':ε<1) (i : Fin 4) :
    triangle (center α u η) (parent u i) (parent u (i+1)) =
      triangle (parent u i) (parent u (i+1)) (centralChild α u η ε i) ∪
      triangle (parent u (i+1)) (centralChild α u η ε (i+1)) (centralChild α u η ε i) ∪
      triangle (center α u η) (centralChild α u η ε i) (centralChild α u η ε (i+1)) := by
  simp only [centralChild_lineMap]
  exact radial_wedge_cover (center α u η) (parent u i) (parent u (i+1)) ε he he'

/-- The two cut triangles and the two removed determinants are literal.
The removed triangles are not silently treated as a convex quadrilateral. -/
theorem removed_cut_dets (α u η ε : ℝ) :
    orient (parent u 2) (centralChild α u η ε 2) (cutMinus α u η ε)=ε^2*cutWeight α η*starDet α u η 1 ∧
    orient (centralChild α u η ε 2) (parent u 2) (cutPlus α u η ε)=ε^2*cutWeight α η*starDet α u η 2 := by
  constructor <;>
    simp only [starDet_eq_orient, show (1:Fin 4)+1 = 2 from rfl, show (2:Fin 4)+1 = 3 from rfl,
      centralChild, cutMinus, cutPlus, orient, det, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      point_smul_fst, point_smul_snd] <;> ring

theorem uncut_band_endDet (α u η ε : ℝ) :
    orient (parent u 2) (centralChild α u η ε 2) (centralChild α u η ε 1)=ε*(1-ε)*starDet α u η 1 ∧
    orient (parent u 2) (parent u 3) (centralChild α u η ε 2)=ε*starDet α u η 2 := by
  constructor <;>
    simp only [starDet_eq_orient, show (1:Fin 4)+1 = 2 from rfl, show (2:Fin 4)+1 = 3 from rfl,
      centralChild, orient, det, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      point_smul_fst, point_smul_snd] <;> ring

/-- Apply stellar insertion to the exact two cut cells, using the
already written positivity of all retained band cells. -/
theorem actual_cut_cover (α u η ζ ε : ℝ) (he:0<ε) (he':ε<1) (hcut:0<cutWeight α η)
    (hs:∀ i:Fin 4,0<starDet α u η i) (hf:∀ i:Fin 18,0<frameDet α u η ζ ε i) :
    triangle (parent u 2) (centralChild α u η ε 2) (centralChild α u η ε 1)=
      triangle (parent u 2) (centralChild α u η ε 2) (cutMinus α u η ε) ∪
      triangle (centralChild α u η ε 2) (centralChild α u η ε 1) (cutMinus α u η ε) ∪
      triangle (centralChild α u η ε 1) (parent u 2) (cutMinus α u η ε) ∧
    triangle (parent u 2) (parent u 3) (centralChild α u η ε 2)=
      triangle (parent u 2) (parent u 3) (cutPlus α u η ε) ∪
      triangle (parent u 3) (centralChild α u η ε 2) (cutPlus α u η ε) ∪
      triangle (centralChild α u η ε 2) (parent u 2) (cutPlus α u η ε) := by
  have hs1 := hs 1
  have hs2 := hs 2
  have he1 := sub_pos.mpr he'
  have hd:=removed_cut_dets α u η ε
  have hb:=uncut_band_endDet α u η ε
  constructor
  · apply triangle_stellar_cover
    · rw [hb.1]; positivity
    · rw [hd.1]; positivity
    · exact hf 3
    · exact hf 4
  · apply triangle_stellar_cover
    · rw [hb.2]; positivity
    · exact hf 5
    · exact hf 6
    · rw [hd.2]; positivity

end RitzPk.PlanarGeometry
