import RitzPk.Seeds.PlanarState

noncomputable section
set_option autoImplicit false
namespace RitzPk.PlanarGeometry
open scoped BigOperators Topology
open Filter
abbrev Point := ℝ × ℝ

def det (x y : Point) : ℝ := x.1*y.2-x.2*y.1

def orient (a b c : Point) : ℝ := det (b-a) (c-a)

def s (u : ℝ) : ℝ := (1-u)/3

def parent (u : ℝ) : Fin 4 → Point := ![(1,0),(0,s u+u),(0,s u),(u,s u)]

def center (α u η : ℝ) : Point := (u*(1-α)*η,s u+u*(1-α)*(1-η))

def centralChild (α u η ε : ℝ) (i : Fin 4) : Point :=
  center α u η + (1-ε) • (parent u i-center α u η)

def cutWeight (α η : ℝ) : ℝ := (1-α)*(1+η)/2

def cutPlus (α u η ε : ℝ) : Point :=
  (1/2:ℝ) • (parent u 2+centralChild α u η ε 2)+
    (ε*cutWeight α η) • (parent u 3-parent u 2)

def cutMinus (α u η ε : ℝ) : Point :=
  (1/2:ℝ) • (parent u 2+centralChild α u η ε 2)+
    (ε*cutWeight α η) • (parent u 1-parent u 2)

def receiverOuter (η : ℝ) : Fin 4 → Point := ![(1,0),(1+3*η/2,-η/2),(2*η,1),(η/2,-η/2)]

def receiverUnshrunk (u η : ℝ) (i : Fin 4) : Point := (1-2*η) • parent u i + (11*η/4,-η/4)

def receiverCentroid (u η : ℝ) : Point := (1/4:ℝ) • ∑ i : Fin 4, receiverUnshrunk u η i

def receiverChild (u η ζ : ℝ) (i : Fin 4) : Point :=
  (1-ζ) • receiverUnshrunk u η i + ζ • receiverCentroid u η

def receiverVertices (u η ζ : ℝ) : Fin 8 → Point :=
  ![receiverOuter η 0, receiverOuter η 1, receiverOuter η 2, receiverOuter η 3,
    receiverChild u η ζ 0,receiverChild u η ζ 1,receiverChild u η ζ 2,receiverChild u η ζ 3]

/-- Eight receiver faces, ordered exactly as the source. -/
def receiverFaces : Fin 8 → Fin 3 → Fin 8 :=
  ![![4,1,2],![3,0,7],![3,7,6],![2,3,6],![2,6,5],![4,2,5],![0,4,7],![0,1,4]]

def receiverCapFaces : Fin 2 → Fin 3 → Fin 8 := ![![4,5,7],![5,6,7]]

def receiverDet (u η ζ : ℝ) (i : Fin 8) : ℝ :=
  orient (receiverVertices u η ζ (receiverFaces i 0))
    (receiverVertices u η ζ (receiverFaces i 1)) (receiverVertices u η ζ (receiverFaces i 2))

def starDet (α u η : ℝ) (i : Fin 4) : ℝ :=
  det (parent u i-center α u η) (parent u (i+1)-parent u i)

theorem point_smul_fst (a : ℝ) (p : Point) : (a • p).1 = a * p.1 := rfl
theorem point_smul_snd (a : ℝ) (p : Point) : (a • p).2 = a * p.2 := rfl

theorem parent_coord0 (u : ℝ) : parent u 0 = (1,0) := rfl
theorem parent_coord1 (u : ℝ) : parent u 1 = (0,s u+u) := rfl
theorem parent_coord2 (u : ℝ) : parent u 2 = (0,s u) := rfl
theorem parent_coord3 (u : ℝ) : parent u 3 = (u,s u) := rfl
theorem outer_coord0 (η : ℝ) : receiverOuter η 0 = (1,0) := rfl
theorem outer_coord1 (η : ℝ) : receiverOuter η 1 = (1+3*η/2,-η/2) := rfl
theorem outer_coord2 (η : ℝ) : receiverOuter η 2 = (2*η,1) := rfl
theorem outer_coord3 (η : ℝ) : receiverOuter η 3 = (η/2,-η/2) := rfl

/-- The centroid in receiver coordinates. -/
theorem receiverCentroid_formula (u η : ℝ) :
    receiverCentroid u η =
      ((1-2*η)*(1+u)/4+11*η/4, (1-2*η)/4-η/4) := by
  apply Prod.ext <;>
    simp only [receiverCentroid, Fin.sum_univ_four, receiverUnshrunk, s,
      parent_coord0, parent_coord1, parent_coord2, parent_coord3, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      point_smul_fst, point_smul_snd] <;> ring

theorem starDet_formula (α u η : ℝ) :
    starDet α u η 0 = u*(α+(1-α)*η*(1-s u-u)) ∧
    starDet α u η 1 = u^2*(1-α)*η ∧
    starDet α u η 2 = u^2*(1-α)*(1-η) ∧
    starDet α u η 3 = u*(1-u)*(2/3-α-(2/3)*(1-α)*η) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change det (parent u 0-center α u η) (parent u 1-parent u 0) = _
    simp only [det, center, parent_coord0, parent_coord1, s,
      Prod.fst_sub, Prod.snd_sub]
    ring
  · change det (parent u 1-center α u η) (parent u 2-parent u 1) = _
    simp only [det, center, parent_coord1, parent_coord2, s,
      Prod.fst_sub, Prod.snd_sub]
    ring
  · change det (parent u 2-center α u η) (parent u 3-parent u 2) = _
    simp only [det, center, parent_coord2, parent_coord3, s,
      Prod.fst_sub, Prod.snd_sub]
    ring
  · change det (parent u 3-center α u η) (parent u 0-parent u 3) = _
    simp only [det, center, parent_coord3, parent_coord0, s,
      Prod.fst_sub, Prod.snd_sub]
    ring

/-- Choose η at the specified α,u before shrinking the receiver. -/
theorem star_positive (α u η : ℝ) (ha : 0 < α) (ha' : α < 2/3)
    (hu : 0 < u) (hu' : u < 1/8) (he : 0 < η) (he' : η < 1)
    (hm : 0 < 2/3-α-(2/3)*(1-α)*η) : ∀ i, 0 < starDet α u η i := by
  obtain ⟨h0,h1,h2,h3⟩ := starDet_formula α u η
  have ha1 : 0 < 1-α := by linarith
  have hu1 : 0 < 1-u := by linarith
  have hsu : 0 < 1-s u-u := by unfold s; linarith
  intro i; fin_cases i
  · change 0 < starDet α u η 0
    rw [h0]; exact mul_pos hu (add_pos ha (mul_pos (mul_pos ha1 he) hsu))
  · change 0 < starDet α u η 1
    rw [h1]; positivity
  · change 0 < starDet α u η 2
    rw [h2]; exact mul_pos (mul_pos (pow_pos hu 2) ha1) (sub_pos.mpr he')
  · change 0 < starDet α u η 3
    rw [h3]; positivity

/-- Exact six zero-gap determinants. The last two faces are deliberately
excluded: those have zero area at ζ=0 and must become positive later. -/
theorem receiverDet_zeroGap (u η : ℝ) :
    receiverDet u η 0 0 = η*(1+η)/2 ∧
    receiverDet u η 0 1 = (1+η)*(4*(1-u)+η*(8*u-11))/12 ∧
    receiverDet u η 0 2 = u*(1-2*η)*(4*(1-u)+η*(8*u-5))/12 ∧
    receiverDet u η 0 3 = η*(7+2*u+η*(7-4*u))/4 ∧
    receiverDet u η 0 4 = 3*η*u*(1-2*η)/4 ∧
    receiverDet u η 0 5 = (1-2*η)*(4*(1-u)+η*(5*u+4))/6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change orient (receiverChild u η 0 0) (receiverOuter η 1) (receiverOuter η 2) = _
    simp only [orient, det, receiverChild, receiverCentroid_formula, receiverUnshrunk,
      parent_coord0, parent_coord1, parent_coord2, parent_coord3,
      outer_coord0, outer_coord1, outer_coord2, outer_coord3, s, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      point_smul_fst, point_smul_snd]
    ring
  · change orient (receiverOuter η 3) (receiverOuter η 0) (receiverChild u η 0 3) = _
    simp only [orient, det, receiverChild, receiverCentroid_formula, receiverUnshrunk,
      parent_coord0, parent_coord1, parent_coord2, parent_coord3,
      outer_coord0, outer_coord1, outer_coord2, outer_coord3, s, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      point_smul_fst, point_smul_snd]
    ring
  · change orient (receiverOuter η 3) (receiverChild u η 0 3) (receiverChild u η 0 2) = _
    simp only [orient, det, receiverChild, receiverCentroid_formula, receiverUnshrunk,
      parent_coord0, parent_coord1, parent_coord2, parent_coord3,
      outer_coord0, outer_coord1, outer_coord2, outer_coord3, s, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      point_smul_fst, point_smul_snd]
    ring
  · change orient (receiverOuter η 2) (receiverOuter η 3) (receiverChild u η 0 2) = _
    simp only [orient, det, receiverChild, receiverCentroid_formula, receiverUnshrunk,
      parent_coord0, parent_coord1, parent_coord2, parent_coord3,
      outer_coord0, outer_coord1, outer_coord2, outer_coord3, s, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      point_smul_fst, point_smul_snd]
    ring
  · change orient (receiverOuter η 2) (receiverChild u η 0 2) (receiverChild u η 0 1) = _
    simp only [orient, det, receiverChild, receiverCentroid_formula, receiverUnshrunk,
      parent_coord0, parent_coord1, parent_coord2, parent_coord3,
      outer_coord0, outer_coord1, outer_coord2, outer_coord3, s, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      point_smul_fst, point_smul_snd]
    ring
  · change orient (receiverChild u η 0 0) (receiverOuter η 2) (receiverChild u η 0 1) = _
    simp only [orient, det, receiverChild, receiverCentroid_formula, receiverUnshrunk,
      parent_coord0, parent_coord1, parent_coord2, parent_coord3,
      outer_coord0, outer_coord1, outer_coord2, outer_coord3, s, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      point_smul_fst, point_smul_snd]
    ring

theorem receiverDet_gapFaces (u η ζ : ℝ) :
    receiverDet u η ζ 6 = ζ*u*(1-ζ)*(1-2*η)^2*(1-u)/12 ∧
    receiverDet u η ζ 7 = ζ*η*u*(1-2*η)/8 := by
  refine ⟨?_, ?_⟩
  · change orient (receiverOuter η 0) (receiverChild u η ζ 0) (receiverChild u η ζ 3) = _
    simp only [orient, det, receiverChild, receiverCentroid_formula, receiverUnshrunk,
      parent_coord0, parent_coord1, parent_coord2, parent_coord3,
      outer_coord0, outer_coord1, outer_coord2, outer_coord3, s, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      point_smul_fst, point_smul_snd]
    ring
  · change orient (receiverOuter η 0) (receiverOuter η 1) (receiverChild u η ζ 0) = _
    simp only [orient, det, receiverChild, receiverCentroid_formula, receiverUnshrunk,
      parent_coord0, parent_coord1, parent_coord2, parent_coord3,
      outer_coord0, outer_coord1, outer_coord2, outer_coord3, s, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      point_smul_fst, point_smul_snd]
    ring

theorem receiverDet_zeroGap_positive (u η : ℝ) (hu : 0 < u) (hu' : u < 1/8)
    (he : 0 < η) (he' : η < 1/100) : ∀ i : Fin 6, 0 < receiverDet u η 0 ⟨i.val,by omega⟩ := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := receiverDet_zeroGap u η
  have he1 : 0 < 1-2*η := by linarith
  have heu : 0 < η*u := mul_pos he hu
  have hA : 0 < 4*(1-u)+η*(8*u-11) := by nlinarith
  have hB : 0 < 4*(1-u)+η*(8*u-5) := by nlinarith
  have hC : 0 < 7+2*u+η*(7-4*u) := by
    have h := mul_pos he (by linarith : 0 < 7-4*u)
    linarith
  have hD : 0 < 4*(1-u)+η*(5*u+4) := by nlinarith
  intro i; fin_cases i
  · change 0 < receiverDet u η 0 0
    rw [h0]; positivity
  · change 0 < receiverDet u η 0 1
    rw [h1]; positivity
  · change 0 < receiverDet u η 0 2
    rw [h2]; positivity
  · change 0 < receiverDet u η 0 3
    rw [h3]; positivity
  · change 0 < receiverDet u η 0 4
    rw [h4]; positivity
  · change 0 < receiverDet u η 0 5
    rw [h5]; positivity

theorem receiver_gap_positive (u η ζ : ℝ) (hu : 0 < u) (hu' : u < 1)
    (he : 0 < η) (he' : η < 1/2) (hz : 0 < ζ) (hz' : ζ < 1) :
    0 < receiverDet u η ζ 6 ∧ 0 < receiverDet u η ζ 7 := by
  obtain ⟨h6,h7⟩ := receiverDet_gapFaces u η ζ
  rw [h6,h7]
  have hη : 0 < 1-2*η := by linarith
  have hζ := sub_pos.mpr hz'
  have hU := sub_pos.mpr hu'
  constructor <;> positivity

/-- Literal placement of receiver material coordinates, preserving the
orientation and the actual whole four-edge source quadrilateral. -/
def receiverJ (α u : ℝ) (z : Point) : Point := (u*(1-α)/2*(-z.1-z.2),u*(1-α)/2*(z.1-z.2))

def placement (α u η ε : ℝ) (z : Point) : Point :=
  centralChild α u η ε 2 + ε • receiverJ α u (z-receiverOuter η 0)

theorem receiver_placement_vertices (α u η ε : ℝ) :
    placement α u η ε (receiverOuter η 0) = centralChild α u η ε 2 ∧
    placement α u η ε (receiverOuter η 1) = cutMinus α u η ε ∧
    placement α u η ε (receiverOuter η 2) = parent u 2 ∧
    placement α u η ε (receiverOuter η 3) = cutPlus α u η ε := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Prod.ext <;>
    simp only [placement, receiverJ, centralChild, cutPlus, cutMinus, cutWeight, center,
      parent_coord1, parent_coord2, parent_coord3, outer_coord0, outer_coord1, outer_coord2, outer_coord3,
      s, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      point_smul_fst, point_smul_snd] <;> ring

/-- 18 physical triangles: 10 retained band triangles, then the eight
receiver triangles. Vertex indices 0–3 root, 4–7 central child, 8–9 cuts,
10–13 placed receiver child. No refinement of the four parent edges. -/
def frameFaces : Fin 18 → Fin 3 → Fin 14 :=
  ![![0,1,4],![1,5,4],![1,2,5],![6,5,9],![5,2,9],
    ![2,3,8],![3,6,8],![3,7,6],![3,0,7],![0,4,7],
    ![10,9,2],![8,6,13],![8,13,12],![2,8,12],![2,12,11],![10,2,11],![6,10,13],![6,9,10]]

def frameVertices (α u η ζ ε : ℝ) : Fin 14 → Point :=
  ![parent u 0,parent u 1,parent u 2,parent u 3,
    centralChild α u η ε 0,centralChild α u η ε 1,centralChild α u η ε 2,centralChild α u η ε 3,
    cutPlus α u η ε,cutMinus α u η ε,
    placement α u η ε (receiverChild u η ζ 0),placement α u η ε (receiverChild u η ζ 1),
    placement α u η ε (receiverChild u η ζ 2),placement α u η ε (receiverChild u η ζ 3)]

/-- Ordinary filled-parent cap has two triangles, not a virtual response. -/
def parentCapFaces : Fin 2 → Fin 3 → Fin 4 := ![![0,1,3],![1,2,3]]

def ratioCentral (ε : ℝ) : ℝ := 1-ε

def ratioReceiver (α u η ζ ε : ℝ) : ℝ := ε*u*(1-α)*(1-2*η)*(1-ζ)/Real.sqrt 2

/-- Algebraic contraction gate for the actual planar child ratios. -/
theorem ratio_sum_lt_one (α u η ζ ε : ℝ) (ha : 0 < α) (ha' : α < 1)
    (hu : 0 < u) (hu' : u < 1/8) (he : 0 < η) (he' : η < 1/2)
    (hz : 0 < ζ) (hz' : ζ < 1) (hε : 0 < ε) (hε' : ε < 1) :
    0 < ratioCentral ε ∧ 0 < ratioReceiver α u η ζ ε ∧ ratioCentral ε+ratioReceiver α u η ζ ε < 1 := by
  have h1 : 0 < 1-α := sub_pos.mpr ha'
  have h2 : 0 < 1-2*η := by linarith
  have h3 : 0 < 1-ζ := sub_pos.mpr hz'
  have h4 : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hp : 0 < u*(1-α)*(1-2*η)*(1-ζ) := by positivity
  have hb1 : u*(1-α) ≤ u := by nlinarith [mul_nonneg hu.le ha.le]
  have hb2 : u*(1-α)*(1-2*η) ≤ u*(1-α) := by nlinarith [mul_nonneg (mul_nonneg hu.le h1.le) he.le]
  have hb3 : u*(1-α)*(1-2*η)*(1-ζ) ≤ u*(1-α)*(1-2*η) := by
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hu.le h1.le) h2.le) hz.le]
  have hr : u*(1-α)*(1-2*η)*(1-ζ)/Real.sqrt 2 < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  refine ⟨sub_pos.mpr hε',by unfold ratioReceiver; positivity,?_⟩
  have h := mul_lt_mul_of_pos_left hr hε
  unfold ratioCentral ratioReceiver
  nlinarith only [h, show ε*(u*(1-α)*(1-2*η)*(1-ζ)/Real.sqrt 2) = ε*u*(1-α)*(1-2*η)*(1-ζ)/Real.sqrt 2 by ring]

end RitzPk.PlanarGeometry
