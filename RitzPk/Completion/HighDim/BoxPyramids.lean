import RitzPk.Seeds.PacketSimilarities
import Mathlib.Analysis.Convex.Topology

noncomputable section
set_option autoImplicit false

namespace RitzPk.PacketPacking
open Set MeasureTheory RitzMain.Analysis.Sobolev
open scoped Topology

variable {n : ℕ}

/-- The affine parameter equals zero on the full base and one at the
tip.  The sign of h permits both inward root and outward child entrances. -/
def pyramidLevel (h : ℝ) (x : Ambient n) : ℝ := x.2/h

def boxPyramid (lo hi tip : Z n) (h : ℝ) : Set (Ambient n) :=
  {x | 0 ≤ pyramidLevel h x ∧ pyramidLevel h x ≤ 1 ∧ ∀ j,
    (1-pyramidLevel h x)*lo j+pyramidLevel h x*tip j ≤ x.1 j ∧
    x.1 j ≤ (1-pyramidLevel h x)*hi j+pyramidLevel h x*tip j}

def boxPyramidInterior (lo hi tip : Z n) (h : ℝ) : Set (Ambient n) :=
  {x | 0 < pyramidLevel h x ∧ pyramidLevel h x < 1 ∧ ∀ j,
    (1-pyramidLevel h x)*lo j+pyramidLevel h x*tip j < x.1 j ∧
    x.1 j < (1-pyramidLevel h x)*hi j+pyramidLevel h x*tip j}

theorem boxPyramidInterior_subset (lo hi tip : Z n) (h : ℝ) :
    boxPyramidInterior lo hi tip h ⊆ boxPyramid lo hi tip h :=
  fun _ hx => ⟨hx.1.le,hx.2.1.le,fun j => ⟨(hx.2.2 j).1.le,(hx.2.2 j).2.le⟩⟩

theorem pyramidLevel_mix (h : ℝ) (x y : Ambient n) (a b : ℝ) :
    pyramidLevel h (a • x+b • y)=a*pyramidLevel h x+b*pyramidLevel h y := by
  change (a*x.2+b*y.2)/h=a*(x.2/h)+b*(y.2/h)
  ring

theorem boxPyramid_closed (lo hi tip : Z n) (h : ℝ) :
    IsClosed (boxPyramid lo hi tip h) := by
  have he : boxPyramid lo hi tip h =
      {x : Ambient n | 0 ≤ pyramidLevel h x} ∩
      {x : Ambient n | pyramidLevel h x ≤ 1} ∩
      ⋂ j, {x : Ambient n |
        (1-pyramidLevel h x)*lo j+pyramidLevel h x*tip j ≤ x.1 j ∧
        x.1 j ≤ (1-pyramidLevel h x)*hi j+pyramidLevel h x*tip j} := by
    ext x
    simp [boxPyramid,and_assoc]
  rw [he]
  refine ((isClosed_le continuous_const ?_).inter
    (isClosed_le ?_ continuous_const)).inter (isClosed_iInter fun j => ?_)
  · unfold pyramidLevel; fun_prop
  · unfold pyramidLevel; fun_prop
  · rw [setOf_and]
    refine (isClosed_le ?_ ?_).inter (isClosed_le ?_ ?_) <;> (try unfold pyramidLevel) <;> fun_prop

theorem boxPyramidInterior_open (lo hi tip : Z n) (h : ℝ) :
    IsOpen (boxPyramidInterior lo hi tip h) := by
  have he : boxPyramidInterior lo hi tip h =
      {x : Ambient n | 0 < pyramidLevel h x} ∩
      {x : Ambient n | pyramidLevel h x < 1} ∩
      ⋂ j, {x : Ambient n |
        (1-pyramidLevel h x)*lo j+pyramidLevel h x*tip j < x.1 j ∧
        x.1 j < (1-pyramidLevel h x)*hi j+pyramidLevel h x*tip j} := by
    ext x
    simp [boxPyramidInterior,and_assoc]
  rw [he]
  refine ((isOpen_lt continuous_const ?_).inter
    (isOpen_lt ?_ continuous_const)).inter (isOpen_iInter_of_finite fun j => ?_)
  · unfold pyramidLevel; fun_prop
  · unfold pyramidLevel; fun_prop
  · rw [setOf_and]
    refine (isOpen_lt ?_ ?_).inter (isOpen_lt ?_ ?_) <;> (try unfold pyramidLevel) <;> fun_prop

theorem boxPyramid_base (lo hi tip : Z n) (h : ℝ) (z : Z n) :
    (z,(0 : ℝ)) ∈ boxPyramid lo hi tip h ↔ ∀ j, lo j ≤ z j ∧ z j ≤ hi j := by
  simp [boxPyramid,pyramidLevel]

theorem boxPyramid_tip (lo hi tip : Z n) {h : ℝ} (hh : h ≠ 0) :
    (tip,h) ∈ boxPyramid lo hi tip h := by
  simp [boxPyramid,pyramidLevel,hh]

/-- A point half way from the centre of the complete base to the tip.
All of its coordinate inequalities are strict. -/
def pyramidCentre (lo hi tip : Z n) (h : ℝ) : Ambient n :=
  (fun j => ((lo j+hi j)/2+tip j)/2,h/2)

theorem pyramidCentre_mem (lo hi tip : Z n) {h : ℝ} (hh : h ≠ 0)
    (hwidth : ∀ j, lo j < hi j) :
    pyramidCentre lo hi tip h ∈ boxPyramidInterior lo hi tip h := by
  have he : pyramidLevel h (pyramidCentre lo hi tip h)=1/2 := by
    dsimp [pyramidLevel,pyramidCentre]
    field_simp [hh]
  refine ⟨by rw [he]; norm_num,by rw [he]; norm_num,?_⟩
  intro j
  rw [he]
  change (1-1/2)*lo j+(1/2)*tip j < ((lo j+hi j)/2+tip j)/2 ∧
    ((lo j+hi j)/2+tip j)/2 < (1-1/2)*hi j+(1/2)*tip j
  constructor <;> linarith [hwidth j]

private theorem mix_lt_right {x y c t : ℝ} (hx : x ≤ c) (hy : y < c)
    (ht : 0 < t) (ht' : t < 1) : (1-t)*x+t*y < c := by
  calc
    _ ≤ (1-t)*c+t*y := add_le_add
      (mul_le_mul_of_nonneg_left hx (by linarith)) le_rfl
    _ < (1-t)*c+t*c := add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hy ht)
    _ = c := by ring

private theorem mix_lt_left {x y c t : ℝ} (hx : c ≤ x) (hy : c < y)
    (ht : 0 < t) (ht' : t < 1) : c < (1-t)*x+t*y := by
  calc
    c = (1-t)*c+t*c := by ring
    _ < (1-t)*c+t*y := add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hy ht)
    _ ≤ (1-t)*x+t*y := add_le_add
      (mul_le_mul_of_nonneg_left hx (by linarith)) le_rfl

/-- Every closed-pyramid point is approached through the actual open
polyhedron, by mixing toward any strict interior point. -/
theorem boxPyramid_mix_interior (lo hi tip : Z n) (h : ℝ)
    {x y : Ambient n} (hx : x ∈ boxPyramid lo hi tip h)
    (hy : y ∈ boxPyramidInterior lo hi tip h) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    (1-t) • x+t • y ∈ boxPyramidInterior lo hi tip h := by
  rw [boxPyramidInterior]
  simp only [mem_setOf_eq, pyramidLevel_mix]
  refine ⟨mix_lt_left hx.1 hy.1 ht ht',mix_lt_right hx.2.1 hy.2.1 ht ht',?_⟩
  intro j
  have hxlo : 0 ≤ x.1 j-((1-pyramidLevel h x)*lo j+pyramidLevel h x*tip j) :=
    sub_nonneg.mpr (hx.2.2 j).1
  have hylo : 0 < y.1 j-((1-pyramidLevel h y)*lo j+pyramidLevel h y*tip j) :=
    sub_pos.mpr (hy.2.2 j).1
  have hxhi : 0 ≤ ((1-pyramidLevel h x)*hi j+pyramidLevel h x*tip j)-x.1 j :=
    sub_nonneg.mpr (hx.2.2 j).2
  have hyhi : 0 < ((1-pyramidLevel h y)*hi j+pyramidLevel h y*tip j)-y.1 j :=
    sub_pos.mpr (hy.2.2 j).2
  have hlo := mix_lt_left hxlo hylo ht ht'
  have hhi := mix_lt_left hxhi hyhi ht ht'
  change (1-((1-t)*pyramidLevel h x+t*pyramidLevel h y))*lo j+
      ((1-t)*pyramidLevel h x+t*pyramidLevel h y)*tip j < (1-t)*x.1 j+t*y.1 j ∧
    (1-t)*x.1 j+t*y.1 j <
      (1-((1-t)*pyramidLevel h x+t*pyramidLevel h y))*hi j+
        ((1-t)*pyramidLevel h x+t*pyramidLevel h y)*tip j
  constructor <;> nlinarith [hlo,hhi]

theorem closure_boxPyramidInterior (lo hi tip : Z n) {h : ℝ} (hh : h ≠ 0)
    (hwidth : ∀ j, lo j < hi j) :
    closure (boxPyramidInterior lo hi tip h)=boxPyramid lo hi tip h := by
  apply Subset.antisymm
  · exact closure_minimal (boxPyramidInterior_subset lo hi tip h) (boxPyramid_closed lo hi tip h)
  · intro x hx
    let c := pyramidCentre lo hi tip h
    let f : ℝ → Ambient n := fun t => (1-t) • x+t • c
    have hf : Continuous f := by dsimp [f]; fun_prop
    have hm : MapsTo f (Ioo (0 : ℝ) 1) (boxPyramidInterior lo hi tip h) := by
      intro t ht
      exact boxPyramid_mix_interior lo hi tip h hx (pyramidCentre_mem lo hi tip hh hwidth) ht.1 ht.2
    have hz : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      exact ⟨le_rfl,by norm_num⟩
    simpa [f] using hm.closure hf hz

theorem boxPyramidInterior_convex (lo hi tip : Z n) (h : ℝ) :
    Convex ℝ (boxPyramidInterior lo hi tip h) := by
  intro x hx y hy a b ha hb hab
  by_cases hb0 : b=0
  · have ha1 : a=1 := by linarith
    simpa only [ha1,hb0,one_smul,zero_smul,add_zero] using hx
  by_cases ha0 : a=0
  · have hb1 : b=1 := by linarith
    simpa only [ha0,hb1,zero_smul,one_smul,zero_add] using hy
  have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have he : a=1-b := by linarith
  rw [he]
  exact boxPyramid_mix_interior lo hi tip h
    (boxPyramidInterior_subset lo hi tip h hx) hy
    (lt_of_le_of_ne hb (Ne.symm hb0)) (by linarith)

theorem boxPyramidInterior_connected (lo hi tip : Z n) {h : ℝ} (hh : h ≠ 0)
    (hwidth : ∀ j, lo j < hi j) :
    IsConnected (boxPyramidInterior lo hi tip h) :=
  ⟨⟨pyramidCentre lo hi tip h,pyramidCentre_mem lo hi tip hh hwidth⟩,
    (boxPyramidInterior_convex lo hi tip h).isPreconnected⟩

/-- The strict formula is the full ordinary interior of the closed
pyramid, rather than an arbitrarily chosen dense open subset. -/
theorem interior_boxPyramid (lo hi tip : Z n) {h : ℝ} (hh : h ≠ 0)
    (hwidth : ∀ j, lo j < hi j) :
    interior (boxPyramid lo hi tip h)=boxPyramidInterior lo hi tip h := by
  have ho := boxPyramidInterior_open lo hi tip h
  have hne : (interior (boxPyramidInterior lo hi tip h)).Nonempty := by
    rw [ho.interior_eq]
    exact (boxPyramidInterior_connected lo hi tip hh hwidth).1
  rw [← closure_boxPyramidInterior lo hi tip hh hwidth,
    (boxPyramidInterior_convex lo hi tip h).interior_closure_eq_interior_of_nonempty_interior hne,
    ho.interior_eq]

/-- Positivity is for the genuine Euclidean volume after the coordinate
homeomorphism; no product-coordinate energy identification is made. -/
theorem boxPyramidInterior_euclidean_positive (lo hi tip : Z n) {h : ℝ} (hh : h ≠ 0)
    (hwidth : ∀ j, lo j < hi j) :
    0 < volume ((coordHomeomorph n).symm '' boxPyramidInterior lo hi tip h) := by
  have ho := (coordHomeomorph n).symm.isOpenMap _ (boxPyramidInterior_open lo hi tip h)
  exact ho.measure_pos volume
    ((boxPyramidInterior_connected lo hi tip hh hwidth).1.image _)

/-- The closed pyramid has a coordinate bound independent of the
possibly very small normal height. -/
theorem boxPyramid_coordinate_bounds (lo hi tip : Z n) (h : ℝ)
    {x : Ambient n} (hx : x ∈ boxPyramid lo hi tip h) (j : Fin (n+1)) :
    min (lo j) (tip j) ≤ x.1 j ∧ x.1 j ≤ max (hi j) (tip j) := by
  let r := pyramidLevel h x
  have hr : 0 ≤ r := hx.1
  have hr' : 0 ≤ 1-r := by dsimp [r]; linarith [hx.2.1]
  constructor
  · have h1 := mul_le_mul_of_nonneg_left (min_le_left (lo j) (tip j)) hr'
    have h2 := mul_le_mul_of_nonneg_left (min_le_right (lo j) (tip j)) hr
    have h3 := (hx.2.2 j).1
    change (1-r)*lo j+r*tip j ≤ x.1 j at h3
    nlinarith
  · have h1 := mul_le_mul_of_nonneg_left (le_max_left (hi j) (tip j)) hr'
    have h2 := mul_le_mul_of_nonneg_left (le_max_right (hi j) (tip j)) hr
    have h3 := (hx.2.2 j).2
    change x.1 j ≤ (1-r)*hi j+r*tip j at h3
    nlinarith

theorem boxPyramid_normal_bound (lo hi tip : Z n) {h : ℝ} (hh : h ≠ 0)
    {x : Ambient n} (hx : x ∈ boxPyramid lo hi tip h) : |x.2| ≤ |h| := by
  have he : x.2=h*pyramidLevel h x := by unfold pyramidLevel; field_simp [hh]
  rw [he,abs_mul,abs_of_nonneg hx.1]
  exact mul_le_of_le_one_right (abs_nonneg h) hx.2.1

theorem boxPyramid_compact (lo hi tip : Z n) {h : ℝ} (hh : h ≠ 0) :
    IsCompact (boxPyramid lo hi tip h) := by
  let K : Set (Ambient n) :=
    (Set.pi Set.univ (fun j => Icc (min (lo j) (tip j)) (max (hi j) (tip j)))) ×ˢ
      Icc (-|h|) |h|
  have hK : IsCompact K :=
    (isCompact_univ_pi (fun _ => isCompact_Icc)).prod isCompact_Icc
  apply hK.of_isClosed_subset (boxPyramid_closed lo hi tip h)
  intro x hx
  refine ⟨?_,abs_le.mp (boxPyramid_normal_bound lo hi tip hh hx)⟩
  intro j hj
  exact boxPyramid_coordinate_bounds lo hi tip h hx j

theorem boxPyramid_tip_neighborhood (lo hi tip : Z n) {h : ℝ} (hh : h ≠ 0)
    (hwidth : ∀ j, lo j < hi j) {U : Set (Ambient n)} (hU : IsOpen U)
    (htip : (tip,h) ∈ U) : (U ∩ boxPyramidInterior lo hi tip h).Nonempty := by
  have hc : (tip,h) ∈ closure (boxPyramidInterior lo hi tip h) := by
    rw [closure_boxPyramidInterior lo hi tip hh hwidth]
    exact boxPyramid_tip lo hi tip hh
  exact mem_closure_iff.mp hc U hU htip

/-- The Euclidean overlap with every open tip neighborhood has positive
volume. This is stronger than a point contact between two closed sets. -/
theorem boxPyramid_tip_junction_positive (lo hi tip : Z n) {h : ℝ} (hh : h ≠ 0)
    (hwidth : ∀ j, lo j < hi j) {U : Set (E (n+2))} (hU : IsOpen U)
    (htip : joinCoord n (tip,h) ∈ U) :
    0 < volume (U ∩ ((coordHomeomorph n).symm '' boxPyramidInterior lo hi tip h)) := by
  have hne := boxPyramid_tip_neighborhood lo hi tip hh hwidth
    (hU.preimage (coordHomeomorph n).symm.continuous) htip
  obtain ⟨x,hxU,hx⟩ := hne
  have ho := (coordHomeomorph n).symm.isOpenMap _ (boxPyramidInterior_open lo hi tip h)
  exact (hU.inter ho).measure_pos volume ⟨joinCoord n x,hxU,⟨x,hx,rfl⟩⟩

end RitzPk.PacketPacking
