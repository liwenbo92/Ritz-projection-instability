import RitzPk.Seeds.PlanarChildSimilarities

/-! Geometric clearance from the true nonconvex parent boundary, and
actual interior points of the whole shared frame edges. The proofs
are in physical Euclidean coordinates after an explicit homeomorphism.
No identification of arbitrary cracked domains with regularizations. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace RitzPk.PlanarGeometry
open Set RitzMain.Analysis.Sobolev RitzMain.Geometry.OrderedRefinement
open scoped Classical

def pairPlaneHomeomorph : Point ≃ₜ E 2 where
  toFun := pairPlane
  invFun x := (x 0,x 1)
  left_inv p := by rcases p with ⟨a,b⟩; rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  continuous_toFun := pairPlane.continuous_of_finiteDimensional
  continuous_invFun := by fun_prop

def edgeHull (a b : Point) : Set Point := convexHull ℝ ({a,b}:Set Point)

theorem edgeHull_subset_triangle (a b c : Point) : edgeHull a b⊆triangle a b c :=
  convexHull_mono (show ({a,b} : Set Point) ⊆ {a,b,c} by intro z hz; simp at hz ⊢; tauto)

theorem edgeHull_symm (a b : Point) : edgeHull a b=edgeHull b a := by
  unfold edgeHull; congr 1; ext x; simp [or_comm]

theorem orient_continuous (a b : Point) : Continuous (orient a b) := by
  unfold orient det; fun_prop

/-- A zero side coordinate is precisely on the corresponding closed
edge, as follows from the full barycentric reconstruction. -/
theorem triangle_zero_side_mem_edge {a b c x : Point} (h : 0<orient a b c)
    (hx : x∈triangle a b c) (hz : orient a b x=0) : x∈edgeHull a b := by
  have hn:0≤orient b c x ∧ 0≤orient c a x := ⟨((mem_triangle_iff_orientation h).mp hx).2.1,
    ((mem_triangle_iff_orientation h).mp hx).2.2⟩
  let r:=orient b c x/orient a b c
  let s:=orient c a x/orient a b c
  have hr:0≤r:=div_nonneg hn.1 h.le
  have hs : 0 ≤ s := div_nonneg hn.2 h.le
  have hsum:r+s=1:=by
    dsimp [r,s]; rw [← add_div,show orient b c x+orient c a x=orient a b c by linarith [triangle_orientation_sum a b c x],div_self h.ne']
  have hrec:r•a+s•b=x:=by
    have he:=triangle_orientation_reconstruct a b c x
    rw [hz,zero_smul,add_zero] at he
    apply Prod.ext
    · change r*a.1+s*b.1=x.1
      have he0 : orient b c x*a.1+orient c a x*b.1=orient a b c*x.1 := congrArg Prod.fst he
      dsimp [r,s]
      field_simp [h.ne'] <;> linarith only [he0]
    · change r*a.2+s*b.2=x.2
      have he1 : orient b c x*a.2+orient c a x*b.2=orient a b c*x.2 := congrArg Prod.snd he
      dsimp [r,s]
      field_simp [h.ne'] <;> linarith only [he1]
  rw [← hrec]
  exact convex_convexHull ℝ ({a,b}:Set Point) (subset_convexHull ℝ _ (by simp))
    (subset_convexHull ℝ _ (by simp)) hr hs hsum

theorem triangle_pos_sides_interior {a b c x : Point} (h : 0<orient a b c)
    (h₀ : 0<orient a b x) (h₁ : 0<orient b c x) (h₂ : 0<orient c a x) :
    x∈interior (triangle a b c) := by
  let U : Set Point := {y | 0<orient a b y ∧ 0<orient b c y ∧ 0<orient c a y}
  have hU:IsOpen U:=(isOpen_lt continuous_const (orient_continuous _ _)).inter
    ((isOpen_lt continuous_const (orient_continuous _ _)).inter (isOpen_lt continuous_const (orient_continuous _ _)))
  have hs : U ⊆ triangle a b c := by
    intro y hy
    exact (mem_triangle_iff_orientation h).mpr ⟨hy.1.le,hy.2.1.le,hy.2.2.le⟩
  exact interior_maximal hs hU ⟨h₀,h₁,h₂⟩

/-- A genuine two-sided open neighborhood at the shared line. No
convexity assumption on the union of the two triangles is necessary. -/
theorem two_triangles_open_near_shared {a b c d x : Point}
    (hc : 0<orient a b c) (hd : 0<orient b a d)
    (h₁:0<orient b c x) (h₂:0<orient c a x)
    (h₃:0<orient a d x) (h₄:0<orient d b x) :
    x∈interior (triangle a b c∪triangle b a d) := by
  let U:Set Point:={y | 0<orient b c y ∧ 0<orient c a y ∧ 0<orient a d y ∧ 0<orient d b y}
  have hU:IsOpen U:=(isOpen_lt continuous_const (orient_continuous _ _)).inter
    ((isOpen_lt continuous_const (orient_continuous _ _)).inter
      ((isOpen_lt continuous_const (orient_continuous _ _)).inter (isOpen_lt continuous_const (orient_continuous _ _))))
  have hs:U⊆triangle a b c∪triangle b a d:=by
    intro y hy
    by_cases hh:0≤orient a b y
    · exact Or.inl ((mem_triangle_iff_orientation hc).mpr ⟨hh,hy.1.le,hy.2.1.le⟩)
    · exact Or.inr ((mem_triangle_iff_orientation hd).mpr ⟨by rw [orient_swap]; linarith,hy.2.2.1.le,hy.2.2.2.le⟩)
  exact interior_maximal hs hU ⟨h₁,h₂,h₃,h₄⟩

/-- In particular the midpoint of the full shared edge is interior to
the two-cell union. This is the physical graph's missing local premise. -/
theorem two_triangles_midpoint_interior (a b c d : Point)
    (hc:0<orient a b c) (hd:0<orient b a d) :
    (1/2:ℝ)•a+(1/2:ℝ)•b∈interior (triangle a b c∪triangle b a d) := by
  apply two_triangles_open_near_shared hc hd
  · rw [orient_affine _ _ _ _ _ _ (by norm_num),orient_cyclic a b c,orient_self_first]; linarith
  · rw [orient_affine _ _ _ _ _ _ (by norm_num),orient_self_last]
    have he:orient c a b=orient a b c:=by rw [orient_cyclic c a b]
    rw [he]; linarith
  · rw [orient_affine _ _ _ _ _ _ (by norm_num),orient_self_first,orient_cyclic b a d]; linarith
  · rw [orient_affine _ _ _ _ _ _ (by norm_num),orient_self_last]
    have he:orient d b a=orient b a d:=by rw [orient_cyclic d b a]
    rw [he]; linarith

/-- Points of a two-triangle parent away from its four outer edges
are interior, including points on the old complete diagonal. -/
theorem two_triangles_interior_of_away {a b c d x : Point}
    (hc:0<orient a b c) (hd:0<orient b a d)
    (hx:x∈triangle a b c∪triangle b a d)
    (hbc:x∉edgeHull b c) (hca:x∉edgeHull c a)
    (had:x∉edgeHull a d) (hdb:x∉edgeHull d b) :
    x∈interior (triangle a b c∪triangle b a d) := by
  have pos₁ (h:x∈triangle a b c):0<orient b c x ∧ 0<orient c a x:=by
    have h₁: x∈triangle b c a := by rwa [triangle_cyclic a b c]
    have h₂: x∈triangle c a b := by rw [triangle_cyclic b c a]; exact h₁
    constructor
    · apply lt_of_le_of_ne ((mem_triangle_iff_orientation hc).mp h).2.1
      intro hz; exact hbc (triangle_zero_side_mem_edge (by rwa [orient_cyclic a b c]) h₁ hz.symm)
    · apply lt_of_le_of_ne ((mem_triangle_iff_orientation hc).mp h).2.2
      intro hz; exact hca (triangle_zero_side_mem_edge (by rw [← orient_cyclic c a b]; exact hc) h₂ hz.symm)
  have pos₂ (h:x∈triangle b a d):0<orient a d x ∧ 0<orient d b x:=by
    have h₁: x∈triangle a d b := by rwa [triangle_cyclic b a d]
    have h₂: x∈triangle d b a := by rw [triangle_cyclic a d b]; exact h₁
    constructor
    · apply lt_of_le_of_ne ((mem_triangle_iff_orientation hd).mp h).2.1
      intro hz; exact had (triangle_zero_side_mem_edge (by rwa [orient_cyclic b a d]) h₁ hz.symm)
    · apply lt_of_le_of_ne ((mem_triangle_iff_orientation hd).mp h).2.2
      intro hz; exact hdb (triangle_zero_side_mem_edge (by rw [← orient_cyclic d b a]; exact hd) h₂ hz.symm)
  rcases hx with h|h
  · obtain ⟨h₁,h₂⟩:=pos₁ h
    have hn:=((mem_triangle_iff_orientation hc).mp h).1
    by_cases hz:orient a b x=0
    · have hx':x∈triangle b a d:=edgeHull_subset_triangle b a d (by rw [edgeHull_symm]; exact triangle_zero_side_mem_edge hc h hz)
      exact two_triangles_open_near_shared hc hd h₁ h₂ (pos₂ hx').1 (pos₂ hx').2
    · exact interior_mono subset_union_left (triangle_pos_sides_interior hc (lt_of_le_of_ne hn (Ne.symm hz)) h₁ h₂)
  · obtain ⟨h₃,h₄⟩:=pos₂ h
    have hn:=((mem_triangle_iff_orientation hd).mp h).1
    by_cases hz:orient b a x=0
    · have hx':x∈triangle a b c:=edgeHull_subset_triangle a b c (by rw [edgeHull_symm]; exact triangle_zero_side_mem_edge hd h hz)
      exact two_triangles_open_near_shared hc hd (pos₁ hx').1 (pos₁ hx').2 h₃ h₄
    · exact interior_mono subset_union_right (triangle_pos_sides_interior hd (lt_of_le_of_ne hn (Ne.symm hz)) h₃ h₄)

/-- Literal root boundary edges and the frame cell which owns each. -/
def rootEdgeLabels (i : Fin 4) : Finset (Fin 14) := {i.castLE (by omega), (i+1).castLE (by omega)}
def rootEdgeCell : Fin 4 → Fin 22 := ![0,2,5,8]

theorem rootEdgeLabels_subset : ∀ i, rootEdgeLabels i⊆fullLabels (rootEdgeCell i) := by decide +kernel

theorem rootEdgeLabels_child_disjoint : ∀ i c j, Disjoint (rootEdgeLabels i) (fullLabels (capIndex c j)) := by decide +kernel

def rootEdgePhysical (α u η ζ ε : ℝ) (i : Fin 4) : Set (E 2) :=
  convexHull ℝ (euclideanFullVertex α u η ζ ε '' (rootEdgeLabels i:Set (Fin 14)))

/-- Each complete child cap misses every root boundary edge. The proof
uses the actual simplex face law plus nonempty positive support. -/
theorem childCap_avoids_rootEdge (α u η ζ ε : ℝ) (hsg : FullSigns α u η ζ ε)
    (i : Fin 4) (c : Fin 2) : Disjoint (rootEdgePhysical α u η ζ ε i)
      (basisUnion (childCapBasis α u η ζ ε hsg c)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨j,hj⟩:=mem_iUnion.mp hy
  let b:=fullFilledBasis α u η ζ ε hsg
  let I:=rootEdgeCell i
  let J:=capIndex c j
  have hJ:x∈basisHull b J:=hj
  have hI:x∈basisHull b I:=by
    apply convexHull_mono _ hx
    rw [fullFilledBasis_range]
    exact Set.image_mono (rootEdgeLabels_subset i)
  let L:Set (Fin 3):={s | b I s∈euclideanFullVertex α u η ζ ε '' (rootEdgeLabels i:Set (Fin 14))}
  have hL:b I '' L=euclideanFullVertex α u η ζ ε '' (rootEdgeLabels i:Set (Fin 14)):=by
    apply Set.Subset.antisymm
    · rintro _ ⟨a,ha,rfl⟩; exact ha
    · intro y hy
      have hy':y∈range (b I):=by rw [fullFilledBasis_range]; exact Set.image_mono (rootEdgeLabels_subset i) hy
      obtain ⟨a,rfl⟩:=hy'; exact ⟨a,hy,rfl⟩
  obtain ⟨a,ha⟩:=positiveSupport_nonempty b I hI
  have haL:a∈L:=by
    by_contra hn
    have hz:=coord_eq_zero_on_vertex_face (b I) L (show x∈convexHull ℝ (b I '' L) by rwa [hL]) hn
    linarith [(Finset.mem_filter.mp ha).2]
  have haJ:=positiveSupport_vertices_mem b (fullFilledBasis_inter α u η ζ ε hsg) I J hI hJ a ha
  rw [fullFilledBasis_range] at haJ
  obtain ⟨l,hl,he⟩:=haL
  obtain ⟨m,hm,he'⟩:=haJ
  have h:=euclideanFullVertex_injective α u η ζ ε hsg (he.trans he'.symm)
  subst m
  exact Finset.disjoint_left.mp (rootEdgeLabels_child_disjoint i c j) hl hm

/-- Exact transport of all four edge hulls. -/
theorem rootEdge_image (α u η ζ ε : ℝ) (i : Fin 4) :
    rootEdgePhysical α u η ζ ε i=pairPlane '' edgeHull (parent u i) (parent u (i+1)) := by
  have h (A : Set Point) : pairPlane '' convexHull ℝ A = convexHull ℝ (pairPlane '' A) :=
    pairPlane.toAffineMap.image_convexHull _
  rw [rootEdgePhysical,edgeHull,h]
  congr 1
  simp only [rootEdgeLabels,Finset.coe_insert,Finset.coe_singleton,
    Set.image_insert_eq,Set.image_singleton]
  fin_cases i <;> rfl

/-- Strict clearance of both CLOSED caps in the actual parent interior.
No extra shrinking of the positive ordered parameters is needed. -/
theorem planarCaps_strict_clearance (α u η ζ ε : ℝ) (hsg:FullSigns α u η ζ ε)
    (hu:0<u) (hu':u<1)
    (hcov:parentBody u=(⋃ i:Fin 18,frameHull α u η ζ ε i)∪centralCapBody α u η ε∪placedReceiverCapBody α u η ζ ε)
    (c:Fin 2) : basisUnion (childCapBasis α u η ζ ε hsg c)⊆
      (basisUnionOpen (fullFilledBasis α u η ζ ε hsg):Set (E 2)) := by
  intro x hx
  have hbody:x∈basisUnion (fullFilledBasis α u η ζ ε hsg):=by
    rw [filledBasis_cover_split α u η ζ ε hsg]
    fin_cases c
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  rw [filledBasis_actual_parent α u η ζ ε hsg hcov] at hbody
  obtain ⟨y,hy,rfl⟩:=hbody
  have havoid(i:Fin 4):y∉edgeHull (parent u i) (parent u (i+1)):=by
    intro h
    have hp:pairPlane y∈rootEdgePhysical α u η ζ ε i:=by rw [rootEdge_image]; exact ⟨y,h,rfl⟩
    exact Set.disjoint_left.mp (childCap_avoids_rootEdge α u η ζ ε hsg i c) hp hx
  have h₀:0<orient (parent u 1) (parent u 3) (parent u 0):=by
    rw [orient_cyclic (parent u 0) (parent u 1) (parent u 3), (parent_cap_dets u).1]
    exact div_pos (mul_pos (mul_pos (by norm_num) hu) (sub_pos.mpr hu')) (by norm_num)
  have h₁:0<orient (parent u 3) (parent u 1) (parent u 2):=by
    rw [← orient_cyclic (parent u 3) (parent u 1) (parent u 2),(parent_cap_dets u).2]; positivity
  have hP:parentBody u=triangle (parent u 1) (parent u 3) (parent u 0)∪
      triangle (parent u 3) (parent u 1) (parent u 2):=by
    unfold parentBody
    rw [triangle_cyclic (parent u 0) (parent u 1) (parent u 3),
      triangle_cyclic (parent u 3) (parent u 1) (parent u 2)]
  rw [hP] at hy
  have hy':y∈interior (parentBody u):=by
    rw [hP]
    apply two_triangles_interior_of_away h₀ h₁ hy
    · simpa using havoid 3
    · simpa using havoid 0
    · simpa using havoid 1
    · simpa using havoid 2
  change pairPlane y∈interior (basisUnion (fullFilledBasis α u η ζ ε hsg))
  rw [filledBasis_actual_parent α u η ζ ε hsg hcov]
  change pairPlaneHomeomorph y ∈ interior (pairPlaneHomeomorph '' parentBody u)
  rw [← pairPlaneHomeomorph.image_interior]
  exact ⟨y,hy',rfl⟩

end RitzPk.PlanarGeometry
