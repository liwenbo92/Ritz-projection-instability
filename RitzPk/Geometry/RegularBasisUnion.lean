import RitzPk.Geometry.PhysicalMeshJoin
import RitzMain.Geometry.SimplexFaceCut
import RitzMain.Geometry.SimplicialComplexFromBases

/-! Finite genuine full simplex unions: actual regular-open domain, whole
boundary face covering and relative-support locality. This applies to a
newly constructed regular-open patch ONLY, not a cracked domain whose
closure happens to be the same. The key is a local homothety in the star
of the positive barycentric support; no manifold or convexity assumption
on the union is needed. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open Set RitzMain.Analysis.Sobolev RitzMain.Geometry.OrderedRefinement
open scoped Classical
variable {d : ℕ} {I : Type*} [Fintype I]
variable (b : I → AffineBasis (Fin (d+1)) ℝ (E d))

def basisHull (i : I) : Set (E d) := convexHull ℝ (range (b i))
def basisUnion : Set (E d) := ⋃ i, basisHull b i

theorem basisHull_mem_iff (i : I) (x : E d) :
    x ∈ basisHull b i ↔ ∀ j, 0 ≤ (b i).coord j x := by
  rw [basisHull, (b i).convexHull_eq_nonneg_coord]
  rfl

theorem basisHull_closed (i : I) : IsClosed (basisHull b i) :=
  ((finite_range (b i)).isCompact_convexHull ℝ).isClosed

theorem basisHull_regular (i : I) : closure (interior (basisHull b i)) = basisHull b i := by
  unfold basisHull
  rw [(convex_convexHull ℝ (range (b i))).closure_interior_eq_closure_of_nonempty_interior
    ⟨Finset.univ.centroid ℝ (b i),(b i).centroid_mem_interior_convexHull⟩]
  exact (basisHull_closed b i).closure_eq

theorem basisUnion_closed : IsClosed (basisUnion b) :=
  isClosed_iUnion_of_finite (basisHull_closed b)

theorem basisUnion_regular : closure (interior (basisUnion b)) = basisUnion b := by
  apply Subset.antisymm (closure_minimal interior_subset (basisUnion_closed b))
  intro x hx
  obtain ⟨i,hi⟩:=mem_iUnion.mp hx
  have hi' : x∈closure (interior (basisHull b i)) := by rwa [basisHull_regular]
  exact closure_mono (interior_mono (subset_iUnion (basisHull b) i)) hi'

def basisUnionOpen : TopologicalSpace.Opens (E d) := ⟨interior (basisUnion b),isOpen_interior⟩

def positiveSupport (i : I) (x : E d) : Finset (Fin (d+1)) :=
  Finset.univ.filter (fun j => 0<(b i).coord j x)

def supportHull (i : I) (x : E d) : Set (E d) :=
  convexHull ℝ ((b i) '' (positiveSupport b i x : Set (Fin (d+1))))

theorem positiveSupport_nonempty (i : I) {x : E d} (hx : x∈basisHull b i) :
    (positiveSupport b i x).Nonempty := by
  have hn := (basisHull_mem_iff b i _).mp hx
  by_contra h
  have hz (j : Fin (d+1)) : (b i).coord j x=0 := by
    apply le_antisymm _ (hn j)
    apply le_of_not_gt
    intro hp; exact h ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩
  have hsum := (b i).sum_coord_apply_eq_one x
  simp [hz] at hsum

theorem mem_supportHull (i : I) {x : E d} (hx : x∈basisHull b i) : x∈supportHull b i x := by
  apply (mem_vertex_face_iff (b i) _ x).mpr
  refine ⟨hx,?_⟩
  intro j hj
  have hn := (basisHull_mem_iff b i _).mp hx j
  have hnp : ¬0<(b i).coord j x := by simpa [positiveSupport] using hj
  exact le_antisymm (le_of_not_gt hnp) hn

theorem supportHull_subset (i : I) (x : E d) : supportHull b i x ⊆ basisHull b i :=
  convexHull_mono (by rintro _ ⟨j,hj,rfl⟩; exact mem_range_self j)

variable (hcell : ∀ i j, basisHull b i ∩ basisHull b j =
    convexHull ℝ (range (b i) ∩ range (b j)))

include hcell in
/-- Any full cell containing the point contains every vertex of its
positive barycentric support in the original cell. -/
theorem positiveSupport_vertices_mem (i j : I) {x : E d} (hi : x∈basisHull b i)
    (hj : x∈basisHull b j) (a : Fin (d+1)) (ha : a∈positiveSupport b i x) : b i a∈range (b j) := by
  let K : Set (Fin (d+1)) := {t | b i t∈range (b j)}
  have he : (b i) '' K=range (b i) ∩ range (b j) := by
    ext y; constructor
    · rintro ⟨t,ht,rfl⟩; exact ⟨mem_range_self t,ht⟩
    · rintro ⟨⟨t,rfl⟩,ht⟩; exact ⟨t,ht,rfl⟩
  have hK : x∈convexHull ℝ ((b i) '' K) := by rw [he,← hcell i j]; exact ⟨hi,hj⟩
  by_contra hnot
  have hz := coord_eq_zero_on_vertex_face (b i) K hK hnot
  have hp := (Finset.mem_filter.mp ha).2
  linarith

include hcell in
/-- The relative-interior points of the same actual vertex face have the
same interior status in the whole union. To transport an interior ball,
shrink it about a suitable point of that face. Only the finite star of
cells containing the support participates. -/
theorem interior_of_same_positiveSupport (i : I) {x y : E d}
    (hx : x∈basisHull b i) (hy : y∈basisHull b i)
    (heq : positiveSupport b i x=positiveSupport b i y)
    (hyint : y∈interior (basisUnion b)) : x∈interior (basisUnion b) := by
  let J : Finset (Fin (d+1)) := positiveSupport b i x
  let bad : Set I := {j | ¬(b i) '' (J : Set (Fin (d+1))) ⊆ range (b j)}
  let V : Set (E d) := interior (basisUnion b) \ ⋃ j : bad, basisHull b j.val
  have hVopen : IsOpen V := isOpen_interior.sdiff (isClosed_iUnion_of_finite (fun j : bad => basisHull_closed b j.val))
  have hyV : y∈V := by
    refine ⟨hyint,?_⟩
    rintro hybad
    obtain ⟨j,hj⟩:=mem_iUnion.mp hybad
    apply j.property
    rintro z ⟨a,ha,rfl⟩
    apply positiveSupport_vertices_mem b hcell i j.val hy hj a
    simpa [J,← heq] using ha
  -- A small rho>0 preserves all strictly positive x coordinates.
  let U : Set ℝ := ⋂ a : J, {r | 0<(b i).coord a.val x-r*(b i).coord a.val y}
  have hUopen : IsOpen U := isOpen_iInter_of_finite fun a => isOpen_lt continuous_const (by fun_prop)
  have h0 : (0:ℝ)∈U := by
    apply mem_iInter.mpr; intro a
    simpa using (Finset.mem_filter.mp a.property).2
  obtain ⟨δ,hδ,hball⟩:=Metric.mem_nhds_iff.mp (hUopen.mem_nhds h0)
  let rho : ℝ := min (δ / 2) (1 / 2)
  have hrho : 0<rho := by dsimp [rho]; positivity
  have hrho' : rho<1 := by dsimp [rho]; have := min_le_right (δ/2) (1/2:ℝ); linarith
  have hrhoδ : rho<δ := by dsimp [rho]; have := min_le_left (δ/2) (1/2:ℝ); linarith
  have hrhoU : rho∈U := hball (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hrho] using hrhoδ)
  let z := AffineMap.lineMap y x (1-rho)⁻¹
  have hzcoord (a : Fin (d+1)) : (b i).coord a z=((b i).coord a x-rho*(b i).coord a y)/(1-rho) := by
    rw [show z=AffineMap.lineMap y x (1-rho)⁻¹ from rfl,AffineMap.apply_lineMap,AffineMap.lineMap_apply_ring]
    field_simp [sub_ne_zero.mpr (ne_of_gt hrho')]; ring
  have hzface : z∈supportHull b i x := by
    apply (mem_vertex_face_iff (b i) _ z).mpr
    have hzoutside (a : Fin (d+1)) (ha : a∉J) : (b i).coord a z=0 := by
      have hx0 := coord_eq_zero_on_vertex_face (b i) (J : Set (Fin (d+1))) (mem_supportHull b i hx) ha
      have hy0 := coord_eq_zero_on_vertex_face (b i) (J : Set (Fin (d+1))) (by simpa [supportHull,J,heq] using mem_supportHull b i hy) ha
      rw [hzcoord,hx0,hy0]; simp
    refine ⟨(basisHull_mem_iff b i _).mpr ?_,fun a ha => hzoutside a ha⟩
    intro a; by_cases ha : a∈J
    · rw [hzcoord]; exact (div_pos (mem_iInter.mp hrhoU ⟨a,ha⟩) (sub_pos.mpr hrho')).le
    · rw [hzoutside a ha]
  let F : ChildSimilarity d := ⟨rho,hrho,hrho',LinearIsometryEquiv.refl ℝ (E d),(1-rho) • z⟩
  have hFx : F.apply y=x := by
    change (1-rho) • z+rho • y=x
    have hn : 1-rho≠0 := sub_ne_zero.mpr (ne_of_gt hrho')
    dsimp [z]
    rw [AffineMap.lineMap_apply,vadd_eq_add,vsub_eq_sub,smul_add,smul_smul,mul_inv_cancel₀ hn,one_smul]
    module
  have hsub : F.apply '' V ⊆ basisUnion b := by
    rintro w ⟨v,hv,rfl⟩
    obtain ⟨j,hj⟩:=mem_iUnion.mp (interior_subset hv.1)
    have hgood : (b i) '' (J : Set (Fin (d+1))) ⊆ range (b j) := by
      by_contra hbad; exact hv.2 (mem_iUnion.mpr ⟨⟨j,hbad⟩,hj⟩)
    have hzj : z∈basisHull b j := convexHull_mono hgood hzface
    apply mem_iUnion.mpr ⟨j,?_⟩
    change (1-rho) • z+rho • v∈convexHull ℝ (range (b j))
    exact (convex_convexHull ℝ _) hzj hj (sub_nonneg.mpr hrho'.le) hrho.le (by ring)
  exact interior_maximal hsub (F.homeomorph.isOpenMap V hVopen) ⟨y,hyV,hFx⟩

include hcell in
/-- Every boundary point is in a full *whole* face contained in the
frontier, not merely a face whose vertices are boundary points. -/
theorem supportHull_subset_frontier (i : I) {x : E d}
    (hx : x∈basisHull b i) (hxf : x∈frontier (basisUnionOpen b : Set (E d))) :
    supportHull b i x ⊆ frontier (basisUnionOpen b : Set (E d)) := by
  have hF : frontier (basisUnionOpen b : Set (E d)) = basisUnion b \ interior (basisUnion b) := by
    rw [frontier,show (basisUnionOpen b : Set (E d))=interior (basisUnion b) from rfl,
      interior_interior,basisUnion_regular]
  rw [hF] at hxf ⊢
  intro y hy
  refine ⟨mem_iUnion.mpr ⟨i,supportHull_subset b i x hy⟩,?_⟩
  intro hyint
  -- Move a small positive distance towards x, retaining interior status
  -- and gaining exactly the positive barycentric support of x.
  have hc : Continuous (fun t : ℝ => AffineMap.lineMap y x t) := by
    simp only [AffineMap.lineMap_apply]; fun_prop
  have hU : IsOpen ((fun t : ℝ => AffineMap.lineMap y x t) ⁻¹' interior (basisUnion b)) := isOpen_interior.preimage hc
  have h0 : (0:ℝ)∈((fun t : ℝ => AffineMap.lineMap y x t) ⁻¹' interior (basisUnion b)) := by simpa using hyint
  obtain ⟨δ,hδ,hball⟩:=Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  let t : ℝ := min (δ / 2) (1 / 2)
  have ht : 0<t := by dsimp [t]; positivity
  have ht' : t<1 := by dsimp [t]; have := min_le_right (δ/2) (1/2:ℝ); linarith
  have htd : t<δ := by dsimp [t]; have := min_le_left (δ/2) (1/2:ℝ); linarith
  let w := AffineMap.lineMap y x t
  have hwint : w∈interior (basisUnion b) := hball (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos ht] using htd)
  have hyb := supportHull_subset b i x hy
  have hwcoord (a : Fin (d+1)) : (b i).coord a w=(1-t)*(b i).coord a y+t*(b i).coord a x := by
    rw [show w=AffineMap.lineMap y x t from rfl,AffineMap.apply_lineMap,AffineMap.lineMap_apply_ring]
  have hw : w∈basisHull b i := by
    apply (basisHull_mem_iff b i _).mpr; intro a; rw [hwcoord]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht'.le) ((basisHull_mem_iff b i _).mp hyb a))
      (mul_nonneg ht.le ((basisHull_mem_iff b i _).mp hx a))
  have hsame : positiveSupport b i x=positiveSupport b i w := by
    ext a; simp only [positiveSupport,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [hwcoord]
    constructor
    · intro hp; exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht'.le) ((basisHull_mem_iff b i _).mp hyb a)) (mul_pos ht hp)
    · intro hp
      by_contra hn
      have hnx : (b i).coord a x=0 := le_antisymm (le_of_not_gt hn) ((basisHull_mem_iff b i _).mp hx a)
      have hny : (b i).coord a y=0 := coord_eq_zero_on_vertex_face (b i) _ hy (by simp [positiveSupport,hn])
      rw [hnx,hny,mul_zero,mul_zero,add_zero] at hp; exact (lt_irrefl _ hp)
  exact hxf.2 (interior_of_same_positiveSupport b hcell i hx hw hsame hwint)

/-- Actual full mesh of the constructed regular-open union. -/
def basisUnionMesh : BoundaryFittedMesh (basisUnionOpen b) where
  complex := simplicialComplexFromBases b hcell
  finite_faces := simplicialComplexFromBases_finite_faces b hcell
  carrier_eq := (simplicialComplexFromBases_space b hcell).trans (basisUnion_regular b).symm
  interior_fit := by
    intro s
    obtain ⟨_,i,hi⟩ := (simplicialComplexFromBases_mem_faces b hcell s.val).mp s.property.1
    exact interior_mono ((convexHull_mono hi).trans (subset_iUnion (basisHull b) i))
  boundary_fit := by
    intro x hx
    have hxU : x∈basisUnion b := by
      have h := frontier_subset_closure hx
      rwa [show closure (basisUnionOpen b : Set (E d))=basisUnion b from basisUnion_regular b] at h
    obtain ⟨i,hi⟩:=mem_iUnion.mp hxU
    let s := (positiveSupport b i x).image (b i)
    have hcoe : (s : Set (E d))=(b i) '' (positiveSupport b i x : Set (Fin (d+1))) := by ext y; simp [s]
    refine ⟨s,(simplicialComplexFromBases_mem_faces b hcell s).mpr ⟨(positiveSupport_nonempty b i hi).image _,i,?_⟩,?_,?_⟩
    · rw [hcoe]; rintro _ ⟨j,hj,rfl⟩; exact mem_range_self j
    · rw [hcoe]; exact mem_supportHull b i hi
    · rw [hcoe]; exact supportHull_subset_frontier b hcell i hi hx
end RitzPk
