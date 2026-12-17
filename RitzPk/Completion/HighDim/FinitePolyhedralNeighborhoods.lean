import RitzPk.Completion.Core.SkeletonThickening
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Pseudo.Pi

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.PolyhedralNeighborhoods
open Set Metric
open RitzPk.Completion.RoutingNeighborhoods
open scoped Topology

section Corners
variable {ι : Type*} [Fintype ι]

/-- Every endpoint choice is retained, including repeated vertices when
a coordinate interval degenerates. -/
def boxCorners (lo hi : ι → ℝ) : Finset (ι → ℝ) := by
  classical
  exact Finset.univ.image (fun s : ι → Bool => fun j => if s j then hi j else lo j)

theorem coe_boxCorners (lo hi : ι → ℝ) :
    (boxCorners lo hi : Set (ι → ℝ)) = Set.univ.pi (fun j => {lo j,hi j}) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hx
    intro j _
    cases hs : s j <;> simp [hs]
  · intro hx
    let s : ι → Bool := fun j => decide (x j=hi j)
    apply Finset.mem_image.mpr
    refine ⟨s,Finset.mem_univ _,?_⟩
    funext j
    have hj : x j=lo j ∨ x j=hi j := by simpa using hx j (mem_univ j)
    by_cases he : x j=hi j
    · simp [s,he]
    · simp only [s, decide_eq_true_eq, if_neg he]
      exact (hj.resolve_right he).symm

theorem convexHull_boxCorners (lo hi : ι → ℝ) (hwidth : ∀ j, lo j ≤ hi j) :
    convexHull ℝ (boxCorners lo hi : Set (ι → ℝ)) =
      Set.univ.pi (fun j => Icc (lo j) (hi j)) := by
  rw [coe_boxCorners,convexHull_pi]
  apply congrArg (Set.pi Set.univ)
  funext j
  rw [convexHull_pair,segment_eq_Icc (hwidth j)]

def productBoxCorners (lo hi : ι → ℝ) (a b : ℝ) : Finset ((ι → ℝ) × ℝ) := by
  classical
  exact (boxCorners lo hi).product {a,b}

theorem convexHull_productBoxCorners (lo hi : ι → ℝ) (a b : ℝ)
    (hwidth : ∀ j, lo j ≤ hi j) (hab : a ≤ b) :
    convexHull ℝ (productBoxCorners lo hi a b : Set ((ι → ℝ) × ℝ)) =
      (Set.univ.pi (fun j => Icc (lo j) (hi j))) ×ˢ Icc a b := by
  classical
  have he : (productBoxCorners lo hi a b : Set ((ι → ℝ) × ℝ)) =
      (boxCorners lo hi : Set (ι → ℝ)) ×ˢ {a,b} := by
    ext x
    simp [productBoxCorners]
  rw [he,convexHull_prod,convexHull_boxCorners lo hi hwidth,
    convexHull_pair,segment_eq_Icc hab]

private theorem real_closedBall_eq_interval (c r : ℝ) :
    closedBall c r=Icc (c-r) (c+r) := by
  ext x
  simp only [mem_closedBall,Real.dist_eq,abs_le,mem_Icc]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

/-- The cubes below really are finite vertex hulls in the actual product
norm; no Euclidean-ball/polytope identification is used. -/
theorem closedBall_finite_vertex_hull (c : (ι → ℝ) × ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ V : Finset ((ι → ℝ) × ℝ), convexHull ℝ (V : Set ((ι → ℝ) × ℝ))=
      closedBall c r := by
  refine ⟨productBoxCorners (fun j => c.1 j-r) (fun j => c.1 j+r)
    (c.2-r) (c.2+r),?_⟩
  rw [convexHull_productBoxCorners _ _ _ _ (fun _ => by linarith) (by linarith)]
  have hpi : closedBall c.1 r=
      Set.univ.pi (fun j => Icc (c.1 j-r) (c.1 j+r)) := by
    rw [closedBall_pi c.1 hr]
    apply congrArg (Set.pi Set.univ)
    funext j
    exact real_closedBall_eq_interval (c.1 j) r
  rw [← hpi,← real_closedBall_eq_interval c.2 r,closedBall_prod_same]

end Corners

section FiniteCover
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def openCubes (S : Finset V) (r : ℝ) : Set V := ⋃ c : S, ball (c : V) r
def closedCubes (S : Finset V) (r : ℝ) : Set V := ⋃ c : S, closedBall (c : V) r

theorem openCubes_open (S : Finset V) (r : ℝ) : IsOpen (openCubes S r) :=
  isOpen_iUnion (fun _ => isOpen_ball)

theorem closedCubes_closed (S : Finset V) (r : ℝ) : IsClosed (closedCubes S r) :=
  isClosed_iUnion_of_finite (fun _ => isClosed_closedBall)

theorem closedCubes_compact [ProperSpace V] (S : Finset V) (r : ℝ) :
    IsCompact (closedCubes S r) :=
  isCompact_iUnion (fun _ => isCompact_closedBall _ _)

theorem closure_openCubes (S : Finset V) {r : ℝ} (hr : 0 < r) :
    closure (openCubes S r)=closedCubes S r := by
  simp only [openCubes,closedCubes,closure_iUnion_of_finite,closure_ball _ (ne_of_gt hr)]

theorem openCubes_subset_closedCubes (S : Finset V) (r : ℝ) :
    openCubes S r ⊆ closedCubes S r := by
  intro x hx
  obtain ⟨c,hc⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨c,ball_subset_closedBall hc⟩

theorem closedCubes_subset_cthickening {S : Finset V} {K : Set V}
    (hcentres : ∀ c ∈ S, c ∈ K) (r : ℝ) :
    closedCubes S r ⊆ cthickening r K := by
  intro x hx
  obtain ⟨c,hc⟩ := mem_iUnion.mp hx
  exact mem_cthickening_of_dist_le x (c : V) r K (hcentres c c.property) hc

/-- Compactness chooses finite data only. The centres are literal
skeleton points, which is what makes the later connectedness proof work. -/
theorem exists_finite_cube_cover {K : Set V} (hK : IsCompact K)
    {r : ℝ} (hr : 0 < r) :
    ∃ S : Finset V, (∀ c ∈ S, c ∈ K) ∧ K ⊆ openCubes S r := by
  classical
  obtain ⟨T,hT⟩ := hK.elim_finite_subcover
    (fun c : K => ball (c : V) r) (fun _ => isOpen_ball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x,hx⟩,by simpa using hr⟩)
  let S : Finset V := T.image Subtype.val
  refine ⟨S,?_,?_⟩
  · intro c hc
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hc
    exact z.property
  · intro x hx
    obtain ⟨c,hc,hxc⟩ := mem_iUnion₂.mp (hT hx)
    have hcS : (c : V) ∈ S := Finset.mem_image.mpr ⟨c,hc,rfl⟩
    exact mem_iUnion.mpr ⟨⟨c,hcS⟩,hxc⟩

theorem openCubes_connected {K : Set V} (hK : IsConnected K)
    (S : Finset V) {r : ℝ} (hr : 0 < r)
    (hcentres : ∀ c ∈ S, c ∈ K) (hcover : K ⊆ openCubes S r) :
    IsConnected (openCubes S r) := by
  have hconn (c : S) : IsConnected (ball (c : V) r) :=
    ⟨⟨c,by simpa using hr⟩,(convex_ball (c : V) r).isPreconnected⟩
  have hmeet (c : S) : (K ∩ ball (c : V) r).Nonempty :=
    ⟨c,hcentres c c.property,by simpa using hr⟩
  have h := connected_attach hK (fun c : S => ball (c : V) r) hconn hmeet
  have he : K ∪ ⋃ c : S, ball (c : V) r=openCubes S r :=
    union_eq_right.mpr hcover
  rwa [he] at h

end FiniteCover

section Attached
variable {V β : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Finite β]

/-- The underlying open set is kept separately so its connectedness
and closure can both be proved before regularization. -/
def rawRegion (S : Finset V) (r : ℝ) (P : β → Set V) : Set V :=
  openCubes S r ∪ ⋃ b, P b

def closedCarrier (S : Finset V) (r : ℝ) (P : β → Set V) : Set V :=
  closedCubes S r ∪ ⋃ b, closure (P b)

def regularRegion (S : Finset V) (r : ℝ) (P : β → Set V) : Set V :=
  interior (closedCarrier S r P)

theorem closedCarrier_closed (S : Finset V) (r : ℝ) (P : β → Set V) :
    IsClosed (closedCarrier S r P) :=
  (closedCubes_closed S r).union (isClosed_iUnion_of_finite fun _ => isClosed_closure)

theorem closedCarrier_compact [ProperSpace V] (S : Finset V) (r : ℝ)
    (P : β → Set V) (hP : ∀ b, IsCompact (closure (P b))) :
    IsCompact (closedCarrier S r P) :=
  (closedCubes_compact S r).union (isCompact_iUnion hP)

theorem closure_rawRegion (S : Finset V) {r : ℝ} (hr : 0 < r) (P : β → Set V) :
    closure (rawRegion S r P)=closedCarrier S r P := by
  simp only [rawRegion,closedCarrier,closure_union,closure_iUnion_of_finite,closure_openCubes S hr]

theorem rawRegion_open (S : Finset V) (r : ℝ) (P : β → Set V)
    (hP : ∀ b, IsOpen (P b)) : IsOpen (rawRegion S r P) :=
  (openCubes_open S r).union (isOpen_iUnion hP)

theorem rawRegion_subset_regularRegion (S : Finset V) {r : ℝ} (hr : 0 < r)
    (P : β → Set V) (hP : ∀ b, IsOpen (P b)) :
    rawRegion S r P ⊆ regularRegion S r P := by
  apply interior_maximal ?_ (rawRegion_open S r P hP)
  rw [← closure_rawRegion S hr P]
  exact subset_closure

/-- Equality, rather than only one containment, retains all complete
entrance bases and all regular-closed finite cells. -/
theorem closure_regularRegion (S : Finset V) {r : ℝ} (hr : 0 < r)
    (P : β → Set V) (hP : ∀ b, IsOpen (P b)) :
    closure (regularRegion S r P)=closedCarrier S r P := by
  apply Subset.antisymm
  · exact closure_minimal interior_subset (closedCarrier_closed S r P)
  · rw [← closure_rawRegion S hr P]
    exact closure_mono (rawRegion_subset_regularRegion S hr P hP)

theorem regularRegion_regularOpen (S : Finset V) {r : ℝ} (hr : 0 < r)
    (P : β → Set V) (hP : ∀ b, IsOpen (P b)) :
    interior (closure (regularRegion S r P))=regularRegion S r P := by
  rw [closure_regularRegion S hr P hP]
  rfl

theorem regularRegion_connected {K : Set V} (hK : IsConnected K)
    (S : Finset V) {r : ℝ} (hr : 0 < r)
    (hcentres : ∀ c ∈ S, c ∈ K) (hcover : K ⊆ openCubes S r)
    (P : β → Set V) (hPopen : ∀ b, IsOpen (P b))
    (hPconn : ∀ b, IsConnected (P b)) (tip : β → V)
    (htip : ∀ b, tip b ∈ K) (hclosure : ∀ b, tip b ∈ closure (P b)) :
    IsConnected (regularRegion S r P) := by
  have hmeet (b : β) : (openCubes S r ∩ P b).Nonempty :=
    mem_closure_iff.mp (hclosure b) (openCubes S r) (openCubes_open S r) (hcover (htip b))
  have hconn : IsConnected (rawRegion S r P) :=
    connected_attach (openCubes_connected hK S hr hcentres hcover) P hPconn hmeet
  apply hconn.subset_closure (rawRegion_subset_regularRegion S hr P hPopen)
  rw [closure_rawRegion S hr P]
  exact interior_subset

theorem closedCarrier_subset {S : Finset V} {K O : Set V} {r : ℝ}
    (hcentres : ∀ c ∈ S, c ∈ K) (P : β → Set V)
    (hK : cthickening r K ⊆ O) (hP : ∀ b, closure (P b) ⊆ O) :
    closedCarrier S r P ⊆ O := by
  rintro x (hx|hx)
  · exact hK (closedCubes_subset_cthickening hcentres r hx)
  · obtain ⟨b,hb⟩ := mem_iUnion.mp hx
    exact hP b hb

/-- Regular openness is used only for the actual ambient frame in the
packet application; it is not supplied as a substitute for meshing. -/
theorem regularRegion_subset_frame {S : Finset V} {K O : Set V} {r : ℝ}
    (hcentres : ∀ c ∈ S, c ∈ K) (P : β → Set V)
    (hK : cthickening r K ⊆ O) (hP : ∀ b, P b ⊆ O)
    (hregular : interior (closure O)=O) : regularRegion S r P ⊆ O := by
  have hc : closedCarrier S r P ⊆ closure O :=
    closedCarrier_subset hcentres P (hK.trans subset_closure)
      (fun b => closure_mono (hP b))
  exact (interior_mono hc).trans (by rw [hregular])

/-- Closed cubes create no new true-boundary contact. Every contact is
exactly a contact of a complete entrance closure. -/
theorem regularRegion_contact {S : Finset V} {K : Set V} {r : ℝ} (hr : 0 < r)
    (hcentres : ∀ c ∈ S, c ∈ K) (P : β → Set V)
    (hP : ∀ b, IsOpen (P b)) (B : Set V)
    (hKB : Disjoint (cthickening r K) B) :
    closure (regularRegion S r P) ∩ B=⋃ b, closure (P b) ∩ B := by
  rw [closure_regularRegion S hr P hP]
  ext x
  constructor
  · rintro ⟨hx,hB⟩
    rcases hx with hcube|hp
    · exact False.elim (Set.disjoint_left.mp hKB
        (closedCubes_subset_cthickening hcentres r hcube) hB)
    · obtain ⟨b,hb⟩ := mem_iUnion.mp hp
      exact mem_iUnion.mpr ⟨b,hb,hB⟩
  · intro hx
    obtain ⟨b,hb,hB⟩ := mem_iUnion.mp hx
    exact ⟨Or.inr (mem_iUnion.mpr ⟨b,hb⟩),hB⟩

end Attached

section FiniteCarrier
variable {ι β : Type*} [Fintype ι] [Finite β]

/-- A finite list of finite vertex hulls for the actual closed carrier.
The input concerns only the explicit entrance closures, not the output
network or an assumed compatible mesh. -/
theorem closedCarrier_finite_vertex_cover (S : Finset ((ι → ℝ) × ℝ))
    {r : ℝ} (hr : 0 ≤ r) (P : β → Set ((ι → ℝ) × ℝ))
    (hpoly : ∀ b, ∃ V : Finset ((ι → ℝ) × ℝ), convexHull ℝ (V : Set _)=closure (P b)) :
    ∃ C : Finset (Finset ((ι → ℝ) × ℝ)),
      closedCarrier S r P=⋃ V ∈ C, convexHull ℝ (V : Set _) := by
  classical
  letI : Fintype β := Fintype.ofFinite β
  choose A hA using fun c : S => closedBall_finite_vertex_hull (c : (ι → ℝ) × ℝ) hr
  choose B hB using hpoly
  refine ⟨Finset.univ.image A ∪ Finset.univ.image B,?_⟩
  ext x
  constructor
  · rintro (hx|hx)
    · obtain ⟨c,hc⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨A c,Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩),by rwa [hA c]⟩
    · obtain ⟨b,hb⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨B b,Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩),by rwa [hB b]⟩
  · intro hx
    obtain ⟨V,hV,hx⟩ := mem_iUnion₂.mp hx
    rcases Finset.mem_union.mp hV with hV|hV
    · obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hV
      exact Or.inl (mem_iUnion.mpr ⟨c,by rwa [← hA c]⟩)
    · obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hV
      exact Or.inr (mem_iUnion.mpr ⟨b,by rwa [← hB b]⟩)

end FiniteCarrier

end RitzPk.Completion.PolyhedralNeighborhoods
