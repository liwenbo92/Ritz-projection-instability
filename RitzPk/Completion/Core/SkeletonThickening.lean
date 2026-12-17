import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.RoutingNeighborhoods
open Set Metric
open scoped Topology

/-- One radius is selected before any member of a finite collection. -/
theorem finite_positive_radius {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ s, 0 < r i) : ∃ δ > 0, ∀ i ∈ s, δ ≤ r i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert i s hi ih =>
      obtain ⟨δ,hδ,hbound⟩ := ih (fun j hj => hr j (Finset.mem_insert_of_mem hj))
      refine ⟨min (r i) δ,lt_min (hr i (Finset.mem_insert_self i s)) hδ,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hbound j hj)

theorem finite_common_cthickening {ι X : Type*} [Fintype ι] [MetricSpace X]
    (K : ι → Set X) (hcompact : ∀ i, IsCompact (K i))
    (hdisjoint : Pairwise (fun i j => Disjoint (K i) (K j))) :
    ∃ δ > 0, Pairwise (fun i j =>
      Disjoint (cthickening δ (K i)) (cthickening δ (K j))) := by
  classical
  have hpair (ij : ι × ι) : ∃ r > 0, ij.1 ≠ ij.2 →
      Disjoint (cthickening r (K ij.1)) (cthickening r (K ij.2)) := by
    by_cases h : ij.1=ij.2
    · exact ⟨1,by norm_num,fun hn => False.elim (hn h)⟩
    · obtain ⟨r,hr,hd⟩ := (hdisjoint h).exists_cthickenings
        (hcompact ij.1) (hcompact ij.2).isClosed
      exact ⟨r,hr,fun _ => hd⟩
  choose r hr hpair using hpair
  obtain ⟨δ,hδ,hbound⟩ := finite_positive_radius Finset.univ r (fun i _ => hr i)
  refine ⟨δ,hδ,?_⟩
  intro i j hij
  exact (hpair (i,j) hij).mono
    (cthickening_mono (hbound (i,j) (Finset.mem_univ _)) _)
    (cthickening_mono (hbound (i,j) (Finset.mem_univ _)) _)

theorem finite_common_containment {ι X : Type*} [Fintype ι] [MetricSpace X]
    (K : ι → Set X) (O : Set X) (hcompact : ∀ i, IsCompact (K i))
    (hopen : IsOpen O) (hsub : ∀ i, K i ⊆ O) :
    ∃ δ > 0, ∀ i, cthickening δ (K i) ⊆ O := by
  classical
  have h (i : ι) : ∃ r > 0, cthickening r (K i) ⊆ O :=
    (hcompact i).exists_cthickening_subset_open hopen (hsub i)
  choose r hr hsubr using h
  obtain ⟨δ,hδ,hbound⟩ := finite_positive_radius Finset.univ r (fun i _ => hr i)
  exact ⟨δ,hδ,fun i => (cthickening_mono (hbound i (Finset.mem_univ i)) _).trans (hsubr i)⟩

section Normed
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Connectedness of the actual tube follows from the product of the
carrier with the open norm ball and the continuous addition map. -/
theorem connected_thickening {K : Set V} (hK : IsConnected K) {δ : ℝ} (hδ : 0 < δ) :
    IsConnected (thickening δ K) := by
  have hball : IsConnected (ball (0:V) δ) :=
    ⟨⟨0,by simpa using hδ⟩,(convex_ball (0:V) δ).isPreconnected⟩
  have hsum := (hK.prod hball).image (fun z : V × V => z.1+z.2)
    (by fun_prop)
  have he : (fun z : V × V => z.1+z.2) '' (K ×ˢ ball (0:V) δ) = thickening δ K := by
    ext x
    constructor
    · rintro ⟨⟨y,z⟩,⟨hy,hz⟩,rfl⟩
      apply mem_thickening_iff.mpr
      refine ⟨y,hy,?_⟩
      simpa only [mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using hz
    · intro hx
      obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp hx
      refine ⟨(y,x-y),⟨hy,?_⟩,by simp⟩
      simpa only [mem_ball,dist_eq_norm,sub_zero] using hxy
  rw [← he]
  exact hsum

/-- A connected central open tube can attach arbitrarily many connected
entrances, with a genuine nonempty open overlap for every entrance. -/
theorem connected_attach {β : Type*} {T : Set V} (hT : IsConnected T)
    (P : β → Set V) (hP : ∀ b, IsConnected (P b))
    (hmeet : ∀ b, (T ∩ P b).Nonempty) : IsConnected (T ∪ ⋃ b, P b) := by
  let W : Option β → Set V := fun i => match i with
    | none => T
    | some b => T ∪ P b
  obtain ⟨x,hx⟩ := hT.1
  have hcommon : (⋂ i, W i).Nonempty := by
    refine ⟨x,?_⟩
    apply mem_iInter.mpr
    intro i
    cases i with
    | none => exact hx
    | some b => exact Or.inl hx
  have hconn (i : Option β) : IsPreconnected (W i) := by
    cases i with
    | none => exact hT.2
    | some b => exact (IsConnected.union (hmeet b) hT (hP b)).2
  have he : (⋃ i, W i)=T ∪ ⋃ b, P b := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      cases i with
      | none => exact Or.inl hi
      | some b =>
          rcases hi with ht|hp
          · exact Or.inl ht
          · exact Or.inr (mem_iUnion.mpr ⟨b,hp⟩)
    · rintro (ht|hp)
      · exact mem_iUnion.mpr ⟨none,ht⟩
      · obtain ⟨b,hb⟩ := mem_iUnion.mp hp
        exact mem_iUnion.mpr ⟨some b,Or.inr hb⟩
  refine ⟨⟨x,Or.inl hx⟩,?_⟩
  rw [← he]
  exact isPreconnected_iUnion hcommon hconn

/-- The tip is in the skeleton, but need only be in the closure of the
open entrance. Every positive-radius tube meets the open entrance. -/
theorem tube_meets_entrance {K P : Set V} {tip : V}
    (htip : tip ∈ K) (hclosure : tip ∈ closure P) {δ : ℝ} (hδ : 0 < δ) :
    (thickening δ K ∩ P).Nonempty := by
  exact mem_closure_iff.mp hclosure (thickening δ K) isOpen_thickening
    (self_subset_thickening hδ K htip)

def attach {β : Type*} (δ : ℝ) (K : Set V) (P : β → Set V) : Set V :=
  thickening δ K ∪ ⋃ b, P b

theorem attach_open {β : Type*} (δ : ℝ) (K : Set V) (P : β → Set V)
    (hP : ∀ b, IsOpen (P b)) : IsOpen (attach δ K P) :=
  isOpen_thickening.union (isOpen_iUnion hP)

theorem attach_connected {β : Type*} (δ : ℝ) (hδ : 0 < δ) (K : Set V)
    (hK : IsConnected K) (P : β → Set V) (hP : ∀ b, IsConnected (P b))
    (tip : β → V) (htip : ∀ b, tip b ∈ K) (hclosure : ∀ b, tip b ∈ closure (P b)) :
    IsConnected (attach δ K P) :=
  connected_attach (connected_thickening hK hδ) P hP
    (fun b => tube_meets_entrance (htip b) (hclosure b) hδ)

theorem attach_subset {β : Type*} {δ : ℝ} {K O : Set V} (P : β → Set V)
    (hK : cthickening δ K ⊆ O) (hP : ∀ b, P b ⊆ O) : attach δ K P ⊆ O := by
  rintro x (hx|hx)
  · exact hK (thickening_subset_cthickening δ K hx)
  · obtain ⟨b,hb⟩ := mem_iUnion.mp hx
    exact hP b hb

theorem closure_attach_subset {β : Type*} [Finite β]
    (δ : ℝ) (K : Set V) (P : β → Set V) :
    closure (attach δ K P) ⊆ cthickening δ K ∪ ⋃ b, closure (P b) := by
  apply closure_minimal
  · rintro x (hx|hx)
    · exact Or.inl (thickening_subset_cthickening δ K hx)
    · obtain ⟨b,hb⟩ := mem_iUnion.mp hx
      exact Or.inr (mem_iUnion.mpr ⟨b,subset_closure hb⟩)
  · exact isClosed_cthickening.union (isClosed_iUnion_of_finite (fun _ => isClosed_closure))

/-- Exact contacts with any closed true-boundary carrier. The tube's
closed thickening stays in the open frame and has no boundary contact. -/
theorem attach_contact {β : Type*} [Finite β] (δ : ℝ) (K : Set V)
    (P : β → Set V) (B : Set V) (hKB : Disjoint (cthickening δ K) B) :
    closure (attach δ K P) ∩ B = ⋃ b, closure (P b) ∩ B := by
  apply Set.Subset.antisymm
  · rintro x ⟨hx,hB⟩
    rcases closure_attach_subset δ K P hx with hK|hP
    · exact False.elim (Set.disjoint_left.mp hKB hK hB)
    · obtain ⟨b,hb⟩ := mem_iUnion.mp hP
      exact mem_iUnion.mpr ⟨b,hb,hB⟩
  · intro x hx
    obtain ⟨b,hb,hB⟩ := mem_iUnion.mp hx
    refine ⟨?_,hB⟩
    exact closure_mono (t := attach δ K P) (fun y hy => Or.inr (mem_iUnion.mpr ⟨b,hy⟩)) hb

end Normed

section Projection
variable {Z W : Type*} [NormedAddCommGroup Z] [NormedAddCommGroup W]

/-- Product projection is nonexpanding for the actual product norm. -/
theorem fst_cthickening_subset {δ : ℝ} (hδ : 0 ≤ δ) {K : Set (Z × W)}
    (hK : IsCompact K) :
    Prod.fst '' cthickening δ K ⊆ cthickening δ (Prod.fst '' K) := by
  rintro z ⟨x,hx,rfl⟩
  rw [hK.cthickening_eq_biUnion_closedBall hδ] at hx
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp hx
  apply mem_cthickening_of_dist_le x.1 y.1 δ (Prod.fst '' K) ⟨y,hy,rfl⟩
  exact (show dist x.1 y.1 ≤ dist x y by rw [Prod.dist_eq]; exact le_max_left _ _).trans hxy

end Projection

section Family
variable {ι β Z : Type*} [Fintype ι] [Fintype β]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- All closed entrance projections are kept when separating tubes.
Their true boundary bases are included; only skeletons are thickened. -/
def projectedHull (owner : β → ι) (K : ι → Set (Z × ℝ))
    (P : β → Set (Z × ℝ)) (a : ι) : Set Z :=
  Prod.fst '' K a ∪ ⋃ b : {b // owner b=a}, Prod.fst '' closure (P b.val)

def familyRegion (owner : β → ι) (δ : ℝ) (K : ι → Set (Z × ℝ))
    (P : β → Set (Z × ℝ)) (a : ι) : Set (Z × ℝ) :=
  attach δ (K a) (fun b : {b // owner b=a} => P b.val)

theorem projectedHull_compact (owner : β → ι) (K : ι → Set (Z × ℝ))
    (P : β → Set (Z × ℝ)) (hK : ∀ a, IsCompact (K a))
    (hP : ∀ b, IsCompact (closure (P b))) (a : ι) :
    IsCompact (projectedHull owner K P a) := by
  exact ((hK a).image continuous_fst).union
    (isCompact_iUnion (fun b : {b // owner b=a} => (hP b.val).image continuous_fst))

theorem projected_familyRegion_closure_subset (owner : β → ι)
    {δ : ℝ} (hδ : 0 ≤ δ) (K : ι → Set (Z × ℝ))
    (P : β → Set (Z × ℝ)) (hK : ∀ a, IsCompact (K a)) (a : ι) :
    Prod.fst '' closure (familyRegion owner δ K P a) ⊆
      cthickening δ (projectedHull owner K P a) := by
  rintro z ⟨x,hx,rfl⟩
  rcases closure_attach_subset δ (K a) (fun b : {b // owner b=a} => P b.val) hx with hT|hP
  · apply cthickening_subset_of_subset δ (show Prod.fst '' K a ⊆ projectedHull owner K P a from subset_union_left)
    exact fst_cthickening_subset hδ (hK a) ⟨x,hT,rfl⟩
  · obtain ⟨b,hb⟩ := mem_iUnion.mp hP
    apply self_subset_cthickening (projectedHull owner K P a)
    exact Or.inr (mem_iUnion.mpr ⟨b,⟨x,hb,rfl⟩⟩)

/-- One strictly positive radius satisfies every frame/slab containment
and every pairwise CLOSED projection separation simultaneously. No
separate incompatible choice of tube widths is made for different arcs. -/
theorem exists_common_family_radius (owner : β → ι)
    (K : ι → Set (Z × ℝ)) (P : β → Set (Z × ℝ)) (O : Set (Z × ℝ))
    (hK : ∀ a, IsCompact (K a)) (hP : ∀ b, IsCompact (closure (P b)))
    (hO : IsOpen O) (hKO : ∀ a, K a ⊆ O)
    (hseparate : Pairwise (fun a b =>
      Disjoint (projectedHull owner K P a) (projectedHull owner K P b))) :
    ∃ δ > 0, (∀ a, cthickening δ (K a) ⊆ O) ∧
      Pairwise (fun a b => Disjoint
        (Prod.fst '' closure (familyRegion owner δ K P a))
        (Prod.fst '' closure (familyRegion owner δ K P b))) := by
  obtain ⟨r,hr,hsep⟩ := finite_common_cthickening (projectedHull owner K P)
    (projectedHull_compact owner K P hK hP) hseparate
  obtain ⟨s,hs,hsub⟩ := finite_common_containment K O hK hO hKO
  let δ := min r s
  have hδ : 0 < δ := lt_min hr hs
  refine ⟨δ,hδ,fun a => (cthickening_mono (min_le_right r s) (K a)).trans (hsub a),?_⟩
  intro a b hab
  apply (hsep hab).mono
  · exact (projected_familyRegion_closure_subset owner hδ.le K P hK a).trans
      (cthickening_mono (min_le_left r s) _)
  · exact (projected_familyRegion_closure_subset owner hδ.le K P hK b).trans
      (cthickening_mono (min_le_left r s) _)

/-- Every constructed region uses the same selected radius. -/
theorem familyRegion_open (owner : β → ι) (δ : ℝ)
    (K : ι → Set (Z × ℝ)) (P : β → Set (Z × ℝ))
    (hP : ∀ b, IsOpen (P b)) (a : ι) :
    IsOpen (familyRegion owner δ K P a) :=
  attach_open δ (K a) _ (fun b => hP b.val)

theorem familyRegion_connected (owner : β → ι) {δ : ℝ} (hδ : 0 < δ)
    (K : ι → Set (Z × ℝ)) (P : β → Set (Z × ℝ))
    (hK : ∀ a, IsConnected (K a)) (hP : ∀ b, IsConnected (P b))
    (tip : β → Z × ℝ) (htip : ∀ b, tip b ∈ K (owner b))
    (hclosure : ∀ b, tip b ∈ closure (P b)) (a : ι) :
    IsConnected (familyRegion owner δ K P a) := by
  refine attach_connected δ hδ (K a) (hK a)
    (fun b : {b // owner b = a} => P b.val) (fun b => hP b.val) (fun b => tip b.val) ?_ ?_
  · intro b
    simpa only [b.property] using htip b.val
  · exact fun b => hclosure b.val

theorem familyRegion_subset (owner : β → ι) {δ : ℝ}
    (K : ι → Set (Z × ℝ)) (P : β → Set (Z × ℝ)) (O : Set (Z × ℝ))
    (hK : ∀ a, cthickening δ (K a) ⊆ O) (hP : ∀ b, P b ⊆ O) (a : ι) :
    familyRegion owner δ K P a ⊆ O :=
  attach_subset _ (hK a) (fun b => hP b.val)

theorem familyRegion_closure_subset (owner : β → ι) {δ : ℝ}
    (K : ι → Set (Z × ℝ)) (P : β → Set (Z × ℝ)) (S : Set (Z × ℝ))
    (hK : ∀ a, cthickening δ (K a) ⊆ S)
    (hP : ∀ b, closure (P b) ⊆ S) (a : ι) :
    closure (familyRegion owner δ K P a) ⊆ S := by
  intro x hx
  rcases closure_attach_subset δ (K a) (fun b : {b // owner b=a} => P b.val) hx with hT|hP'
  · exact hK a hT
  · obtain ⟨b,hb⟩ := mem_iUnion.mp hP'
    exact hP b.val hb

theorem familyRegion_contact (owner : β → ι) (δ : ℝ)
    (K : ι → Set (Z × ℝ)) (P : β → Set (Z × ℝ)) (B : Set (Z × ℝ))
    (hK : ∀ a, Disjoint (cthickening δ (K a)) B) (a : ι) :
    closure (familyRegion owner δ K P a) ∩ B =
      ⋃ b : {b // owner b=a}, closure (P b.val) ∩ B :=
  attach_contact δ (K a) _ B (hK a)

theorem exists_separated_attached_regions {γ : Type*}
    (owner : β → ι) (K : ι → Set (Z × ℝ)) (P : β → Set (Z × ℝ))
    (frame slab : Set (Z × ℝ)) (boundary : γ → Set (Z × ℝ))
    (hframe : IsOpen frame) (hslab : IsOpen slab)
    (hKcompact : ∀ a, IsCompact (K a)) (hKconnected : ∀ a, IsConnected (K a))
    (hKinside : ∀ a, K a ⊆ frame ∩ slab)
    (hPopen : ∀ b, IsOpen (P b)) (hPconnected : ∀ b, IsConnected (P b))
    (hPcompact : ∀ b, IsCompact (closure (P b)))
    (hPinside : ∀ b, P b ⊆ frame) (hPslab : ∀ b, closure (P b) ⊆ slab)
    (tip : β → Z × ℝ) (htip : ∀ b, tip b ∈ K (owner b))
    (hclosure : ∀ b, tip b ∈ closure (P b))
    (hseparate : Pairwise (fun a b =>
      Disjoint (projectedHull owner K P a) (projectedHull owner K P b)))
    (hboundary : ∀ j, Disjoint frame (boundary j)) :
    ∃ δ > 0,
      (∀ a, IsOpen (familyRegion owner δ K P a)) ∧
      (∀ a, IsConnected (familyRegion owner δ K P a)) ∧
      (∀ a, familyRegion owner δ K P a ⊆ frame) ∧
      (∀ a, closure (familyRegion owner δ K P a) ⊆ slab) ∧
      Pairwise (fun a b => Disjoint
        (Prod.fst '' closure (familyRegion owner δ K P a))
        (Prod.fst '' closure (familyRegion owner δ K P b))) ∧
      (∀ a j, closure (familyRegion owner δ K P a) ∩ boundary j =
        ⋃ b : {b // owner b=a}, closure (P b.val) ∩ boundary j) := by
  obtain ⟨δ,hδ,hinside,hsep⟩ := exists_common_family_radius owner K P
    (frame ∩ slab) hKcompact hPcompact (hframe.inter hslab) hKinside hseparate
  have hKframe (a : ι) : cthickening δ (K a) ⊆ frame :=
    (hinside a).trans inter_subset_left
  have hKslab (a : ι) : cthickening δ (K a) ⊆ slab :=
    (hinside a).trans inter_subset_right
  refine ⟨δ,hδ,familyRegion_open owner δ K P hPopen,
    familyRegion_connected owner hδ K P hKconnected hPconnected tip htip hclosure,
    familyRegion_subset owner K P frame hKframe hPinside,
    familyRegion_closure_subset owner K P slab hKslab hPslab,hsep,?_⟩
  intro a j
  exact familyRegion_contact owner δ K P (boundary j)
    (fun a => (hboundary j).mono_left (hKframe a)) a

end Family

section Transport
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The same ambient homeomorphism transports both region closure and
boundary; no measure-preservation or metric-isometry assumption is used. -/
theorem homeomorph_closure_contact (e : X ≃ₜ Y) (U B : Set X) :
    closure (e '' U) ∩ e '' B = e '' (closure U ∩ B) := by
  rw [← e.image_closure]
  apply Set.Subset.antisymm
  · rintro y ⟨⟨x,hx,hxy⟩,⟨z,hz,hzy⟩⟩
    have hz_eq : z=x := e.injective (hzy.trans hxy.symm)
    exact ⟨x,⟨hx,by simpa only [hz_eq] using hz⟩,hxy⟩
  · rintro y ⟨x,⟨hx,hB⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,⟨x,hB,rfl⟩⟩

end Transport
end RitzPk.Completion.RoutingNeighborhoods
