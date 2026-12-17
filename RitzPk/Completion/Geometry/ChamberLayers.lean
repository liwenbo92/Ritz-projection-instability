import RitzPk.Completion.Geometry.TransitionRank
import RitzPk.Completion.Geometry.TransitionShape

/-!
# Two-clock strips adapted to the ordered simplex

The local filling will replace the ordered fine grid on one whole parent.
Use all the walls of the identity chamber, including the diagonal ones.
Outside the chamber every box is refined to the terminal scale. The
exterior will be discarded only after triangulating the layers.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.Chamber
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar Set Filter
open Transition (Point Cell Addr Mesh Order scale scale_pos scale_succ box box_subset
  box_cover parent_child cell cell_subset basis standard count_pos)
open scoped Classical Topology

variable {d k l a b : ℕ}

def base (d : ℕ) : Cell d := orderedUnitSimplex (Equiv.refl (Fin d))
def fine (d b : ℕ) : Mesh d := orderedGridReferenceComplex (2^b) (count_pos b)

theorem base_hull (d : ℕ) :
    base d = convexHull ℝ (range (chainBasis (Equiv.refl (Fin d)))) :=
  (convexHull_chainBasis_eq_orderedUnitSimplex _).symm

theorem base_convex (d : ℕ) : Convex ℝ (base d) := by
  rw [base_hull]
  exact convex_convexHull ℝ _

theorem base_closed (d : ℕ) : IsClosed (base d) := by
  rw [base_hull]
  exact ((finite_range _).isCompact_convexHull ℝ).isClosed

/-- A face of the cube grid whose vertices belong to the ordered
simplex is a face of the ordered grid. Use its centroid to avoid
assuming that all vertices have the same admissible ambient parent. -/
theorem fine_eq (d b : ℕ) :
    fine d b = restrictComplex (standard d b) (base d) := by
  have hspace : (fine d b).space = base d := orderedGridReferenceComplex_space _ _
  have hle : fine d b ≤ standard d b := by
    intro s hs
    obtain ⟨hne,v,σ,_,ht⟩ := (orderedGridReferenceComplex_mem_faces _ (count_pos b) s).mp hs
    exact (Transition.standard_mem s).mpr ⟨hne,v,σ,ht⟩
  ext s
  constructor
  · intro hs
    exact ⟨hle hs,((fine d b).subset_space hs).trans hspace.subset⟩
  · rintro ⟨hs,hsub⟩
    have hne := (standard d b).nonempty_of_mem_faces hs
    have hcs : s.centroid ℝ id ∈ (fine d b).space := by
      rw [hspace]
      exact convexHull_min hsub (base_convex d) (s.centroid_mem_convexHull hne)
    obtain ⟨t,ht,hct⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hcs
    have hst := face_centroid_mem_other_face_implies_subset (standard d b) hs (hle ht) hct
    exact (fine d b).down_closed ht hst hne

def Clear (k : ℕ) (c : ℝ) (x : Point d) : Prop :=
  (∀ i, c ≤ scale k*x i ∧ scale k*x i + c ≤ scale k) ∧
  ∀ i j : Fin d, i < j → scale k*x j + c ≤ scale k*x i

def Deep (v : Addr d k) (c : ℝ) : Prop := ∀ x ∈ box v, Clear k c x

variable {v : Addr d k} {x : Point d}

theorem Clear.mono {c e : ℝ} (h : Clear k c x) (he : e ≤ c) : Clear k e x := by
  constructor
  · intro i
    exact ⟨he.trans (h.1 i).1, by linarith only [he,(h.1 i).2]⟩
  · intro i j hij
    linarith only [he,h.2 i j hij]

theorem Clear.twice {c : ℝ} (h : Clear k c x) : Clear (k+1) (2*c) x := by
  constructor
  · intro i
    rw [scale_succ]
    constructor <;> linarith only [(h.1 i).1,(h.1 i).2]
  · intro i j hij
    rw [scale_succ]
    linarith only [h.2 i j hij]

theorem Clear.finer (h : Clear k 8 x) (hl : k ≤ l) : Clear l 8 x := by
  induction l, hl using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih.twice.mono (by norm_num)

/-- Across a closed box an individual wall coordinate varies by one.
A diagonal difference can vary by two. -/
theorem Clear.neighbor (h : Clear k 8 x) (hx : x ∈ box v) : Deep v 4 := by
  intro y hy
  constructor
  · intro i
    constructor <;> linarith only [(hx i).1,(hx i).2,(hy i).1,(hy i).2,(h.1 i).1,(h.1 i).2]
  · intro i j hij
    linarith only [(hx i).2,(hy i).1,(hx j).1,(hy j).2,h.2 i j hij]

theorem Clear.inside (h : Clear k 4 x) : x ∈ interior (base d) := by
  have hp := scale_pos k
  have ends : ∀ᶠ y : Point d in 𝓝 x, ∀ i, 0 < y i ∧ y i < 1 := by
    apply Filter.eventually_all.mpr
    intro i
    have hpos : 0 < x i := (mul_lt_mul_iff_right₀ hp).mp (by linarith only [(h.1 i).1])
    have hlt : x i < 1 := (mul_lt_mul_iff_right₀ hp).mp (by linarith only [(h.1 i).2])
    exact ((continuous_apply i).continuousAt.eventually (lt_mem_nhds hpos)).and
      ((continuous_apply i).continuousAt.eventually (gt_mem_nhds hlt))
  have pairs : ∀ᶠ y : Point d in 𝓝 x, ∀ i j : Fin d, i < j → y j < y i := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases hij : i < j
    · have hlt : x j < x i :=
        (mul_lt_mul_iff_right₀ hp).mp (by linarith only [h.2 i j hij])
      have ho : IsOpen {y : Point d | y j < y i} :=
        isOpen_lt (continuous_apply j) (continuous_apply i)
      have he : ∀ᶠ y : Point d in 𝓝 x, y j < y i := ho.mem_nhds hlt
      exact he.mono fun _ hy _ => hy
    · exact Eventually.of_forall fun _ ht => (hij ht).elim
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [ends,pairs] with y he hp'
  refine ⟨fun i => ⟨(he i).1.le,(he i).2.le⟩,?_⟩
  intro i j hij
  change y j ≤ y i
  rcases lt_or_eq_of_le hij with h' | rfl
  · exact (hp' i j h').le
  · exact le_rfl

theorem contained_child (hx : x ∈ box v) :
    ∃ w : Addr d (k+1), x ∈ box w ∧ box w ⊆ box v := by
  obtain ⟨w,hw,h⟩ := parent_child hx
  refine ⟨w,hw,?_⟩
  intro y hy i
  have h1 : 2*(v i : ℝ) ≤ w i := by exact_mod_cast (h i).1
  have h2 : (w i : ℝ) ≤ 2*(v i : ℝ)+1 := by exact_mod_cast (h i).2
  have h3 := hy i
  rw [scale_succ] at h3
  constructor <;> linarith only [h1,h2,h3.1,h3.2]

/-- Explicit parent criterion is necessary near a diagonal. The lower
corner distance alone does not determine whether the parent split. -/
structure Leaf (a b : ℕ) (v : Addr d k) : Prop where
  lo : a ≤ k
  hi : k ≤ b
  stop : k = b ∨ Deep v 4
  born : k = a ∨ ∃ n, k = n+1 ∧ ∃ u : Addr d n, ¬ Deep u 4 ∧ box v ⊆ box u

theorem leaf_after (n : ℕ) {w : Addr d k} (hx : x ∈ box w)
    (ha : a ≤ k) (hb : k+n = b)
    (hw : k = a ∨ ∃ l, k = l+1 ∧ ∃ u : Addr d l, ¬ Deep u 4 ∧ box w ⊆ box u) :
    ∃ l, ∃ z : Addr d l, Leaf a b z ∧ x ∈ box z := by
  induction n generalizing k with
  | zero => exact ⟨k,w,⟨ha,by omega,Or.inl (by omega),hw⟩,hx⟩
  | succ n ih =>
    by_cases h : Deep w 4
    · exact ⟨k,w,⟨ha,by omega,Or.inr h,hw⟩,hx⟩
    obtain ⟨z,hz,hsub⟩ := contained_child hx
    exact ih (k := k+1) (w := z) hz (by omega) (by omega) (Or.inr ⟨k,rfl,w,h,hsub⟩)

theorem cover (hab : a ≤ b) (hx : x ∈ unitCube d) :
    ∃ k, ∃ v : Addr d k, Leaf a b v ∧ x ∈ box v := by
  obtain ⟨v,hv⟩ := box_cover a hx
  exact leaf_after (b-a) hv le_rfl (Nat.add_sub_of_le hab) (Or.inl rfl)

theorem Leaf.stop_before (hv : Leaf a b v) (h : k < b) : Deep v 4 :=
  hv.stop.resolve_left h.ne

theorem balance_le {w : Addr d l} (hv : Leaf a b v) (hw : Leaf a b w)
    (hx : x ∈ box v) (hy : x ∈ box w) : l ≤ k+1 := by
  by_contra! hl
  have ha := hv.lo
  have hb := hw.hi
  have hc : Clear (k+1) 8 x := by
    have ht := hv.stop_before (by omega) x hx
    exact ht.twice.mono (by norm_num)
  obtain ⟨n,hn,u,hu,hsub⟩ := hw.born.resolve_left (by omega)
  exact hu ((hc.finer (show k+1 ≤ n by omega)).neighbor (hsub hy))

theorem shallow_parent {w : Addr d (k+1)} (hw : Leaf a b w) (ha : a ≤ k) :
    ∃ u : Addr d k, ¬ Deep u 4 ∧ box w ⊆ box u := by
  obtain ⟨n,hn,u,hu,hsub⟩ := hw.born.resolve_left (by omega)
  have hnk : n = k := by omega
  subst n
  exact ⟨u,hu,hsub⟩

theorem deep_child (hv : Deep v 4) (hx : x ∈ box v) :
    ∃ w : Addr d (k+1), Deep w 8 ∧ x ∈ box w := by
  obtain ⟨w,hw,hsub⟩ := contained_child hx
  exact ⟨w,fun y hy => (hv y (hsub hy)).twice.mono (by norm_num),hw⟩

theorem terminal (hv : Leaf a b v) (hx : x ∈ box v) (hf : x ∈ frontier (base d)) :
    k = b := by
  rcases hv.stop with h | h
  · exact h
  · exact (hf.2 (h x hx).inside).elim

/-- Every fine box incident to a boundary point occurs, including when
all its relative interior lies outside the chamber. -/
theorem terminal_box {w : Addr d b} (hab : a ≤ b) (hx : x ∈ box w)
    (hf : x ∈ frontier (base d)) : Leaf a b w := by
  refine ⟨hab,le_rfl,Or.inl rfl,?_⟩
  cases b with
  | zero => exact Or.inl (by omega)
  | succ k =>
    have hn : 2^(k+1) = 2^k * 2 := pow_succ _ _
    let u : Addr d k := fun i => ⟨(w i).val/2,by have := (w i).isLt; omega⟩
    have hsub : box w ⊆ box u := by
      intro y hy i
      have h₁ : 2 * (u i).val ≤ (w i).val := by dsimp [u]; omega
      have h₂ : (w i).val+1 ≤ 2*(u i).val+2 := by dsimp [u]; omega
      have hl : 2*(u i : ℝ) ≤ w i := by exact_mod_cast h₁
      have hu : (w i : ℝ)+1 ≤ 2*(u i : ℝ)+2 := by exact_mod_cast h₂
      have hi := hy i
      rw [scale_succ] at hi
      constructor <;> linarith only [hi.1,hi.2,hl,hu]
    exact Or.inr ⟨k,rfl,u,fun h => hf.2 (h x (hsub hx)).inside,hsub⟩

end RitzPk.Completion.Geometry.Chamber
