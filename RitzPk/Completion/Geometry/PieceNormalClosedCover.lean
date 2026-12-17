import RitzPk.Completion.Core.FacetPathsCover
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.PieceNormal
open Set

/-- The metric version of telescoping along a finite graph walk. -/
theorem walk_metric_oscillation {I Y : Type*} [PseudoMetricSpace Y]
    (G : SimpleGraph I) (f : I → Y) {B : ℝ}
    (hstep : ∀ i j, G.Adj i j → dist (f i) (f j) ≤ B)
    {i j : I} (p : G.Walk i j) :
    dist (f i) (f j) ≤ (p.length : ℝ)*B := by
  induction p with
  | nil => simp only [dist_self,SimpleGraph.Walk.length_nil,Nat.cast_zero,zero_mul,le_refl]
  | @cons i j k hij p ih =>
      calc
        dist (f i) (f k) ≤ dist (f i) (f j)+dist (f j) (f k) :=
          dist_triangle _ _ _
        _ ≤ B+(p.length : ℝ)*B := add_le_add (hstep i j hij) ih
        _ = _ := by
          simp only [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]
          ring

/-- Uniform oscillation from a finite closed cover. The count is the
number of original pieces, including any pieces missing this particular
connected set. Intersections may accumulate or recur infinitely often. -/
theorem finite_closed_cover_oscillation
    {X Y I : Type*} [TopologicalSpace X] [PseudoMetricSpace Y] [Fintype I]
    (S : Set X) (cells : I → Set X) (f : X → Y)
    (hS : IsPreconnected S) (hclosed : ∀ i, IsClosed (cells i))
    (hcover : S ⊆ ⋃ i, cells i) {B : ℝ} (hB : 0 ≤ B)
    (hlocal : ∀ i, ∀ x ∈ S ∩ cells i, ∀ y ∈ S ∩ cells i,
      dist (f x) (f y) ≤ B) :
    ∀ x ∈ S, ∀ y ∈ S,
      dist (f x) (f y) ≤ (2*(Fintype.card I : ℝ)+2)*B := by
  classical
  let V := {i : I // (S ∩ cells i).Nonempty}
  let G : SimpleGraph V :=
    { Adj := fun i j => i≠j ∧ (S ∩ (cells i.val ∩ cells j.val)).Nonempty
      symm := by
        constructor
        intro i j hij
        obtain ⟨z,hzS,hzi,hzj⟩ := hij.2
        exact ⟨hij.1.symm,z,hzS,hzj,hzi⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hcoverV : S ⊆ ⋃ i : V, cells i.val := by
    intro z hz
    obtain ⟨i,hzi⟩ := mem_iUnion.mp (hcover hz)
    exact mem_iUnion.mpr ⟨⟨i,z,hz,hzi⟩,hzi⟩
  have hrel := facetPath_of_preconnected_finite_closed_cover S
    (fun i : V => cells i.val) G.Adj hS (fun i => hclosed i.val)
    hcoverV (fun i => i.property) (by
      intro i j hij
      by_cases he : i=j
      · subst j
        exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨he,hij⟩)
  have hG : G.Preconnected := by
    intro i j
    exact (SimpleGraph.reachable_iff_reflTransGen i j).mpr (hrel i j)
  choose anchor hanchorS hanchorC using fun i : V => i.property
  have hstep : ∀ i j, G.Adj i j →
      dist (f (anchor i)) (f (anchor j)) ≤ 2*B := by
    intro i j hij
    obtain ⟨z,hzS,hzi,hzj⟩ := hij.2
    calc
      dist (f (anchor i)) (f (anchor j)) ≤
          dist (f (anchor i)) (f z)+dist (f z) (f (anchor j)) :=
        dist_triangle _ _ _
      _ ≤ B+B := add_le_add
        (hlocal i.val _ ⟨hanchorS i,hanchorC i⟩ z ⟨hzS,hzi⟩)
        (hlocal j.val z ⟨hzS,hzj⟩ _ ⟨hanchorS j,hanchorC j⟩)
      _ = 2*B := by ring
  intro x hx y hy
  obtain ⟨i,hxi⟩ := mem_iUnion.mp (hcoverV hx)
  obtain ⟨j,hyj⟩ := mem_iUnion.mp (hcoverV hy)
  obtain ⟨p,hp⟩ := (hG i j).exists_isPath
  have hpath := walk_metric_oscillation G (fun i => f (anchor i)) hstep p
  have hlen : p.length ≤ Fintype.card I := by
    have hlt : p.length < Fintype.card V := by
      exact hp.length_lt
    exact hlt.le.trans (Fintype.card_subtype_le (p := fun i : I => (S ∩ cells i).Nonempty))
  have hpath' : dist (f (anchor i)) (f (anchor j)) ≤
      (Fintype.card I : ℝ)*(2*B) := by
    apply hpath.trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (by positivity)
  calc
    dist (f x) (f y) ≤ dist (f x) (f (anchor i))+dist (f (anchor i)) (f y) :=
      dist_triangle _ _ _
    _ ≤ dist (f x) (f (anchor i))+
        (dist (f (anchor i)) (f (anchor j))+dist (f (anchor j)) (f y)) :=
      add_le_add le_rfl (dist_triangle _ _ _)
    _ ≤ B+((Fintype.card I : ℝ)*(2*B)+B) := add_le_add
      (hlocal i.val x ⟨hx,hxi⟩ _ ⟨hanchorS i,hanchorC i⟩)
      (add_le_add hpath' (hlocal j.val _ ⟨hanchorS j,hanchorC j⟩ y ⟨hy,hyj⟩))
    _ = (2*(Fintype.card I : ℝ)+2)*B := by ring

end RitzPk.Completion.Geometry.PieceNormal
