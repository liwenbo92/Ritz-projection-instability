import RitzPk.PassageV9Walls
noncomputable section
set_option autoImplicit false
namespace RitzPk.PassageV09
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Completion Completion.Geometry Set Metric Filter
open scoped Topology BigOperators RealInnerProductSpace
variable {d n m : ℕ} {p : Plane d}

def topPt (d n : ℕ) := point d (x n) (4*r n)
def center (d n : ℕ) := point d (x n) (3*r n)

theorem top_mem (d n : ℕ) : topPt d n ∈ frontier (domain d : Set (Plane d)) := by
  have hr := (bounds n).2.2.1
  rw [(domain d).isOpen.frontier_eq]
  constructor
  · apply Metric.mem_closure_iff.mpr
    intro ε hε
    let δ := min (ε/2) (r n)
    have hp : 0 < δ := lt_min (by positivity) hr
    have hd : δ < ε := (min_le_left _ _).trans_lt (by linarith)
    have he : δ ≤ r n := min_le_right _ _
    let z := point d (x n) (4*r n-δ)
    have hz : z ∈ room d n := mem_point ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
    refine ⟨z,mem_iUnion.mpr ⟨n,Or.inr hz⟩,?_⟩
    have hv : topPt d n-z = EuclideanSpace.single 1 δ := by
      ext i
      by_cases hi : i = 1
      · subst i; simp [topPt,z]
      simp [z,topPt,point,hi]
    rw [dist_eq_norm,hv,PiLp.norm_single,Real.norm_eq_abs,abs_of_pos hp]
    exact hd
  · intro h
    obtain ⟨_,ha|ha⟩ := localize (n := n) h (by simp [topPt,hr]) (by simp [topPt,hr.le])
    · have hx := ha.2.1.2
      simp only [topPt,second] at hx
      linarith
    · exact lt_irrefl _ (show 4*r n < 4*r n from by simpa only [topPt,second] using ha.2.1.2)

theorem center_clear (d n : ℕ) :
    center d n ∈ (domain d : Set (Plane d)) ∧
      infDist (center d n) (frontier (domain d : Set (Plane d))) = r n := by
  have hr := (bounds n).2.2.1
  have hb : ball (center d n) (r n) ⊆ (domain d : Set (Plane d)) := by
    intro p hp
    have hi (i : Fin (d+2)) := (PiLp.dist_apply_le p (center d n) i).trans_lt (mem_ball.mp hp)
    simp only [Real.dist_eq,abs_lt,center] at hi
    refine mem_iUnion.mpr ⟨n,Or.inr (show p ∈ room d n from ⟨?_,?_,?_⟩)⟩
    · have h := hi 0
      rw [first] at h
      constructor <;> linarith
    · have h := hi 1
      rw [second] at h
      constructor <;> linarith
    · intro i h0 h1
      have h := hi i
      simp [point,h0,h1] at h
      constructor <;> linarith [(small n).2]
  refine ⟨hb (mem_ball_self hr),le_antisymm ((infDist_le_dist_of_mem (top_mem d n)).trans ?_)
    (radius_le_clearance_of_ball_subset ⟨_,top_mem d n⟩ hb)⟩
  have hv : topPt d n-center d n = EuclideanSpace.single 1 (r n) := by
    ext i
    by_cases hi : i = 1
    · subst i; simp [center,topPt]; ring
    simp [center,topPt,point,hi]
  rw [dist_comm,dist_eq_norm,hv,PiLp.norm_single,Real.norm_eq_abs,abs_of_pos hr]

theorem cutoff {S : Set (Plane d)} {t : ℝ} (ht : 2*r n^2 ≤ t)
    (hs : S ⊆ (domain d : Set (Plane d))) (hc : ∀ z ∈ S, ball z t ⊆ (domain d : Set (Plane d)))
    (hS : IsPreconnected S) (hp : p ∈ S) (hy : p 1 ≤ 0 ∨ 4*r n ≤ p 1) :
    ∀ z ∈ closure S, r n ≤ dist (topPt d n) z := by
  let A := {z : Plane d | r n < z 1 ∧ |z 0-x n| < r n}
  let B := {z : Plane d | z 1 < r n ∨ r n < |z 0-x n|}
  have hr := (bounds n).2.2.1
  have cover : S ⊆ B ∪ A := by
    intro z hz
    by_cases hb : z ∈ B
    · exact Or.inl hb
    have h := not_or.mp hb
    have h1 := le_of_not_gt h.1
    have h0 := le_of_not_gt h.2
    exact Or.inr ⟨h1.lt_of_ne (fun e => no_cross ht (hs hz) (hc z hz) h0 e.symm),
      (localize (hs hz) (hr.trans_le h1) h0).1⟩
  have hn : p ∉ A := by
    rintro ⟨h,l⟩
    obtain ⟨_,ha|ha⟩ := localize (hs hp) (hr.trans h) l.le
    · rcases hy with h'|h' <;> linarith [ha.2.1.2]
    · rcases hy with h'|h' <;> linarith [ha.2.1.2]
  have ha : IsOpen A := by
    unfold A
    exact (isOpen_lt continuous_const (by fun_prop : Continuous fun z : Plane d => z 1)).inter
      (isOpen_lt (by fun_prop : Continuous fun z : Plane d => |z 0-x n|) continuous_const)
  have hb : IsOpen B := by
    unfold B
    exact (isOpen_lt (by fun_prop : Continuous fun z : Plane d => z 1) continuous_const).union
      (isOpen_lt continuous_const (by fun_prop : Continuous fun z : Plane d => |z 0-x n|))
  have hd : Disjoint B A := by
    apply Set.disjoint_left.mpr
    rintro z (h|h) hz
    · exact h.not_gt hz.1
    · exact h.not_gt hz.2
  have hsub := hS.subset_left_of_subset_union hb ha hd cover ⟨p,hp,(cover hp).resolve_right hn⟩
  have hcl : closure S ⊆ Aᶜ := closure_minimal (fun z hz h => Set.disjoint_left.mp hd (hsub hz) h)
    ha.isClosed_compl
  intro z hz
  by_contra! h
  rw [dist_comm] at h
  have h0 := (PiLp.dist_apply_le z _ 0).trans_lt h
  have h1 := (PiLp.dist_apply_le z _ 1).trans_lt h
  rw [Real.dist_eq,topPt,first] at h0
  rw [Real.dist_eq,topPt,second,abs_lt] at h1
  exact hcl hz ⟨by linarith,h0⟩
end RitzPk.PassageV09
