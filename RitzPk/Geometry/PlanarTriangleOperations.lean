import RitzPk.Seeds.ReceiverIntersections
import RitzMain.Suspension.EdgeSplitCoverage

noncomputable section
set_option autoImplicit false
namespace RitzPk.PlanarGeometry
open Set AffineMap
open scoped BigOperators

def triangle (a b c : Point) : Set Point := convexHull ℝ ({a,b,c} : Set Point)

theorem triangle_cyclic (a b c : Point) : triangle b c a=triangle a b c := by
  unfold triangle; congr 1; ext x; simp only [mem_insert_iff,mem_singleton_iff]; tauto

theorem triangle_swap (a b c : Point) : triangle b a c=triangle a b c := by
  unfold triangle; congr 1; ext x; simp only [mem_insert_iff,mem_singleton_iff]; tauto

theorem triangle_swap_last (a b c : Point) : triangle a c b=triangle a b c := by
  unfold triangle; congr 1; ext x; simp only [mem_insert_iff,mem_singleton_iff]; tauto

theorem orient_affine (a b x y : Point) (r s : ℝ) (hrs : r+s=1) :
    orient a b (r • x+s • y)=r*orient a b x+s*orient a b y := by
  rcases a with ⟨a₀,a₁⟩; rcases b with ⟨b₀,b₁⟩; rcases x with ⟨x₀,x₁⟩; rcases y with ⟨y₀,y₁⟩
  simp [orient,det,smul_eq_mul]; linear_combination -(a₀*b₁-a₁*b₀)*(hrs)

theorem orient_self_first (a b : Point) : orient a b a=0 := by simp [orient,det]
theorem orient_self_last (a b : Point) : orient a b b=0 := by simp [orient,det]; ring

theorem triangle_orientation_sum (a b c x : Point) :
    orient b c x+orient c a x+orient a b x=orient a b c := by
  rcases a with ⟨a₀,a₁⟩; rcases b with ⟨b₀,b₁⟩; rcases c with ⟨c₀,c₁⟩; rcases x with ⟨x₀,x₁⟩
  simp [orient,det]; ring

theorem triangle_orientation_reconstruct (a b c x : Point) :
    orient b c x • a+orient c a x • b+orient a b x • c=orient a b c • x := by
  rcases a with ⟨a₀,a₁⟩; rcases b with ⟨b₀,b₁⟩; rcases c with ⟨c₀,c₁⟩; rcases x with ⟨x₀,x₁⟩
  ext <;> simp [orient,det,smul_eq_mul] <;> ring

theorem orient_halfplane_convex (a b : Point) : Convex ℝ {x | 0≤orient a b x} := by
  intro x hx y hy r s hr hs hrs
  change 0≤orient a b (r • x+s • y)
  rw [orient_affine _ _ _ _ _ _ hrs]
  exact add_nonneg (mul_nonneg hr hx) (mul_nonneg hs hy)

theorem mem_triangle_iff_orientation {a b c x : Point} (h : 0<orient a b c) :
    x∈triangle a b c ↔ 0≤orient a b x ∧ 0≤orient b c x ∧ 0≤orient c a x := by
  constructor
  · intro hx
    have hab : triangle a b c ⊆ {x | 0≤orient a b x} := by
      apply convexHull_min _ (orient_halfplane_convex a b)
      intro y hy
      simp only [mem_insert_iff,mem_singleton_iff] at hy
      rcases hy with h'|h'|h' <;> subst y <;> simp [orient_self_first,orient_self_last,h.le]
    have hbc : triangle a b c ⊆ {x | 0≤orient b c x} := by
      apply convexHull_min _ (orient_halfplane_convex b c)
      intro y hy
      simp only [mem_insert_iff,mem_singleton_iff] at hy
      rcases hy with h'|h'|h' <;> subst y <;> simp [orient_self_first,orient_self_last,orient_cyclic a b c,h.le]
    have hca : triangle a b c ⊆ {x | 0≤orient c a x} := by
      apply convexHull_min _ (orient_halfplane_convex c a)
      intro y hy
      simp only [mem_insert_iff,mem_singleton_iff] at hy
      rcases hy with h'|h'|h' <;> subst y
      · simp [orient_self_last]
      · change 0 ≤ orient c a b
        rw [show orient c a b=orient a b c by rw [orient_cyclic b c a,orient_cyclic a b c]]; exact h.le
      · simp [orient_self_first]
    exact ⟨hab hx,hbc hx,hca hx⟩
  · rintro ⟨h1,h2,h3⟩
    let D:=orient a b c
    let w : Fin 3→ℝ := ![orient b c x/D,orient c a x/D,orient a b x/D]
    let v : Fin 3→Point := ![a,b,c]
    refine mem_convexHull_of_exists_fintype w v ?_ ?_ ?_ ?_
    · intro i; fin_cases i <;> simp [w,D,div_nonneg,h.le,h1,h2,h3]
    · simp [Fin.sum_univ_succ,w]; dsimp [D]
      rw [← add_div,← add_div,← add_assoc,triangle_orientation_sum,div_self h.ne']
    · intro i; fin_cases i <;> simp [v]
    · have hrec:=triangle_orientation_reconstruct a b c x
      -- The same reconstruction divided by the strictly positive D.
      simp [Fin.sum_univ_succ,w,v,D]
      rcases a with ⟨a₀,a₁⟩; rcases b with ⟨b₀,b₁⟩; rcases c with ⟨c₀,c₁⟩; rcases x with ⟨x₀,x₁⟩
      ext <;> simp [smul_eq_mul] <;> field_simp [h.ne'] <;>
        first | exact congrArg Prod.fst hrec | exact congrArg Prod.snd hrec | (simp [orient,det] <;> ring)

/-- Exact weighted identity for the three rays from an interior point. -/
theorem stellar_ray_balance (a b c p x : Point) :
    orient b c p*orient p a x+orient c a p*orient p b x+
      orient a b p*orient p c x=0 := by
  rcases a with ⟨a₀,a₁⟩; rcases b with ⟨b₀,b₁⟩; rcases c with ⟨c₀,c₁⟩
  rcases p with ⟨p₀,p₁⟩; rcases x with ⟨x₀,x₁⟩
  simp [orient,det]; ring

/-- Insert an actual strictly interior vertex. No statement about a
particular triangulated disk is needed for this exact coverage step. -/
theorem triangle_stellar_cover (a b c p : Point) (h : 0<orient a b c)
    (ha : 0<orient a b p) (hb : 0<orient b c p) (hc : 0<orient c a p) :
    triangle a b c=triangle a b p ∪ triangle b c p ∪ triangle c a p := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨h1,h2,h3⟩:=(mem_triangle_iff_orientation h).mp hx
    have ha' : orient a p x= -orient p a x := orient_swap p a x
    have hb' : orient b p x= -orient p b x := orient_swap p b x
    have hc' : orient c p x= -orient p c x := orient_swap p c x
    have hbal:=stellar_ray_balance a b c p x
    by_cases A : 0≤orient p a x
    · by_cases B : orient p b x≤0
      · exact Or.inl (Or.inl ((mem_triangle_iff_orientation ha).mpr ⟨h1,by linarith,A⟩))
      · by_cases C : orient p c x≤0
        · exact Or.inl (Or.inr ((mem_triangle_iff_orientation hb).mpr ⟨h2,by linarith,le_of_lt (lt_of_not_ge B)⟩))
        · exfalso
          nlinarith only [hbal,mul_nonneg hb.le A,mul_pos hc (lt_of_not_ge B),mul_pos ha (lt_of_not_ge C)]
    · by_cases C : 0≤orient p c x
      · exact Or.inr ((mem_triangle_iff_orientation hc).mpr ⟨h3,by linarith,C⟩)
      · by_cases B : 0≤orient p b x
        · exact Or.inl (Or.inr ((mem_triangle_iff_orientation hb).mpr ⟨h2,by linarith,B⟩))
        · exfalso
          nlinarith only [hbal,mul_neg_of_pos_of_neg hb (lt_of_not_ge A),
            mul_neg_of_pos_of_neg hc (lt_of_not_ge B),mul_neg_of_pos_of_neg ha (lt_of_not_ge C)]
  · have hp : p∈triangle a b c := (mem_triangle_iff_orientation h).mpr ⟨ha.le,hb.le,hc.le⟩
    have hconv : Convex ℝ (triangle a b c) := convex_convexHull ℝ _
    have hm (x : Point) (hx : x∈({a,b,c}:Set Point)) : x∈triangle a b c := subset_convexHull ℝ _ hx
    have haa := hm a (by simp); have hbb := hm b (by simp); have hcc := hm c (by simp)
    apply union_subset (union_subset ?_ ?_) ?_
    all_goals apply convexHull_min _ hconv; intro y hy; simp only [mem_insert_iff,mem_singleton_iff] at hy
    all_goals rcases hy with h'|h'|h' <;> subst y <;> assumption

/-- Opposite-side tests for both diagonals give their literal common
interior point. The determinant formulas are purely affine. -/
theorem crossing_diagonals (a b c d : Point)
    (hc : 0<orient a b c) (hd : orient a b d<0)
    (ha : orient c d a<0) (hb : 0<orient c d b) :
    ∃ t s : ℝ, 0<t ∧ t<1 ∧ 0<s ∧ s<1 ∧ lineMap a b t=lineMap c d s := by
  let t:= -orient c d a/(orient c d b-orient c d a)
  let s:= orient a b c/(orient a b c-orient a b d)
  have ht : 0<orient c d b-orient c d a := by linarith
  have hs : 0<orient a b c-orient a b d := by linarith
  refine ⟨t,s,div_pos (neg_pos.mpr ha) ht,(div_lt_one ht).mpr (by linarith),
    div_pos hc hs,(div_lt_one hs).mpr (by linarith),?_⟩
  dsimp [t,s]
  rcases a with ⟨a₀,a₁⟩; rcases b with ⟨b₀,b₁⟩; rcases c with ⟨c₀,c₁⟩; rcases d with ⟨d₀,d₁⟩
  ext <;> simp [AffineMap.lineMap_apply,smul_eq_mul] <;>
    field_simp [ht.ne',hs.ne'] <;> simp [orient,det] <;> ring

theorem triangle_split_edge (a b c : Point) {t : ℝ} (ht : 0<t) (ht' : t<1) :
    triangle a b c=triangle a (lineMap a b t) c ∪ triangle (lineMap a b t) b c :=
  RitzMain.Geometry.Suspension.convexHull_edge_split a b {c} ht ht'

/-- Both old and new triangulations split into the same four hulls at
the crossing point, using the already verified edge split lemma. -/
theorem triangle_flip_cover (a b c d : Point)
    (hc : 0<orient a b c) (hd : orient a b d<0)
    (ha : orient c d a<0) (hb : 0<orient c d b) :
    triangle a b c ∪ triangle a b d=triangle c d a ∪ triangle c d b := by
  obtain ⟨t,s,ht,ht',hs,hs',hm⟩:=crossing_diagonals a b c d hc hd ha hb
  rw [triangle_split_edge a b c ht ht',triangle_split_edge a b d ht ht',
    triangle_split_edge c d a hs hs',triangle_split_edge c d b hs hs',← hm]
  let m:=lineMap a b t
  change (triangle a m c ∪ triangle m b c) ∪ (triangle a m d ∪ triangle m b d)=
    (triangle c m a ∪ triangle m d a) ∪ (triangle c m b ∪ triangle m d b)
  rw [← triangle_swap_last c m a] -- normalize the four triples by literal vertex sets below
  unfold triangle
  have hc₁ : ({a,m,c}:Set Point)={c,a,m} := by ext x; simp; tauto
  have hc₂ : ({m,b,c}:Set Point)={c,m,b} := by ext x; simp; tauto
  have hd₁ : ({a,m,d}:Set Point)={m,d,a} := by ext x; simp; tauto
  have hd₂ : ({m,b,d}:Set Point)={m,d,b} := by ext x; simp; tauto
  rw [hc₁,hc₂,hd₁,hd₂]
  ac_rfl

end RitzPk.PlanarGeometry
