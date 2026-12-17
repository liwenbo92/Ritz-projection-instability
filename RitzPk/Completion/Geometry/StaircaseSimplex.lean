import RitzPk.Completion.Geometry.StaircaseWeights
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# The actual staircase simplices in the product of a base with an interval

Use one vertex for every base index and a second copy of the pivot on
the top layer. Projection adds the two weights over each index. The last
coordinate is the sum of all upper weights. Signed uniqueness at a fixed
pivot proves affine independence. Nonnegative uniqueness across pivots
identifies the complete intersections, including zero base weights and
ties at the breakpoints. No full-dimensionality assumption on the base.

-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Staircase
open Set
open scoped Classical BigOperators

variable {α V : Type*} [Fintype α] [LinearOrder α] [AddCommGroup V] [Module ℝ V]

private theorem hull_weights {ι : Type*} [Fintype ι] (v : ι → V) (x : V) :
    x ∈ convexHull ℝ (range v) ↔ ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧
      ∑ i, c i = 1 ∧ ∑ i, c i • v i = x := by
  let T : (ι → ℝ) →ₗ[ℝ] V := ∑ i, (LinearMap.proj (R := ℝ) i).smulRight (v i)
  have hT (c : ι → ℝ) : T c = ∑ i, c i • v i := by simp [T]
  have hHull : T '' stdSimplex ℝ ι = convexHull ℝ (range v) := by
    rw [← convexHull_rangle_single_eq_stdSimplex, T.image_convexHull, ← range_comp]
    have he : T ∘ (fun i : ι => Pi.single i (1 : ℝ)) = v := by
      funext i
      simp [T, Pi.single_apply]
    rw [he]
  rw [← hHull]
  constructor
  · rintro ⟨c, hc, hcx⟩
    exact ⟨c, hc.1, hc.2, (hT c).symm.trans hcx⟩
  · rintro ⟨c, hc, hs, hcx⟩
    exact ⟨c, ⟨hc, hs⟩, (hT c).trans hcx⟩

/-- Only vertices with nonzero coefficients need to belong to the target. -/
private theorem weighted_mem_hull {ι : Type*} [Fintype ι] (v : ι → V)
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (hs : ∑ i, c i = 1) {S : Set V}
    (hm : ∀ i, c i ≠ 0 → v i ∈ S) :
    ∑ i, c i • v i ∈ convexHull ℝ S := by
  let T := Finset.univ.filter (fun i => c i ≠ 0)
  have hz (i : ι) (hi : i ∉ T) : c i = 0 :=
    Classical.byContradiction fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hT : ∑ i ∈ T, c i = 1 :=
    (Finset.sum_subset (Finset.subset_univ T) (fun i _ hi => hz i hi)).trans hs
  have he : ∑ i ∈ T, c i • v i = ∑ i, c i • v i := by
    apply Finset.sum_subset (Finset.subset_univ T)
    intro i _ hi
    rw [hz i hi, zero_smul]
  rw [← he]
  exact (convex_convexHull ℝ S).sum_mem (fun i _ => hc i) hT
    (fun i hi => subset_convexHull ℝ S (hm i (Finset.mem_filter.mp hi).2))

/-- The extra index is the upper copy of the pivot. -/
def vertex (v : α → V) (p : α) : Option α → V × ℝ
  | none => (v p, 1)
  | some i => (v i, if i < p then 1 else 0)

def lowerWeight (p : α) (c : Option α → ℝ) (i : α) : ℝ :=
  if i < p then 0 else c (some i)

def upperWeight (p : α) (c : Option α → ℝ) (i : α) : ℝ :=
  (if i < p then c (some i) else 0) + (if i = p then c none else 0)

def baseWeight (p : α) (c : Option α → ℝ) (i : α) : ℝ :=
  c (some i) + (if i = p then c none else 0)

theorem vertex_pivot (p : α) (c : Option α → ℝ) :
    AtPivot p (lowerWeight p c) (upperWeight p c) := by
  constructor
  · intro i hi
    simp only [lowerWeight, if_pos hi]
  · intro i hi
    simp [upperWeight, not_lt_of_ge hi.le, hi.ne']

theorem vertex_total (p : α) (c : Option α → ℝ) (i : α) :
    lowerWeight p c i + upperWeight p c i = baseWeight p c i := by
  by_cases hi : i < p <;> simp [lowerWeight, upperWeight, baseWeight, hi]

theorem vertex_mass (p : α) (c : Option α → ℝ) :
    ∑ i, baseWeight p c i = ∑ j, c j := by
  simp [baseWeight, Finset.sum_add_distrib, Fintype.sum_option, add_comm]

theorem vertex_horizontal (v : α → V) (p : α) (c : Option α → ℝ) :
    ∑ i, baseWeight p c i • v i = (∑ j, c j • vertex v p j).1 := by
  have hsingle : ∑ i : α, (if i = p then c none else 0) • v i = c none • v p := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  change _ = (LinearMap.fst ℝ V ℝ) (∑ j, c j • vertex v p j)
  rw [map_sum]
  simp_rw [map_smul, baseWeight, add_smul]
  rw [Finset.sum_add_distrib, hsingle, Fintype.sum_option]
  exact add_comm _ _

theorem vertex_vertical (v : α → V) (p : α) (c : Option α → ℝ) :
    ∑ i, upperWeight p c i = (∑ j, c j • vertex v p j).2 := by
  change _ = (LinearMap.snd ℝ V ℝ) (∑ j, c j • vertex v p j)
  rw [map_sum]
  simp_rw [map_smul]
  rw [Fintype.sum_option]
  change _ = c none * 1 + ∑ i, c (some i) * (if i < p then 1 else 0)
  simp [upperWeight, Finset.sum_add_distrib, mul_ite, add_comm]

theorem vertex_split (v : α → V) (p : α) {c : Option α → ℝ} (hc : ∀ j, 0 ≤ c j) :
    IsSplit (baseWeight p c) (∑ j, c j • vertex v p j).2
      (lowerWeight p c) (upperWeight p c) := by
  refine ⟨?_, ?_, vertex_total p c, vertex_vertical v p c, (vertex_pivot p c).ordered⟩
  · intro i
    unfold lowerWeight
    split
    · exact le_rfl
    · exact hc _
  · intro i
    unfold upperWeight
    apply add_nonneg
    · split
      · exact hc _
      · exact le_rfl
    · split
      · exact hc _
      · exact le_rfl

/-- Normalization and the base point determine the horizontal weights.
In particular, the base need not span V. -/
theorem base_unique {v : α → V} (hv : AffineIndependent ℝ v)
    {w w' : α → ℝ} (hs : ∑ i, w i = ∑ i, w' i)
    (hx : ∑ i, w i • v i = ∑ i, w' i • v i) : w = w' := by
  have hz : ∑ i, (w i - w' i) = 0 := by rw [Finset.sum_sub_distrib, hs, sub_self]
  have hp : ∑ i, (w i - w' i) • v i = 0 := by
    simp_rw [sub_smul]
    rw [Finset.sum_sub_distrib, hx, sub_self]
  funext i
  exact sub_eq_zero.mp (affineIndependent_iff.mp hv Finset.univ
    (fun j => w j - w' j) hz hp i (Finset.mem_univ i))

/-- Full affine independence holds for every staircase pivot, including
the singleton base. The weights in the affine relation may have either sign. -/
theorem vertex_independent {v : α → V} (hv : AffineIndependent ℝ v) (p : α) :
    AffineIndependent ℝ (vertex v p) := by
  apply affineIndependent_iff.mpr
  intro S c hsum hpoint j hj
  let a := fun i => if i ∈ S then c i else 0
  have hs : ∑ i, a i = 0 := by
    rw [← hsum]
    have he : ∑ i ∈ S, a i = ∑ i, a i := by
      apply Finset.sum_subset (Finset.subset_univ S)
      intro i _ hi
      simp [a, hi]
    rw [← he]
    apply Finset.sum_congr rfl
    intro i hi
    simp [a, hi]
  have hx : ∑ i, a i • vertex v p i = 0 := by
    rw [← hpoint]
    have he : ∑ i ∈ S, a i • vertex v p i = ∑ i, a i • vertex v p i := by
      apply Finset.sum_subset (Finset.subset_univ S)
      intro i _ hi
      simp [a, hi]
    rw [← he]
    apply Finset.sum_congr rfl
    intro i hi
    simp [a, hi]
  have hb : baseWeight p a = (fun _ => 0) := by
    apply base_unique hv
    · rw [vertex_mass, hs]
      simp
    · rw [vertex_horizontal, hx]
      simp
  have hz : AtPivot p (fun _ => 0) (fun _ => 0) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨hl, hu⟩ := (vertex_pivot p a).unique hz
    (by intro i; rw [vertex_total, hb]; simp)
    (by rw [vertex_vertical v, hx]; simp)
  have hzero : a j = 0 := by
    cases j with
    | none => simpa [upperWeight] using congrFun hu p
    | some i =>
      by_cases hi : i < p
      · simpa [upperWeight, hi, hi.ne] using congrFun hu i
      · simpa [lowerWeight, hi] using congrFun hl i
  simpa only [a, if_pos hj] using hzero

theorem lower_mem (v : α → V) {p : α} {c : Option α → ℝ} {i : α}
    (h : lowerWeight p c i ≠ 0) : (v i, (0 : ℝ)) ∈ range (vertex v p) := by
  have hi : ¬ i < p := fun hlt => h ((vertex_pivot p c).lower i hlt)
  exact ⟨some i, by simp [vertex, hi]⟩

theorem upper_mem (v : α → V) {p : α} {c : Option α → ℝ} {i : α}
    (h : upperWeight p c i ≠ 0) : (v i, (1 : ℝ)) ∈ range (vertex v p) := by
  rcases lt_trichotomy i p with hi | rfl | hi
  · exact ⟨some i, by simp [vertex, hi]⟩
  · exact ⟨none, rfl⟩
  · exact (h ((vertex_pivot p c).upper i hi)).elim

private theorem sum_on_face {β W : Type*} [Fintype β] [LinearOrder β]
    [AddCommMonoid W] (e : β ↪o α) (g : α → W)
    (hz : ∀ i, i ∉ range e → g i = 0) :
    ∑ i, g i = ∑ j, g (e j) := by
  calc
    _ = ∑ i ∈ Finset.univ.image e, g i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      exact hz i (fun ⟨j, hj⟩ => hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩))
    _ = _ := by rw [Finset.sum_image (fun _ _ _ _ he => e.injective he)]

/-- A face representation fixes all the weights on the larger base.
The off-face entries vanish by affine independence. -/
theorem restrict_base {β : Type*} [Fintype β] [LinearOrder β]
    {v : α → V} (hv : AffineIndependent ℝ v) (e : β ↪o α)
    {a : α → ℝ} {c : β → ℝ}
    (hs : ∑ i, a i = ∑ j, c j)
    (hx : ∑ i, a i • v i = ∑ j, c j • v (e j)) :
    (∀ i, i ∉ range e → a i = 0) ∧ ∀ j, a (e j) = c j := by
  let w := fun i : α => if h : ∃ j, e j = i then c h.choose else 0
  have hz (i : α) (hi : i ∉ range e) : w i = 0 := by
    change ¬∃ j, e j = i at hi
    simp only [w, dif_neg hi]
  have he (j : β) : w (e j) = c j := by
    have h : ∃ k, e k = e j := ⟨j, rfl⟩
    simp only [w, dif_pos h]
    exact congrArg c (e.injective h.choose_spec)
  have ha : a = w := by
    apply base_unique hv
    · rw [hs, sum_on_face e w hz]
      exact Finset.sum_congr rfl (fun j _ => (he j).symm)
    · have hz' (i : α) (hi : i ∉ range e) : w i • v i = 0 := by
        rw [hz i hi, zero_smul]
      rw [hx, sum_on_face e (fun i => w i • v i) hz']
      apply Finset.sum_congr rfl
      intro j _
      rw [he]
  rw [ha]
  exact ⟨hz, he⟩

/-- An ordered common face may have different local vertex numbers on
the two sides. A point in both lifted hulls projects to that face. Its
weights vanish away from the face and agree on both copies of each
retained vertex. No nonemptiness of the common face is required. -/
theorem hull_inter_of_common_face
    {β γ : Type*} [Fintype β] [LinearOrder β] [Fintype γ] [LinearOrder γ]
    {v : α → V} {w : γ → V}
    (hv : AffineIndependent ℝ v) (hw : AffineIndependent ℝ w)
    (e : β ↪o α) (f : β ↪o γ) (hface : ∀ j, v (e j) = w (f j))
    (hbase : convexHull ℝ (range v) ∩ convexHull ℝ (range w) =
      convexHull ℝ (range (v ∘ e))) (p : α) (q : γ) :
    convexHull ℝ (range (vertex v p)) ∩ convexHull ℝ (range (vertex w q)) =
      convexHull ℝ (range (vertex v p) ∩ range (vertex w q)) := by
  apply Set.Subset.antisymm
  · rintro x ⟨hx, hy⟩
    obtain ⟨a, ha, hsa, hxa⟩ := (hull_weights (vertex v p) x).mp hx
    obtain ⟨b, hb, hsb, hxb⟩ := (hull_weights (vertex w q) x).mp hy
    have hleft := vertex_split v p ha
    have hright := vertex_split w q hb
    rw [hxa] at hleft
    rw [hxb] at hright
    have hma := (vertex_mass p a).trans hsa
    have hmb := (vertex_mass q b).trans hsb
    have hpa : ∑ i, baseWeight p a i • v i = x.1 := by rw [vertex_horizontal, hxa]
    have hpb : ∑ i, baseWeight q b i • w i = x.1 := by rw [vertex_horizontal, hxb]
    have hxbase : x.1 ∈ convexHull ℝ (range (v ∘ e)) := by
      rw [← hbase]
      refine ⟨(hull_weights v x.1).mpr ⟨_, ?_, hma, hpa⟩,
        (hull_weights w x.1).mpr ⟨_, ?_, hmb, hpb⟩⟩
      · intro i
        rw [← vertex_total]
        exact add_nonneg (hleft.lower_nonneg i) (hleft.upper_nonneg i)
      · intro i
        rw [← vertex_total]
        exact add_nonneg (hright.lower_nonneg i) (hright.upper_nonneg i)
    obtain ⟨c, _, hsc, hxc⟩ := (hull_weights (v ∘ e) x.1).mp hxbase
    have hxc' : ∑ j, c j • w (f j) = x.1 := by
      simp_rw [← hface]
      exact hxc
    obtain ⟨hza, hea⟩ := restrict_base hv e (a := baseWeight p a) (c := c)
      (hma.trans hsc.symm) (hpa.trans hxc.symm)
    obtain ⟨hzb, heb⟩ := restrict_base hw f (a := baseWeight q b) (c := c)
      (hmb.trans hsc.symm) (hpb.trans hxc'.symm)
    obtain ⟨hl, hu⟩ := hleft.shared hright e f hza hzb
      (fun j => (hea j).trans (heb j).symm)
    have low {i : α} (hi : lowerWeight p a i ≠ 0) :
        (v i, (0 : ℝ)) ∈ range (vertex w q) := by
      have him : i ∈ range e := by
        by_contra hout
        exact hi (hleft.zero (hza i hout)).1
      obtain ⟨j, rfl⟩ := him
      rw [hface]
      exact lower_mem w (p := q) (c := b) (i := f j) (fun hz => hi ((congrFun hl j).trans hz))
    have high {i : α} (hi : upperWeight p a i ≠ 0) :
        (v i, (1 : ℝ)) ∈ range (vertex w q) := by
      have him : i ∈ range e := by
        by_contra hout
        exact hi (hleft.zero (hza i hout)).2
      obtain ⟨j, rfl⟩ := him
      rw [hface]
      exact upper_mem w (p := q) (c := b) (i := f j) (fun hz => hi ((congrFun hu j).trans hz))
    rw [← hxa]
    apply weighted_mem_hull (vertex v p) a ha hsa
    intro j hj
    refine ⟨mem_range_self _, ?_⟩
    cases j with
    | none => exact high (i := p) (by simpa [upperWeight] using hj)
    | some i =>
      by_cases hi : i < p
      · have hn : upperWeight p a i ≠ 0 := by simpa [upperWeight, hi, hi.ne] using hj
        simpa only [vertex, if_pos hi] using high hn
      · have hn : lowerWeight p a i ≠ 0 := by simpa [lowerWeight, hi] using hj
        simpa only [vertex, if_neg hi] using low hn
  · exact subset_inter (convexHull_mono inter_subset_left) (convexHull_mono inter_subset_right)

/-- Two pivot simplices on a single base, including coincident pivots. -/
theorem hull_inter {v : α → V} (hv : AffineIndependent ℝ v) (p q : α) :
    convexHull ℝ (range (vertex v p)) ∩ convexHull ℝ (range (vertex v q)) =
      convexHull ℝ (range (vertex v p) ∩ range (vertex v q)) := by
  exact hull_inter_of_common_face hv hv (OrderEmbedding.id α) (OrderEmbedding.id α)
    (fun _ => rfl) (by rw [inter_self] <;> rfl) p q

/-- Put the weights of a split back on the actual pivot labels. -/
def coeff (p : α) (l u : α → ℝ) : Option α → ℝ
  | none => u p
  | some i => if i < p then u i else l i

theorem AtPivot.decode {p : α} {l u : α → ℝ} (h : AtPivot p l u) :
    lowerWeight p (coeff p l u) = l ∧ upperWeight p (coeff p l u) = u := by
  constructor
  · funext i
    by_cases hi : i < p
    · simp [lowerWeight, hi, h.lower i hi]
    · simp [lowerWeight, coeff, hi]
  · funext i
    rcases lt_trichotomy i p with hi | rfl | hi
    · simp [upperWeight, coeff, hi, hi.ne]
    · simp [upperWeight, coeff]
    · simp [upperWeight, not_lt_of_ge hi.le, hi.ne', h.upper i hi]

/-- Cover the entire product. Existence uses only convex coordinates of
the base point, hence coverage even allows a degenerate vertex family. -/
theorem hull_cover (v : α → V) :
    (⋃ p, convexHull ℝ (range (vertex v p))) =
      convexHull ℝ (range v) ×ˢ Icc (0 : ℝ) 1 := by
  apply Set.Subset.antisymm
  · apply iUnion_subset
    intro p
    have hprod : Convex ℝ (convexHull ℝ (range v) ×ˢ Icc (0 : ℝ) 1) := by
      intro x hx y hy a b ha hb hab
      exact ⟨(convex_convexHull ℝ (range v)) hx.1 hy.1 ha hb hab,
        (convex_Icc (0 : ℝ) 1) hx.2 hy.2 ha hb hab⟩
    apply convexHull_min _ hprod
    rintro _ ⟨j, rfl⟩
    cases j with
    | none => exact ⟨subset_convexHull ℝ _ (mem_range_self p), zero_le_one, le_rfl⟩
    | some i =>
      refine ⟨subset_convexHull ℝ _ (mem_range_self i), ?_⟩
      change (if i < p then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1
      split <;> simp
  · rintro ⟨x, t⟩ ⟨hx, ht⟩
    obtain ⟨w, hw, hs, hpoint⟩ := (hull_weights v x).mp hx
    obtain ⟨l, u, h, p, hp⟩ := exists_split hw hs ht
    let c := coeff p l u
    have hl : lowerWeight p c = l := hp.decode.1
    have hu : upperWeight p c = u := hp.decode.2
    have hbase : baseWeight p c = w := by
      funext i
      rw [← vertex_total, hl, hu, h.total]
    apply mem_iUnion.mpr
    refine ⟨p, (hull_weights (vertex v p) (x,t)).mpr ⟨c, ?_, ?_, ?_⟩⟩
    · intro j
      cases j with
      | none => exact h.upper_nonneg p
      | some i =>
        change 0 ≤ if i < p then u i else l i
        split
        · exact h.upper_nonneg i
        · exact h.lower_nonneg i
    · rw [← vertex_mass p, hbase, hs]
    · apply Prod.ext
      · rw [← vertex_horizontal, hbase]
        exact hpoint
      · rw [← vertex_vertical, hu]
        exact h.slice

end RitzPk.Completion.Geometry.Staircase
