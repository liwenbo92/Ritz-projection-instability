import RitzPk.Completion.Public.AnnularHeights
import RitzPk.Completion.Public.FlowCone
import RitzPk.Completion.Public.HeightSelections
import RitzPk.Completion.Public.RegularChange
import RitzPk.Completion.Geometry.PrismProxy

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.Annular
open RitzMain.Analysis.Sobolev Set Metric Filter
open RitzPk.Completion.Geometry
open scoped NNReal Topology Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy} {m : ℕ}

def domain (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (m n : ℕ) := P.subgraph (P.annularHeight Q (m+n))

def slab (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy) (m : ℕ) :
    ℕ → Set (E d)
  | 0 => closure (domain P Q m 0)
  | n+1 => closure (domain P Q m (n+1)) \ domain P Q m n

/-- All constants are chosen before the ordered realization. -/
structure Tail (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (m : ℕ) (C : ℝ) : Prop where
  inner : ∀ n, closure (P.proxy : Set (E d)) ⊆ domain P Q m n
  proxy_lip : ∀ i, LipschitzOnWith (1/2 : ℝ≥0)
    (Prism.residual (Q.mesh m)) ((Q.mesh m).T i).cell
  proxy_size : ∀ x ∈ closure (P.proxy : Set (E d)),
    dist (Prism.assembled (Q.mesh m) x) x ≤ infDist x (Ω : Set (E d))ᶜ / 4
  graph : ∀ n, ∃ L, P.ShortHeight (P.annularHeight Q (m+n)) L
  opened : ∀ n, IsOpen (domain P Q m n)
  regular : ∀ n, interior (closure (domain P Q m n)) = domain P Q m n
  nested : ∀ n, closure (domain P Q m n) ⊆ domain P Q m (n+1)
  inside : ∀ n, closure (domain P Q m n) ⊆ (Ω : Set (E d))
  caps : ∀ n, frontier (domain P Q m n) =
    P.capSamples Q (m+n) '' frontier (P.proxy : Set (E d))
  cover : (Ω : Set (E d)) ⊆ ⋃ n, domain P Q m n
  small : ∀ n, C * heightScale (m+n) ≤ 1/2
  gap : ∀ n x, x ∈ closure (domain P Q m n) →
    C * heightScale (m+n)^2 ≤ infDist x (Ω : Set (E d))ᶜ / 4

theorem fine_tail (hd : 2 ≤ d) (P : FixedFlowHeight Ω)
    (Q : SurfaceP1Hierarchy P.proxy) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ m in atTop, Tail P Q m C := by
  have hd' : 0 < d := by omega
  obtain ⟨r,hr,hclear⟩ := P.subgraph_clearance hd'
  obtain ⟨L,hL⟩ := P.annular_uniform_lip Q hd
  let K := (1 + (P.heightLip : ℝ)) * P.metricConstant
  have hK : 0 < K := mul_pos (by positivity) P.metricConstant_pos
  have tend (a : ℝ) : Tendsto (fun n => a * heightScale n) atTop (𝓝 0) := by
    simpa only [mul_zero] using heightScale_tendsto_zero.const_mul a
  let a := 4*P.heightCost Q + 2
  have hnear : ∀ᶠ j in atTop, a * heightScale j < P.lower/2 ∧
      heightScale j < r*K ∧ C * heightScale j < min (1/2) (1/K/4) :=
    ((tend a).eventually (Iio_mem_nhds (half_pos P.lower_pos))).and
      ((heightScale_tendsto_zero.eventually (Iio_mem_nhds (mul_pos hr hK))).and
        ((tend C).eventually (Iio_mem_nhds (lt_min (by norm_num) (by positivity)))))
  have hf : (frontier (Ω : Set (E d))).Nonempty := by
    rw [P.boundary_eq]
    exact (bounded_open_frontier_nonempty hd' P.proxy P.proxyBounded P.proxyNonempty).image _
  have htrue : P.ShortHeight P.height P.heightLip := by
    refine ⟨P.heightLipschitz,?_⟩
    intro p _
    rw [sub_self]
    exact ⟨le_rfl,(half_pos P.lower_pos).le⟩
  have hproxy : closure (P.proxy : Set (E d)) ⊆ (Ω : Set (E d)) := by
    rw [P.domain_eq]
    exact htrue.core_subset
  obtain ⟨δ,hδ,hgap⟩ := compact_uniform_clearance hf _ P.proxyBounded.isCompact_closure hproxy
  have hcopy : ∀ᶠ m in atTop, (∀ i, LipschitzOnWith (1/2 : ℝ≥0)
      (Prism.residual (Q.mesh m)) ((Q.mesh m).T i).cell) ∧
      ∀ x ∈ closure (P.proxy : Set (E d)),
        dist (Prism.assembled (Q.mesh m) x) x ≤ infDist x (Ω : Set (E d))ᶜ / 4 := by
    filter_upwards [Q.eventually_proxy_cells hd' (by norm_num : (0 : ℝ≥0) < 1/2),
      Q.eventually_proxy_displacement hd' one_pos,
      heightScale_tendsto_zero.eventually (Iio_mem_nhds (show 0 < δ/4 by positivity))]
      with m hl hs hm
    refine ⟨hl,?_⟩
    intro x hx
    have hv := hs x hx
    rw [one_mul] at hv
    have hmx : heightScale m < δ/4 := hm
    rw [← interior_frontier_infDist_eq_compl hf (hproxy hx)]
    exact hv.trans (hmx.le.trans
      (div_le_div_of_nonneg_right (hgap hx).2.le (by norm_num)))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hnear.and hcopy)
  refine eventually_atTop.mpr ⟨N,?_⟩
  intro m hm
  have good (n : ℕ) := (hN (m+n) (by omega)).1
  have hg (j : ℕ) (p : E d) (hp : p ∈ frontier (P.proxy : Set (E d))) :
      heightScale j ≤ P.height p - P.annularHeight Q j p := by
    have hc : 0 ≤ P.heightCost Q := mul_nonneg P.heightLip.coe_nonneg Q.b_pos.le
    have h := (P.annular_gap Q hd j hp).1
    nlinarith only [hc,h,heightScale_pos j]
  have hh (n : ℕ) : P.ShortHeight (P.annularHeight Q (m+n)) L := by
    refine ⟨hL _,?_⟩
    intro p hp
    exact ⟨(heightScale_pos _).le.trans (hg _ p hp),
      (P.annular_gap Q hd _ hp).2.trans (good n).1.le⟩
  have hi (n : ℕ) : closure (domain P Q m n) ⊆ domain P Q m (n+1) := by
    unfold domain
    rw [(hh n).closure_eq,← Nat.add_assoc m n 1]
    refine union_subset (hh (n+1)).core_subset ?_
    rintro _ ⟨w,⟨hp,ht,hu⟩,rfl⟩
    have hu' : w.2 < P.annularHeight Q (m+n+1) w.1 :=
      hu.trans_lt (sub_pos.mp ((heightScale_pos _).trans_le
        (P.annular_increment Q hd (m+n) hp).1))
    exact Or.inr ⟨w,⟨hp,(neg_neg_of_pos P.a_pos).trans_le ht,hu'⟩,rfl⟩
  have regular (n : ℕ) : interior (closure (domain P Q m n)) = domain P Q m n := by
    obtain ⟨_,_,_,hc⟩ := P.uniform_subgraph_charts hd' L
    apply RitzMain.Geometry.regular_open_of_boundaryGraphs ((hh n).isOpen hd')
    intro x hx
    obtain ⟨G,_⟩ := (hc _ (hh n)).2 x hx
    exact ⟨G⟩
  refine ⟨fun n => (hh n).core_subset,(hN m hm).2.1,(hN m hm).2.2,
    fun n => ⟨L,hh n⟩,fun n => (hh n).isOpen hd',regular,hi,?_,fun n => (hh n).frontier_eq hd',?_,?_,?_⟩
  · intro n x hx
    rw [P.domain_eq]
    rcases hi n hx with h|⟨w,⟨hp,ht,hu⟩,rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨w,⟨hp,ht,hu.trans (sub_pos.mp
        ((heightScale_pos _).trans_le (hg _ _ hp)))⟩,rfl⟩
  · rw [P.domain_eq]
    rintro _ (hx|⟨w,⟨hp,ht,hu⟩,rfl⟩)
    · exact mem_iUnion.mpr ⟨0,Or.inl hx⟩
    obtain ⟨j,hj,hj'⟩ := ((eventually_ge_atTop m).and
      ((tend a).eventually (Iio_mem_nhds (sub_pos.mpr hu)))).exists
    have h : a * heightScale j < P.height w.1 - w.2 := hj'
    have h' : P.height w.1 - P.annularHeight Q j w.1 ≤ a * heightScale j :=
      (P.annular_gap Q hd j hp).2
    refine mem_iUnion.mpr ⟨j-m,Or.inr ⟨w,⟨hp,ht,?_⟩,rfl⟩⟩
    rw [Nat.add_sub_of_le hj]
    linarith only [h,h']
  · exact fun n => (good n).2.2.le.trans (min_le_left _ _)
  · intro n x hx
    let H := heightScale (m+n)
    have hH : 0 < H := heightScale_pos _
    have h₁ : H/K ≤ r := (div_le_iff₀ hK).mpr (good n).2.1.le
    have h₂ : C * H ≤ 1/K/4 := (good n).2.2.le.trans (min_le_right _ _)
    have h₃ : min r (H/K) ≤ infDist x (Ω : Set (E d))ᶜ :=
      hclear (P.annularHeight Q (m+n)) H hH (fun p hp =>
        le_sub_comm.mp (hg (m+n) p hp)) x hx
    rw [min_eq_right h₁] at h₃
    calc
      C * H^2 = C * H * H := by ring
      _ ≤ 1/K/4 * H := mul_le_mul_of_nonneg_right h₂ hH.le
      _ = H/K/4 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right h₃ (by norm_num)

variable {C : ℝ}

namespace Tail
variable (T : Tail P Q m C)

theorem outer (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (m n : ℕ) : slab P Q m n ⊆ closure (domain P Q m n) := by
  cases n
  · exact Subset.rfl
  · exact fun _ hx => hx.1

include T

theorem monotone : Monotone (domain P Q m) :=
  monotone_nat_of_le_succ (fun n => subset_closure.trans (T.nested n))

theorem finite_cover (n : ℕ) :
    closure (domain P Q m n) ⊆ ⋃ j : Fin (n+1), slab P Q m j.val := by
  induction n with
  | zero =>
    intro x hx
    exact mem_iUnion.mpr ⟨0,hx⟩
  | succ n ih =>
    intro x hx
    by_cases ho : x ∈ domain P Q m n
    · obtain ⟨j,hj⟩ := mem_iUnion.mp (ih (subset_closure ho))
      exact mem_iUnion.mpr ⟨j.castSucc,hj⟩
    · exact mem_iUnion.mpr ⟨Fin.last (n+1),⟨hx,ho⟩⟩

theorem locate {x : E d} (hx : x ∈ (Ω : Set (E d))) : ∃ n, x ∈ slab P Q m n := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp (T.cover hx)
  obtain ⟨j,hj⟩ := mem_iUnion.mp (T.finite_cover n (subset_closure hn))
  exact ⟨j,hj⟩

/-- Only equal and neighboring indices can coincide. -/
theorem overlap {i j : ℕ} {x : E d} (hi : x ∈ slab P Q m i)
    (hj : x ∈ slab P Q m j) (hlt : i < j) :
    j = i+1 ∧ x ∈ frontier (domain P Q m i) := by
  cases j with
  | zero => omega
  | succ j =>
    have ho := outer P Q m i hi
    have hnot : x ∉ domain P Q m j := hj.2
    have he : i = j := by
      by_contra h
      exact hnot (T.monotone (show i+1 ≤ j by omega) (T.nested i ho))
    subst j
    rw [(T.opened i).frontier_eq]
    exact ⟨rfl,ho,hnot⟩

theorem exhaust {s : Set (E d)} (hs : IsCompact s) (hu : s ⊆ (Ω : Set (E d))) :
    ∃ n, s ⊆ domain P Q m n := by
  obtain ⟨t,ht⟩ := hs.elim_finite_subcover (domain P Q m) T.opened (hu.trans T.cover)
  refine ⟨t.sup id,?_⟩
  intro x hx
  obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (ht hx)
  exact T.monotone (show i ≤ t.sup id from Finset.le_sup (f := id) hi) hx'

end Tail
end RitzPk.Completion.Public.Annular
