import RitzPk.Completion.Core.PolynomialGeometry
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Closed abstract faces in the space of all vertex labels

A point on the abstract boundary has a unique label vector, with
compatible zeros on common faces. The surrounding vector space is
auxiliary and may have dimension greater than the physical space.
-/

noncomputable section
set_option autoImplicit false
namespace RitzPk.Presentation
open RitzMain.Analysis.Sobolev Set Metric Filter
open scoped Topology NNReal Classical

variable {N d : ℕ}

open scoped Manifold ContDiff

def face (σ : Finset (Fin N)) : Set (E N) :=
  {t | (∀ i, 0 ≤ t i) ∧ (∀ i, i ∉ σ → t i = 0) ∧ ∑ i, t i = 1}

def carrier (K : Finset (Finset (Fin N))) : Set (E N) :=
  ⋃ σ ∈ K, face σ

def cube (N : ℕ) : Set (E N) := {t | ∀ i, t i ∈ Icc 0 1}

theorem face_mono {σ τ : Finset (Fin N)} (h : σ ⊆ τ) : face σ ⊆ face τ :=
  fun _ ht => ⟨ht.1,fun i hi => ht.2.1 i (mt (@h i) hi),ht.2.2⟩

theorem face_subset {K : Finset (Finset (Fin N))} {σ : Finset (Fin N)} (h : σ ∈ K) :
    face σ ⊆ carrier K := subset_iUnion₂ (s := fun σ (_ : σ ∈ K) => face σ) σ h

theorem face_cube (σ : Finset (Fin N)) : face σ ⊆ cube N := by
  intro t ht i
  refine ⟨ht.1 i,?_⟩
  simpa only [ht.2.2] using (Finset.single_le_sum (f := fun j => t j)
    (fun j _ => ht.1 j) (Finset.mem_univ i))

theorem carrier_cube (K : Finset (Finset (Fin N))) : carrier K ⊆ cube N :=
  iUnion₂_subset fun σ _ => face_cube σ

theorem sum_face {σ : Finset (Fin N)} {t : E N} (ht : t ∈ face σ) : ∑ i ∈ σ, t i = 1 :=
  (Finset.sum_subset (Finset.subset_univ σ) (fun i _ h => ht.2.1 i h)).trans ht.2.2

theorem face_convex (σ : Finset (Fin N)) : Convex ℝ (face σ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_,fun i hi => ?_,?_⟩
  · change 0 ≤ a * x i + b * y i
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · change a * x i + b * y i = 0
    rw [hx.2.1 i hi,hy.2.1 i hi,mul_zero,mul_zero,zero_add]
  · change ∑ i, (a * x i + b * y i) = 1
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hx.2.2,hy.2.2,
      mul_one,mul_one,hab]

def vertex (i : Fin N) : E N := EuclideanSpace.basisFun (Fin N) ℝ i

theorem vertex_mem {σ : Finset (Fin N)} {i : Fin N} (hi : i ∈ σ) : vertex i ∈ face σ := by
  refine ⟨fun j => ?_,fun j hj => ?_,?_⟩
  · simp [vertex,EuclideanSpace.basisFun_apply,PiLp.single_apply]
    split <;> norm_num
  · simp [vertex,EuclideanSpace.basisFun_apply,(ne_of_mem_of_not_mem hi hj).symm]
  · simp [vertex,EuclideanSpace.basisFun_apply,PiLp.single_apply]

theorem label_sum (t : E N) : ∑ i, t i • vertex i = t := by
  simpa only [vertex,EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr t

theorem face_hull (σ : Finset (Fin N)) : convexHull ℝ (vertex '' (σ : Set (Fin N))) = face σ := by
  refine Subset.antisymm (convexHull_min ?_ (face_convex σ)) ?_
  · rintro _ ⟨i,hi,rfl⟩
    exact vertex_mem hi
  · intro t ht
    have hs : ∑ i ∈ σ, t i • vertex i = t :=
      (Finset.sum_subset (Finset.subset_univ σ) (fun i _ h => by rw [ht.2.1 i h,zero_smul])).trans
        (label_sum t)
    rw [← hs]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => ht.1 i) (sum_face ht) ?_
    exact fun i hi => subset_convexHull ℝ _ ⟨i,hi,rfl⟩

theorem face_compact (σ : Finset (Fin N)) : IsCompact (face σ) := by
  rw [← face_hull]
  exact (σ.finite_toSet.image _).isCompact_convexHull ℝ

theorem carrier_compact (K : Finset (Finset (Fin N))) : IsCompact (carrier K) :=
  K.finite_toSet.isCompact_biUnion (fun σ _ => face_compact σ)

theorem scalar_smooth (i : Fin N) : ContDiff ℝ 1 (fun t : E N => t i) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N => ℝ) i).contDiff

theorem globalize {s U : Set (E N)} {q : ℕ} {f : E N → E d}
    (hc : IsClosed s) (ho : IsOpen U) (hs : s ⊆ U) (hd : ContDiffOn ℝ q f U) :
    ∃ g : E N → E d, ContDiff ℝ q g ∧ ∀ x ∈ s, g =ᶠ[𝓝 x] f := by
  obtain ⟨b,h0,h1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (n := ⊤) 𝓘(ℝ,E N) ho.isClosed_compl hc (Set.disjoint_left.mpr (fun _ h h' => h (hs h')))
  have hb : ContDiff ℝ ∞ (b : E N → ℝ) := contMDiff_iff_contDiff.mp b.contMDiff
  refine ⟨fun x => b x • f x,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro x
    by_cases hx : x ∈ U
    · exact ((hb.of_le (WithTop.coe_le_coe.mpr (le_top : (q : ℕ∞) ≤ ⊤))).contDiffAt).smul (hd.contDiffAt (ho.mem_nhds hx))
    · have hh : ∀ᶠ z in 𝓝 x, b z = 0 := mem_nhdsSet_iff_forall.mp h0 x hx
      apply (contDiffAt_const (c := (0 : E d))).congr_of_eventuallyEq
      filter_upwards [hh] with y hy
      simp only [hy,zero_smul]
  · intro x hx
    have hh : ∀ᶠ z in 𝓝 x, b z = 1 := mem_nhdsSet_iff_forall.mp h1 x hx
    filter_upwards [hh] with y hy
    simp only [hy,one_smul]

def collapse (σ : Finset (Fin N)) (j : Fin N) (t : E N) : E N :=
  WithLp.toLp 2 (fun i => (if i ∈ σ then t i else 0) +
    (if i = j then 1 - ∑ k ∈ σ, t k else 0))

theorem collapse_smooth (σ : Finset (Fin N)) (j : Fin N) : ContDiff ℝ 1 (collapse σ j) := by
  apply (contDiff_piLp 2).mpr
  intro i
  change ContDiff ℝ 1 (fun t : E N => (if i ∈ σ then t i else 0) +
    (if i = j then 1 - ∑ k ∈ σ, t k else 0))
  have hs : ContDiff ℝ 1 (fun t : E N => ∑ k ∈ σ, t k) := ContDiff.sum fun k _ => scalar_smooth k
  apply ContDiff.add
  · by_cases hi : i ∈ σ
    · simpa only [if_pos hi] using scalar_smooth i
    · simp only [if_neg hi]; exact contDiff_const
  · by_cases hi : i = j
    · simp only [if_pos hi]; exact contDiff_const.sub hs
    · simp only [if_neg hi]; exact contDiff_const

theorem collapse_fixed (σ : Finset (Fin N)) (j : Fin N) {t : E N} (ht : t ∈ face σ) :
    collapse σ j t = t := by
  ext i
  by_cases hi : i ∈ σ
  · simp [collapse,sum_face ht,hi]
  · simp [collapse,sum_face ht,hi,ht.2.1 i hi]

theorem collapse_mem {σ τ : Finset (Fin N)} {j : Fin N} {t : E N}
    (hj : j ∈ σ) (ht : t ∈ face τ) (hne : t j ≠ 0) :
    collapse σ j t ∈ face σ ∩ face τ := by
  have hj' : j ∈ τ := by_contra fun h => hne (ht.2.1 j h)
  have hle : ∑ i ∈ σ, t i ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ σ)
      (fun i _ _ => ht.1 i)).trans_eq ht.2.2
  have hnn : ∀ i, 0 ≤ collapse σ j t i := by
    intro i
    simp only [collapse,WithLp.ofLp_toLp]
    apply add_nonneg
    · split
      · exact ht.1 i
      · exact le_rfl
    · split
      · exact sub_nonneg.mpr hle
      · exact le_rfl
  have hsum : ∑ i, collapse σ j t i = 1 := by
    simp only [collapse,WithLp.ofLp_toLp,Finset.sum_add_distrib,Finset.sum_ite_eq',
      Finset.mem_univ,if_true,← Finset.sum_filter]
    simp
  refine ⟨⟨hnn,?_,hsum⟩,hnn,?_,hsum⟩
  · intro i hi
    simp [collapse,hi,ne_of_mem_of_not_mem hj hi |>.symm]
  · intro i hi
    simp [collapse,ht.2.1 i hi,ne_of_mem_of_not_mem hj' hi |>.symm]

/-- Match the given trace on all old faces when processing one more.
The collapsed point lies on a common face whenever its weight is nonzero. -/
theorem glue (K : Finset (Finset (Fin N))) (β : E N → E d)
    (hg : ∀ σ ∈ K, ∃ f : E N → E d, ContDiff ℝ 1 f ∧ EqOn f β (face σ)) :
    ∃ G : E N → E d, ContDiff ℝ 1 G ∧ EqOn G β (carrier K) := by
  induction K using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,contDiff_const,by simp [carrier]⟩
  | @insert σ K hσ ih =>
    obtain ⟨f,hf,hef⟩ := hg σ (Finset.mem_insert_self _ _)
    obtain ⟨G,hG,heG⟩ := ih (fun τ h => hg τ (Finset.mem_insert_of_mem h))
    let r (t : E N) := ∑ j ∈ σ, t j • ((f - G) (collapse σ j t))
    have hr : ContDiff ℝ 1 r :=
      ContDiff.sum fun j _ => (scalar_smooth j).smul ((hf.sub hG).comp (collapse_smooth σ j))
    refine ⟨fun t => G t + r t,hG.add hr,?_⟩
    intro t hx
    obtain ⟨τ,hτ,ht⟩ := mem_iUnion₂.mp hx
    rcases Finset.mem_insert.mp hτ with rfl|hτ
    · change G t + (∑ j ∈ τ, t j • ((f - G) (collapse τ j t))) = β t
      simp only [collapse_fixed τ _ ht,← Finset.sum_smul,sum_face ht,one_smul,Pi.sub_apply,
        hef ht]
      abel
    · have hz : r t = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        by_cases he : t j = 0
        · rw [he,zero_smul]
        obtain ⟨ha,hb⟩ := collapse_mem hj ht he
        rw [Pi.sub_apply,hef ha,heG (face_subset hτ hb),sub_self,smul_zero]
      exact (congrArg (G t + ·) hz).trans ((add_zero _).trans (heG (face_subset hτ ht)))

end RitzPk.Presentation
