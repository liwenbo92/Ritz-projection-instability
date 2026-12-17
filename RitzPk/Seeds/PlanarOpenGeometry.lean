import RitzPk.Seeds.PlanarFullComplex

/-! Joint cofinal parameter selection and actual open frame. The filled
parent and each cap are regular closed finite simplex unions; removal
of the *closed* caps gives exactly the open frame. This is a theorem
about these constructed domains, not a replacement of arbitrary Ω by
interior (closure Ω). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace RitzPk.PlanarGeometry
open Set RitzMain.Analysis.Sobolev
open scoped Classical

/-- Intersect the successive sign and coverage intervals at the stage
where both are available. Later choices may shrink every radius. -/
theorem planar_full_geometry_parameters :
    ∃ A>0, ∀ α, 0<α → α<A →
      ∃ U>0, ∀ u, 0<u → u<U →
        ∃ H>0, ∀ η, 0<η → η<H →
          ∃ Z>0, ∀ ζ, 0<ζ → ζ<Z →
            ∃ E₀>0, ∀ ε, 0<ε → ε<E₀ →
              FullSigns α u η ζ ε ∧ α<2/3 ∧ u<1/8 ∧ η<1/2 ∧ ζ<1 ∧ ε<1/4 ∧
              parentBody u=(⋃ i:Fin 18,frameHull α u η ζ ε i) ∪
                centralCapBody α u η ε ∪ placedReceiverCapBody α u η ζ ε := by
  obtain ⟨A,hA,hα⟩ := full_ordered_sign_parameters
  refine ⟨min A (2/3),lt_min hA (by norm_num),?_⟩
  intro α ha haA
  have ha' : α<2/3 := haA.trans_le (min_le_right _ _)
  obtain ⟨U,hU,hu⟩ := hα α ha (haA.trans_le (min_le_left _ _))
  refine ⟨min U (1/8),lt_min hU (by norm_num),?_⟩
  intro u hup huU
  have hu' : u<1/8 := huU.trans_le (min_le_right _ _)
  obtain ⟨H,hH,hη⟩ := hu u hup (huU.trans_le (min_le_left _ _))
  obtain ⟨H',hH',hη'⟩ := planar_filled_positive_parameters α u ha ha' hup hu'
  refine ⟨min (min H H') (1/2),lt_min (lt_min hH hH') (by norm_num),?_⟩
  intro η he heH
  have heH₀ : η < min H H' := heH.trans_le (min_le_left _ _)
  have heH₁ : η<1/2 := heH.trans_le (min_le_right _ _)
  obtain ⟨Z,hZ,hζ⟩ := hη η he (heH₀.trans_le (min_le_left _ _))
  obtain ⟨Z',hZ',hζ'⟩ := hη' η he (heH₀.trans_le (min_le_right _ _))
  refine ⟨min (min Z Z') 1,lt_min (lt_min hZ hZ') (by norm_num),?_⟩
  intro ζ hz hzZ
  have hzZ₀ : ζ < min Z Z' := hzZ.trans_le (min_le_left _ _)
  have hzZ₁ : ζ<1 := hzZ.trans_le (min_le_right _ _)
  obtain ⟨E₀,hE₀,hε⟩ := hζ ζ hz (hzZ₀.trans_le (min_le_left _ _))
  refine ⟨min E₀ (1/4),lt_min hE₀ (by norm_num),?_⟩
  intro ε ht htE
  have ht' : ε<1/4 := htE.trans_le (min_le_right _ _)
  exact ⟨hε ε ht (htE.trans_le (min_le_left _ _)),ha',hu',heH₁,hzZ₁,ht',
    (hζ' ζ hz (hzZ₀.trans_le (min_le_right _ _)) ε ht ht').2⟩

variable (α u η ζ ε : ℝ) (hsg : FullSigns α u η ζ ε)

theorem fullLabels_subset_iff : ∀ i j : Fin 22, fullLabels i ⊆ fullLabels j ↔ i=j := by decide +kernel

/-- Interior of one full cell is disjoint from the entire closed hull
of any different full cell. The proof uses positive barycentric
support, not area comparison. -/
theorem filled_cell_interior_disjoint (i j : Fin 22) (hne : i≠j) :
    Disjoint (interior (basisHull (fullFilledBasis α u η ζ ε hsg) i))
      (basisHull (fullFilledBasis α u η ζ ε hsg) j) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  let b := fullFilledBasis α u η ζ ε hsg
  change x∈interior (basisHull b i) at hx
  have hp (a : Fin 3) : 0<(b i).coord a x := by
    have h := hx
    rw [basisHull,AffineBasis.interior_convexHull] at h
    exact h a
  have hs : range (b i) ⊆ range (b j) := by
    rintro z ⟨a,rfl⟩
    exact positiveSupport_vertices_mem b (fullFilledBasis_inter α u η ζ ε hsg) i j
      (interior_subset hx) hy a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp a⟩)
  change range (fullFilledBasis α u η ζ ε hsg i) ⊆ range (fullFilledBasis α u η ζ ε hsg j) at hs
  rw [fullFilledBasis_range,fullFilledBasis_range] at hs
  have hl : fullLabels i ⊆ fullLabels j := by
    intro a ha
    obtain ⟨q,hq,heq⟩ := hs ⟨a,ha,rfl⟩
    have h := euclideanFullVertex_injective α u η ζ ε hsg heq
    rwa [← h]
  exact hne ((fullLabels_subset_iff i j).mp hl)

/-- Actual open domain equality, with closed children removed. No
assertion of a crack-filling operation for a supplied domain. -/
theorem actualPlanarFrame_open_eq :
    (basisUnionOpen (frameBasis α u η ζ ε hsg) : Set (E 2)) =
      (basisUnionOpen (fullFilledBasis α u η ζ ε hsg) : Set (E 2)) \
        (basisUnion (childCapBasis α u η ζ ε hsg 0) ∪
          basisUnion (childCapBasis α u η ζ ε hsg 1)) := by
  let F := basisUnion (frameBasis α u η ζ ε hsg)
  let C₀ := basisUnion (childCapBasis α u η ζ ε hsg 0)
  let C₁ := basisUnion (childCapBasis α u η ζ ε hsg 1)
  let P := basisUnion (fullFilledBasis α u η ζ ε hsg)
  have hsplit : P=F∪C₀∪C₁ := filledBasis_cover_split α u η ζ ε hsg
  have havoid (c : Fin 2) : Disjoint (interior F) (basisUnion (childCapBasis α u η ζ ε hsg c)) := by
    apply Set.disjoint_left.mpr
    intro x hx hc
    obtain ⟨i,hi⟩ := mem_iUnion.mp hc
    have hcl : x∈closure (interior (basisHull (childCapBasis α u η ζ ε hsg c) i)) := by
      rwa [basisHull_regular]
    obtain ⟨y,hyF,hyC⟩ := mem_closure_iff.1 hcl (interior F) isOpen_interior hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (interior_subset hyF)
    have hne : capIndex c i ≠ frameIndex j := by
      intro he; have := congrArg Fin.val he
      simp [capIndex,frameIndex] at this; omega
    exact Set.disjoint_left.mp (filled_cell_interior_disjoint α u η ζ ε hsg (capIndex c i) (frameIndex j) hne) hyC hj
  change interior F = interior P \ (C₀∪C₁)
  apply Subset.antisymm
  · intro x hx
    refine ⟨interior_mono (by rw [hsplit]; exact subset_union_left.trans subset_union_left) hx,?_⟩
    rintro (h|h)
    · exact Set.disjoint_left.mp (havoid 0) hx h
    · exact Set.disjoint_left.mp (havoid 1) hx h
  · apply interior_maximal _ (isOpen_interior.sdiff ((basisUnion_closed _).union (basisUnion_closed _)))
    rintro x ⟨hx,hnot⟩
    have hP := interior_subset hx
    rw [hsplit] at hP
    rcases hP with (h|h)|h
    · exact h
    · exact (hnot (Or.inl h)).elim
    · exact (hnot (Or.inr h)).elim

end RitzPk.PlanarGeometry
