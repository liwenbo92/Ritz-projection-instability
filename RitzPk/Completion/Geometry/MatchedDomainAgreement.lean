import RitzPk.Completion.Geometry.MatchedGraphSides

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Matched
open RitzMain.Analysis.Sobolev Set
open scoped Topology

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def TwoSidedBoundaryChart.map {S : Set (E d)} {z : E d}
    (C : TwoSidedBoundaryChart S z) (Z : E d ≃ₜ E d) :
    TwoSidedBoundaryChart (Z '' S) (Z z) where
  neighborhood := Z '' C.neighborhood
  insideSide := Z '' C.insideSide
  outsideSide := Z '' C.outsideSide
  boundarySlice := Z '' C.boundarySlice
  neighborhood_open := Z.isOpenMap _ C.neighborhood_open
  center_mem := mem_image_of_mem Z C.center_mem
  center_boundary := mem_image_of_mem Z C.center_boundary
  cover := by rw [C.cover,Set.image_union,Set.image_union]
  inside_preconnected := C.inside_preconnected.image Z Z.continuous.continuousOn
  outside_preconnected := C.outside_preconnected.image Z Z.continuous.continuousOn
  inside := Set.image_mono C.inside
  outside := by
    rintro y ⟨x,hx,rfl⟩ hycl
    have hyimage : Z x ∈ Z '' closure S := by
      rw [Z.image_closure]
      exact hycl
    obtain ⟨w,hw,he⟩ := hyimage
    have hwx : w=x := Z.injective he
    exact C.outside hx (hwx ▸ hw)
  boundary := by
    rintro y ⟨x,hx,rfl⟩
    rw [← Z.image_frontier]
    exact mem_image_of_mem Z (C.boundary hx)

/-- The full common-frontier uniqueness result from actual local chart
regions. Boundedness fixes the exterior label; regular openness prevents
an interior slit from being mistaken for a one-sided target. -/
theorem bounded_domain_eq_of_two_sided_charts (hd : 2 ≤ d)
    (Ω U : TopologicalSpace.Opens (E d))
    (hΩbound : Bornology.IsBounded (Ω : Set (E d)))
    (hUbound : Bornology.IsBounded (U : Set (E d)))
    (hUregular : interior (closure (U : Set (E d)))=(U : Set (E d)))
    (hfront : frontier (Ω : Set (E d))=frontier (U : Set (E d)))
    (hcharts : ∀ z ∈ frontier (Ω : Set (E d)),
      Nonempty (TwoSidedBoundaryChart (Ω : Set (E d)) z)) :
    (Ω : Set (E d))=(U : Set (E d)) := by
  apply domain_eq_of_local_side_alternatives Ω U hfront _
    (bounded_common_exterior hd hΩbound hUbound)
  intro z hz
  obtain ⟨C⟩ := hcharts z hz
  have hFU : C.boundarySlice ⊆ frontier (U : Set (E d)) := by
    rw [← hfront]
    exact C.boundary
  have hAavoid : ∀ x ∈ C.insideSide, x ∉ frontier (U : Set (E d)) := by
    intro x hx hxF
    rw [← hfront,Ω.isOpen.frontier_eq] at hxF
    exact hxF.2 (C.inside hx)
  have hBavoid : ∀ x ∈ C.outsideSide, x ∉ frontier (U : Set (E d)) := by
    intro x hx hxF
    rw [← hfront] at hxF
    exact C.outside hx (frontier_subset_closure hxF)
  have hpat := local_membership_alternatives Ω U hUregular C.neighborhood_open
    C.center_mem C.center_boundary C.cover C.boundary hFU
    C.inside_preconnected C.outside_preconnected hAavoid hBavoid C.inside C.outside
  refine ⟨C.neighborhood,C.neighborhood_open,C.center_mem,?_⟩
  rcases hpat with hsame | hopposite
  · exact Or.inl (fun y hy => hsame y hy.1)
  · right
    intro y hy
    exact hopposite y ⟨hy.1,fun hyF => hy.2 (C.boundary hyF)⟩

/-- The boundary extension Z agrees with the given Y on the complete
original frontier. The actual target identity follows from the original
presentations, not from a new domain-image or coorientation assumption. -/
theorem extension_actual_domain_image (hd : 2 ≤ d)
    (P : BoundaryPresentation Ω q)
    (U : TopologicalSpace.Opens (E d)) (Q : BoundaryPresentation U 1)
    (Y Z : E d ≃ₜ E d)
    (hY : Y '' (Ω : Set (E d))=(U : Set (E d)))
    (heq : ∀ x ∈ frontier (Ω : Set (E d)), Z x=Y x) :
    Z '' (Ω : Set (E d))=(U : Set (E d)) := by
  let V : TopologicalSpace.Opens (E d) :=
    ⟨Z '' (Ω : Set (E d)),Z.isOpenMap _ Ω.isOpen⟩
  have hcompact : IsCompact (closure (Ω : Set (E d))) := by
    rw [P.realization.mesh.cover]
    exact isCompact_iUnion (fun i => (P.realization.mesh.T i).compactCell)
  have hVbound : Bornology.IsBounded (V : Set (E d)) :=
    (hcompact.image Z.continuous).isBounded.subset (Set.image_mono subset_closure)
  have hfront : frontier (V : Set (E d))=frontier (U : Set (E d)) := by
    change frontier (Z '' (Ω : Set (E d)))=frontier (U : Set (E d))
    rw [← Z.image_frontier]
    exact extension_boundary_image Y Z hY heq
  apply bounded_domain_eq_of_two_sided_charts hd V U hVbound
    Q.realization.mesh.bounded Q.realization.regularOpen.symm hfront
  intro z hz
  change z ∈ frontier (Z '' (Ω : Set (E d))) at hz
  rw [← Z.image_frontier] at hz
  obtain ⟨x,hx,rfl⟩ := hz
  obtain ⟨C⟩ := twoSidedBoundaryChart_exists Ω P.oneSided hx
  exact ⟨C.map Z⟩

/-- A full original-premise producer for the ambient comparison used by
P11. Every constant and the boundary anchor precede U, Q, Y and b. The
target image and inverse bound are constructed outputs; the possibly
large translation Y(a)-a is retained in the value estimate. -/
theorem exists_matched_boundary_extension (hd : 2 ≤ d)
    (P : BoundaryPresentation Ω q) :
    ∃ (a : E d) (C D ε : ℝ), a ∈ frontier (Ω : Set (E d)) ∧
      1 ≤ C ∧ 0 < D ∧ 0 < ε ∧
      ∀ (U : TopologicalSpace.Opens (E d)) (Q : BoundaryPresentation U 1)
        (Y : E d ≃ₜ E d) (b : ℝ), 0 ≤ b → b < ε →
        Y '' (Ω : Set (E d))=(U : Set (E d)) →
        (∀ x ∈ frontier (Ω : Set (E d)), ∀ y ∈ frontier (Ω : Set (E d)),
          dist (Y x-x) (Y y-y) ≤ b*dist x y) →
        ∃ Z : E d ≃ₜ E d,
          Z '' (Ω : Set (E d))=(U : Set (E d)) ∧
          (∀ x ∈ frontier (Ω : Set (E d)), Z x=Y x) ∧
          (∀ x, dist (Z x) ((Y a-a)+x) ≤ D*b) ∧
          (∀ x y, dist (Z x-x) (Z y-y) ≤ C*b*dist x y) ∧
          (∀ x y, dist (Z.symm x) (Z.symm y) ≤ 2*dist x y) := by
  classical
  let i : Fin P.count := ⟨0,P.count_pos⟩
  have hface : (P.face i).Nonempty := by
    apply Finset.card_pos.mp
    rw [P.facet i]
    omega
  obtain ⟨j,hj⟩ := hface
  let a : E d := (P.realization.mesh.T (P.cell i)).forward
    (P.realization.mesh.vertices (P.cell i) j)
  have ha : a ∈ frontier (Ω : Set (E d)) := by
    rw [← P.cover]
    apply mem_iUnion.mpr
    refine ⟨i,P.realization.mesh.vertices (P.cell i) j,?_,rfl⟩
    exact subset_convexHull ℝ _ (mem_image_of_mem _ hj)
  have hbound : Bornology.IsBounded (frontier (Ω : Set (E d))) :=
    P.realization.mesh.bounded.closure.subset frontier_subset_closure
  obtain ⟨C,D,ε,hC,hD,hε,hext⟩ :=
    exists_translated_extension hd (frontier (Ω : Set (E d))) hbound a ha
  refine ⟨a,C,D,ε,ha,hC,hD,hε,?_⟩
  intro U Q Y b hb hbε hY hres
  obtain ⟨Z,hZe,hZv,hZr,hZi⟩ := hext Y b hb hbε hres
  exact ⟨Z,extension_actual_domain_image hd P U Q Y Z hY hZe,hZe,hZv,hZr,hZi⟩

end RitzPk.Completion.Geometry.Matched
