import RitzPk.Geometry.PhysicalMeshJoin

noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar Set
open scoped Classical BigOperators
variable {d : ℕ}
namespace PhysicalFrameGeometry
variable (G : PhysicalFrameGeometry d)

/-- Actual completed cores, with the same whole boundary triangulation
as the ordinary filled-parent cap. -/
def CoreMesh := {M : BoundaryFittedMesh G.parent // traceFaceSets M G.Boundary = traceFaceSets G.capMesh G.Boundary}

def childDomain (i : Fin G.count) := (G.child i).imageOpen G.parent

theorem child_closure (i : Fin G.count) : closure (G.childDomain i : Set (E d)) =
    (G.child i).apply '' closure (G.parent : Set (E d)) := ((G.child i).homeomorph.image_closure _).symm

theorem child_frontier (i : Fin G.count) : frontier (G.childDomain i : Set (E d)) =
    (G.child i).apply '' G.Boundary := ((G.child i).homeomorph.image_frontier _).symm

theorem frame_subset_parent : (G.frame : Set (E d)) ⊆ G.parent := by rw [G.frameEq]; exact sdiff_subset

theorem child_closure_subset_parent (i : Fin G.count) : closure (G.childDomain i : Set (E d)) ⊆ G.parent := by
  rw [G.child_closure]; exact G.childInterior i

theorem frame_closure_child_inter (i : Fin G.count) : closure (G.frame : Set (E d)) ∩ closure (G.childDomain i : Set (E d)) ⊆
    frontier (G.childDomain i : Set (E d)) := by
  intro x hx
  have hdis : (G.frame : Set (E d)) ⊆ (G.childDomain i : Set (E d))ᶜ := by
    intro y hy hy'
    have h := G.frameEq ▸ hy
    exact h.2 (mem_iUnion.mpr ⟨i,(G.child_closure i) ▸ subset_closure hy'⟩)
  have hn := closure_minimal hdis (G.childDomain i).isOpen.isClosed_compl hx.1
  change x ∈ closure (G.childDomain i : Set (E d)) \ interior (G.childDomain i : Set (E d))
  exact ⟨hx.2,by simpa [(G.childDomain i).isOpen.interior_eq] using hn⟩

/-- The literal frame/child join follows from the source's matching
whole trace meshes. No assumption of desired cross-face identities. -/
theorem frame_child_cross (M : G.CoreMesh) (i : Fin G.count)
    (s : Finset (E d)) (hs : s ∈ G.frameMesh.complex.faces)
    (t : Finset (E d)) (ht : t ∈ ((G.child i).meshImage M.val).complex.faces) :
    convexHull ℝ (s : Set (E d)) ∩ convexHull ℝ (t : Set (E d)) = convexHull ℝ ((s : Set (E d)) ∩ (t : Set (E d))) := by
  let N := (G.child i).meshImage M.val
  let B := hullRestrictedComplex N.complex (frontier (G.childDomain i : Set (E d)))
  have htrace : traceFaceSets G.frameMesh (frontier (G.childDomain i : Set (E d))) = traceFaceSets N (frontier (G.childDomain i : Set (E d))) := by
    rw [G.child_frontier,G.childMatch,ChildSimilarity.traceFaceSets_image,M.property]
  have he := hullRestricted_eq_of_traceFaceSets G.frameMesh N _ htrace
  have hBF : B ≤ G.frameMesh.complex := by rw [show B = hullRestrictedComplex G.frameMesh.complex _ from he.symm]; exact hullRestricted_le _ _
  have hBN : B ≤ N.complex := hullRestricted_le _ _
  have hcov : G.frameMesh.complex.space ∩ N.complex.space ⊆ B.space := by
    rw [G.frameMesh.carrier_eq,N.carrier_eq]
    change _ ⊆ (hullRestrictedComplex N.complex (frontier ((G.child i).imageOpen G.parent : Set (E d)))).space
    rw [hullBoundary_space N]
    exact G.frame_closure_child_inter i
  exact cross_of_common_subcomplex G.frameMesh.complex N.complex B hBF hBN hcov hs ht

def coreComponentOpen : Option (Fin G.count) → TopologicalSpace.Opens (E d)
  | none => G.frame
  | some i => G.childDomain i

def coreComponentMesh (M : G.CoreMesh) : (i : Option (Fin G.count)) → BoundaryFittedMesh (G.coreComponentOpen i)
  | none => G.frameMesh
  | some i => (G.child i).meshImage M.val

theorem coreComponent_subset (i : Option (Fin G.count)) : (G.coreComponentOpen i : Set (E d)) ⊆ G.parent := by
  cases i with
  | none => exact G.frame_subset_parent
  | some i => exact subset_closure.trans (G.child_closure_subset_parent i)

theorem coreComponent_cover : (⋃ i : Option (Fin G.count), closure (G.coreComponentOpen i : Set (E d))) = closure (G.parent : Set (E d)) := by
  apply Subset.antisymm
  · exact iUnion_subset (fun i => closure_mono (G.coreComponent_subset i))
  · apply closure_minimal _ (isClosed_iUnion_of_finite (fun _ => isClosed_closure))
    intro x hx
    by_cases h : ∃ i : Fin G.count, x ∈ closure (G.childDomain i : Set (E d))
    · obtain ⟨i,hi⟩ := h; exact mem_iUnion.mpr ⟨some i,hi⟩
    · have hframe : x ∈ (G.frame : Set (E d)) := by
        rw [G.frameEq]; refine ⟨hx,?_⟩
        intro hm; obtain ⟨i,hi⟩ := mem_iUnion.mp hm
        exact h ⟨i,(G.child_closure i).symm ▸ hi⟩
      exact mem_iUnion.mpr ⟨none,subset_closure hframe⟩

theorem coreComponent_cross (M : G.CoreMesh) (i j : Option (Fin G.count)) (hne : i ≠ j)
    (s : Finset (E d)) (hs : s ∈ (G.coreComponentMesh M i).complex.faces)
    (t : Finset (E d)) (ht : t ∈ (G.coreComponentMesh M j).complex.faces) :
    convexHull ℝ (s : Set (E d)) ∩ convexHull ℝ (t : Set (E d)) ⊆ convexHull ℝ ((s : Set (E d)) ∩ (t : Set (E d))) := by
  cases i with
  | none =>
    cases j with
    | none => exact (hne rfl).elim
    | some j => exact (G.frame_child_cross M j s hs t ht).subset
  | some i =>
    cases j with
    | none =>
      intro x hx
      have h := (G.frame_child_cross M i t ht s hs).subset ⟨hx.2,hx.1⟩
      simpa only [inter_comm] using h
    | some j =>
      have hij : i ≠ j := fun h => hne (congrArg some h)
      intro x hx
      have hi : x ∈ ((G.child i).meshImage M.val).complex.space := _root_.Geometry.SimplicialComplex.convexHull_subset_space hs hx.1
      have hj : x ∈ ((G.child j).meshImage M.val).complex.space := _root_.Geometry.SimplicialComplex.convexHull_subset_space ht hx.2
      rw [((G.child i).meshImage M.val).carrier_eq] at hi
      rw [((G.child j).meshImage M.val).carrier_eq] at hj
      change x ∈ closure (G.childDomain i : Set (E d)) at hi
      change x ∈ closure (G.childDomain j : Set (E d)) at hj
      rw [G.child_closure i] at hi
      rw [G.child_closure j] at hj
      exact (Set.disjoint_left.mp (G.childDisjoint hij) hi hj).elim

theorem coreComponent_boundary (M : G.CoreMesh) (x : E d) (hx : x ∈ G.Boundary) :
    ∃ i : Option (Fin G.count), ∃ s, s ∈ (G.coreComponentMesh M i).complex.faces ∧
      x ∈ convexHull ℝ (s : Set (E d)) ∧ convexHull ℝ (s : Set (E d)) ⊆ G.Boundary := by
  obtain ⟨s,hs,hxs,hB⟩ := G.rootFaceCover ⟨x,hx⟩
  exact ⟨none,s,hs,hxs,hB⟩

/-- The next actual finite affine mesh, constructed from the previous
filled core, not a symbolic tree of quotient trace vectors. -/
def coreStepMesh (M : G.CoreMesh) : BoundaryFittedMesh G.parent :=
  joinFiniteMesh G.parent G.coreComponentOpen (G.coreComponentMesh M) G.coreComponent_subset G.coreComponent_cover
    (G.coreComponent_cross M) (G.coreComponent_boundary M)

theorem coreStep_boundary (M : G.CoreMesh) : traceFaceSets (G.coreStepMesh M) G.Boundary = traceFaceSets G.capMesh G.Boundary := by
  rw [← G.rootMatch]
  ext S; constructor
  · rintro ⟨s,hs,rfl,hB⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hs
    cases i with
    | none => exact ⟨s,hi,rfl,hB⟩
    | some i =>
      obtain ⟨x,hx⟩ := _root_.Geometry.SimplicialComplex.nonempty_of_mem_faces hi
      have hx' := subset_convexHull ℝ (s : Set (E d)) hx
      have hspace : x ∈ ((G.child i).meshImage M.val).complex.space := _root_.Geometry.SimplicialComplex.convexHull_subset_space hi hx'
      rw [((G.child i).meshImage M.val).carrier_eq] at hspace
      have hp := G.child_closure_subset_parent i hspace
      have hf := hB hx'
      change x ∈ closure (G.parent : Set (E d)) \ interior (G.parent : Set (E d)) at hf
      exact (hf.2 (by simpa [G.parent.isOpen.interior_eq] using hp)).elim
  · rintro ⟨s,hs,rfl,hB⟩
    exact ⟨s,mem_iUnion.mpr ⟨none,hs⟩,rfl,hB⟩

def coreStep (M : G.CoreMesh) : G.CoreMesh := ⟨G.coreStepMesh M,G.coreStep_boundary M⟩

/-- Actual arbitrary-depth physical core. Depth zero is the genuine
ordinary cap and the entire original boundary is invariant at every
finite depth. -/
def finiteCore : ℕ → G.CoreMesh
  | 0 => ⟨G.capMesh,rfl⟩
  | n+1 => G.coreStep (finiteCore n)

@[simp] theorem finiteCore_boundary (n : ℕ) : traceFaceSets (G.finiteCore n).val G.Boundary = traceFaceSets G.capMesh G.Boundary :=
  (G.finiteCore n).property

/-- Every full core cell at a successor is literally a frame top cell or
an affine image of a previous full core cell. This is the basis for the
shape and minimum-scale induction, not merely cardinal recursion. -/
theorem finiteCore_topFace_succ (n : ℕ) (s : simplicialTopCells (G.finiteCore (n+1)).val.complex) :
    (∃ t : simplicialTopCells G.frameMesh.complex, t.val = s.val) ∨
    ∃ i : Fin G.count, ∃ t : simplicialTopCells (G.finiteCore n).val.complex,
      s.val = t.val.image (G.child i).affineMap := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp s.property.1
  cases i with
  | none => exact Or.inl ⟨⟨s.val,hi,s.property.2⟩,rfl⟩
  | some i =>
    obtain ⟨t,ht,he⟩ := (simplicialComplexAffineImage_mem_faces _ (G.child i).affineMap (G.child i).injective s.val).mp hi
    have hc := s.property.2
    have hcard : t.card = d+1 := by
      letI : DecidableEq (E d) := fun a b => Classical.propDecidable (a = b)
      rw [he] at hc
      exact (Finset.card_image_of_injective t (show Function.Injective (G.child i).affineMap from (G.child i).injective)).symm.trans hc
    refine Or.inr ⟨i,⟨t,ht,hcard⟩,?_⟩
    rw [he]; ext x; simp only [Finset.mem_image]

-- Collar uses the same whole-hull boundary complex and the same finite
-- join; no interior source/cap faces are modified when adding it.
theorem core_collar_cross (M : G.CoreMesh) (s t : Finset (E d)) (hs : s ∈ M.val.complex.faces)
    (ht : t ∈ G.collarMesh.complex.faces) : convexHull ℝ (s : Set (E d)) ∩ convexHull ℝ (t : Set (E d)) =
      convexHull ℝ ((s : Set (E d)) ∩ (t : Set (E d))) := by
  let B := hullRestrictedComplex M.val.complex G.Boundary
  have he : traceFaceSets M.val G.Boundary = traceFaceSets G.collarMesh G.Boundary := M.property.trans G.collarMatch.symm
  have he' := hullRestricted_eq_of_traceFaceSets M.val G.collarMesh _ he
  have hB1 : B ≤ M.val.complex := hullRestricted_le _ _
  have hB2 : B ≤ G.collarMesh.complex := by rw [show B = hullRestrictedComplex G.collarMesh.complex _ from he']; exact hullRestricted_le _ _
  have hcov : M.val.complex.space ∩ G.collarMesh.complex.space ⊆ B.space := by
    rw [M.val.carrier_eq,G.collarMesh.carrier_eq,hullBoundary_space M.val]
    intro x hx
    have hsub : (G.collar : Set (E d)) ⊆ (G.parent : Set (E d))ᶜ := by
      rw [G.collarEq]; intro y hy hyp; exact hy.2 (subset_closure hyp)
    have hn := closure_minimal hsub G.parent.isOpen.isClosed_compl hx.2
    change x ∈ closure (G.parent : Set (E d)) \ interior (G.parent : Set (E d))
    exact ⟨hx.1,by simpa [G.parent.isOpen.interior_eq] using hn⟩
  exact cross_of_common_subcomplex M.val.complex G.collarMesh.complex B hB1 hB2 hcov hs ht

def outerComponentOpen : Bool → TopologicalSpace.Opens (E d)
  | false => G.parent
  | true => G.collar

def outerComponentMesh (M : G.CoreMesh) : (i : Bool) → BoundaryFittedMesh (G.outerComponentOpen i)
  | false => M.val
  | true => G.collarMesh

theorem outerComponent_subset (i : Bool) : (G.outerComponentOpen i : Set (E d)) ⊆ G.outer := by
  cases i
  · exact subset_closure.trans G.parentCompactInOuter
  · change (G.collar : Set (E d)) ⊆ G.outer; rw [G.collarEq]; exact sdiff_subset

theorem outerComponent_cover : (⋃ i : Bool, closure (G.outerComponentOpen i : Set (E d))) = closure (G.outer : Set (E d)) := by
  apply Subset.antisymm (iUnion_subset (fun i => closure_mono (G.outerComponent_subset i)))
  apply closure_minimal _ (isClosed_iUnion_of_finite (fun _ => isClosed_closure))
  intro x hx; by_cases h : x ∈ closure (G.parent : Set (E d))
  · exact mem_iUnion.mpr ⟨false,h⟩
  · have hc : x ∈ (G.collar : Set (E d)) := by rw [G.collarEq]; exact ⟨hx,h⟩
    exact mem_iUnion.mpr ⟨true,subset_closure hc⟩

theorem outerComponent_cross (M : G.CoreMesh) (i j : Bool) (hne : i ≠ j)
    (s : Finset (E d)) (hs : s ∈ (G.outerComponentMesh M i).complex.faces)
    (t : Finset (E d)) (ht : t ∈ (G.outerComponentMesh M j).complex.faces) :
    convexHull ℝ (s : Set (E d)) ∩ convexHull ℝ (t : Set (E d)) ⊆ convexHull ℝ ((s : Set (E d)) ∩ (t : Set (E d))) := by
  cases i <;> cases j
  · exact (hne rfl).elim
  · exact (G.core_collar_cross M s t hs ht).subset
  · intro x hx; have h := (G.core_collar_cross M t s ht hs).subset ⟨hx.2,hx.1⟩; simpa only [inter_comm] using h
  · exact (hne rfl).elim

/-- Each actual outer boundary point belongs to a whole collar boundary
face in the outer boundary. Intersect the collar boundary face with a
full face of the original outer-boundary triangulation would be too
weak. The genuine collar construction supplies the whole-face outer
cover (the source requires the whole fixed outer facets). -/
def OuterBoundaryCover : Prop := ∀ x ∈ frontier (G.outer : Set (E d)),
  ∃ s ∈ G.collarMesh.complex.faces, x ∈ convexHull ℝ (s : Set (E d)) ∧ convexHull ℝ (s : Set (E d)) ⊆ frontier (G.outer : Set (E d))

def completedPhysicalMesh (hb : G.OuterBoundaryCover) (n : ℕ) : BoundaryFittedMesh G.outer :=
  joinFiniteMesh G.outer G.outerComponentOpen (G.outerComponentMesh (G.finiteCore n))
    G.outerComponent_subset G.outerComponent_cover (G.outerComponent_cross _) (by
      intro x hx; obtain ⟨s,hs,hxs,hB⟩ := hb x hx; exact ⟨true,s,hs,hxs,hB⟩)
/-- A whole collar face containing an outer boundary point cannot reach
the strictly interior parent boundary: its convex hull is preconnected,
whereas the two closed boundary parts are disjoint. Thus the extra
outer-cover premise in the generic join is discharged from G itself. -/
theorem outerBoundaryCover_proved : G.OuterBoundaryCover := by
  intro x hx
  have hxcl : x ∈ closure (G.outer : Set (E d)) := frontier_subset_closure hx
  have hxout : x ∉ (G.outer : Set (E d)) := by
    change x ∈ closure (G.outer : Set (E d)) \ interior (G.outer : Set (E d)) at hx
    simpa [G.outer.isOpen.interior_eq] using hx.2
  have hxparent : x ∉ closure (G.parent : Set (E d)) := fun h => hxout (G.parentCompactInOuter h)
  have hxc : x ∈ closure (G.collar : Set (E d)) := by
    rw [← G.outerComponent_cover] at hxcl
    obtain ⟨i,hi⟩ := mem_iUnion.mp hxcl
    cases i
    · exact (hxparent hi).elim
    · exact hi
  have hxf : x ∈ frontier (G.collar : Set (E d)) := by
    change x ∈ closure (G.collar : Set (E d)) \ interior (G.collar : Set (E d))
    exact ⟨hxc,fun hi => hxout (G.outerComponent_subset true (interior_subset hi))⟩
  obtain ⟨s,hs,hxs,hS⟩ := G.collarMesh.boundary_fit x hxf
  let A := convexHull ℝ (s : Set (E d))
  have hcover : A ⊆ frontier (G.outer : Set (E d)) ∪ closure (G.parent : Set (E d)) := by
    intro y hy
    have hfy := hS hy
    have hycl : y ∈ closure (G.outer : Set (E d)) := closure_mono (G.outerComponent_subset true) (frontier_subset_closure hfy)
    by_cases h : y ∈ closure (G.parent : Set (E d))
    · exact Or.inr h
    · left
      change y ∈ closure (G.outer : Set (E d)) \ interior (G.outer : Set (E d))
      refine ⟨hycl,?_⟩
      intro hy'
      have hc : y ∈ (G.collar : Set (E d)) := by rw [G.collarEq]; exact ⟨interior_subset hy',h⟩
      change y ∈ closure (G.collar : Set (E d)) \ interior (G.collar : Set (E d)) at hfy
      exact hfy.2 (by simpa [G.collar.isOpen.interior_eq] using hc)
  refine ⟨s,hs,hxs,?_⟩
  intro y hy
  rcases hcover hy with hf | hp
  · exact hf
  · have hpconn : IsPreconnected A := (convex_convexHull ℝ _).isPreconnected
    obtain ⟨z,hz,hzF,hzP⟩ := isPreconnected_closed_iff.mp hpconn
      (frontier (G.outer : Set (E d))) (closure (G.parent : Set (E d)))
      isClosed_frontier isClosed_closure hcover ⟨x,hxs,hx⟩ ⟨y,hy,hp⟩
    change z ∈ closure (G.outer : Set (E d)) \ interior (G.outer : Set (E d)) at hzF
    exact (hzF.2 (by simpa [G.outer.isOpen.interior_eq] using G.parentCompactInOuter hzP)).elim

/-- Actual completed mesh at every depth, with no additional cover
assumption beyond the frozen physical geometry. -/
def completedMesh (n : ℕ) : BoundaryFittedMesh G.outer := G.completedPhysicalMesh G.outerBoundaryCover_proved n

theorem completedMesh_boundary (n : ℕ) :
    traceFaceSets (G.completedMesh n) (frontier (G.outer : Set (E d))) =
      traceFaceSets G.collarMesh (frontier (G.outer : Set (E d))) := by
  ext A; constructor
  · rintro ⟨s,hs,rfl,hB⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hs
    cases i
    · obtain ⟨x,hx⟩ := _root_.Geometry.SimplicialComplex.nonempty_of_mem_faces hi
      have hx' := subset_convexHull ℝ (s : Set (E d)) hx
      have hmem : x ∈ (G.finiteCore n).val.complex.space := _root_.Geometry.SimplicialComplex.convexHull_subset_space hi hx'
      rw [(G.finiteCore n).val.carrier_eq] at hmem
      have hf := hB hx'
      change x ∈ closure (G.outer : Set (E d)) \ interior (G.outer : Set (E d)) at hf
      exact (hf.2 (by simpa [G.outer.isOpen.interior_eq] using G.parentCompactInOuter hmem)).elim
    · exact ⟨s,hi,rfl,hB⟩
  · rintro ⟨s,hs,rfl,hB⟩; exact ⟨s,mem_iUnion.mpr ⟨true,hs⟩,rfl,hB⟩

end PhysicalFrameGeometry
end RitzPk
