import RitzPk.Completion.Geometry.PrismGluing
import RitzPk.Completion.Geometry.PrismLipCover
import RitzPk.Completion.Core.CompatibleNodalError
import RitzPk.Completion.Public.RegularReconstruction

/-!
# A boundary correction with no mass denominator

For each marked vertex a of a cell, collapse every unmarked vertex
onto a. Apply the nodal residual at the collapsed point and weight by
the original coordinate of a. The weight is never divided by the sum
of the marked weights. A finite succession of such steps handles all the
original facets, including cells touching several facets.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.BoundaryProjection
open RitzMain.Analysis.Sobolev RitzMain.Geometry.AffineInterpolation
open Set Metric CompatibleNodal Public
open scoped Classical NNReal BigOperators

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} (M : MappedMesh Ω)
  (U : Set (E d)) (e : Fin M.n → E d → E d)

def marked (i : Fin M.n) : Finset (Fin (d+1)) :=
  Finset.univ.filter (fun a => physicalVertex M i a ∈ U)

theorem mem_marked (i : Fin M.n) (a : Fin (d+1)) :
    a ∈ marked M U i ↔ physicalVertex M i a ∈ U := by
  simp only [marked,Finset.mem_filter,Finset.mem_univ,true_and]

def project (i : Fin M.n) (a : Fin (d+1)) : E d →ᵃ[ℝ] E d :=
  nodal (referenceBasis M i) (fun c => if c ∈ marked M U i then M.vertices i c else M.vertices i a)

theorem project_vertex (i : Fin M.n) (a c : Fin (d+1)) :
    project M U i a (M.vertices i c) =
      if c ∈ marked M U i then M.vertices i c else M.vertices i a :=
  nodal_vertex (referenceBasis M i) _ c

theorem into_face (i : Fin M.n) {s : Finset (Fin (d+1))} {a : Fin (d+1)} (ha : a ∈ s) :
    MapsTo (project M U i a) (M.referenceFace i s) (M.referenceFace i s) := by
  intro x hx
  suffices hp : project M U i a '' M.referenceFace i s ⊆ M.referenceFace i s from hp ⟨x,hx,rfl⟩
  unfold MappedMesh.referenceFace
  rw [AffineMap.image_convexHull]
  apply convexHull_mono
  rintro _ ⟨_,⟨c,hc,rfl⟩,rfl⟩
  rw [project_vertex]
  split
  · exact mem_image_of_mem _ hc
  · exact mem_image_of_mem _ ha

theorem into_marked (i : Fin M.n) {a : Fin (d+1)} (ha : a ∈ marked M U i) :
    MapsTo (project M U i a) (M.T i).refCell (M.referenceFace i (marked M U i)) := by
  intro x hx
  suffices hp : project M U i a '' (M.T i).refCell ⊆ M.referenceFace i (marked M U i) from hp ⟨x,hx,rfl⟩
  unfold MappedMesh.referenceFace
  rw [M.refSimplex,AffineMap.image_convexHull]
  apply convexHull_mono
  rintro _ ⟨_,⟨c,rfl⟩,rfl⟩
  rw [project_vertex]
  split
  next hc => exact mem_image_of_mem _ hc
  next => exact mem_image_of_mem _ ha

theorem project_fixed (i : Fin M.n) (a : Fin (d+1)) :
    EqOn (project M U i a) (AffineMap.id ℝ (E d)) (M.referenceFace i (marked M U i)) := by
  apply (AffineMap.eqOn_affineSpan ?_).mono (convexHull_subset_affineSpan _)
  rintro _ ⟨c,hc,rfl⟩
  rw [project_vertex,if_pos (show c ∈ marked M U i from hc),AffineMap.id_apply]

def error (i : Fin M.n) (x : E d) : E d :=
  Prism.referenceSecant M i x - (M.T i).forward x

def datum (i : Fin M.n) (x : E d) (a : Fin (d+1)) : E d :=
  if a ∈ marked M U i then e i (project M U i a x) else 0

def correction (i : Fin M.n) (x : E d) : E d :=
  nodal (referenceBasis M i) (datum M U e i x) x

def shift (i : Fin M.n) (x : E d) : E d :=
  e i x - correction M U e i x

theorem correction_sum (i : Fin M.n) (x : E d) :
    correction M U e i x = ∑ a ∈ marked M U i,
      (referenceBasis M i).coord a x • e i (project M U i a x) := by
  rw [correction,nodal_apply]
  unfold datum
  simp only [marked,Finset.mem_filter,Finset.mem_univ,true_and,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp

theorem shift_boundary_face (i : Fin M.n) {s : Finset (Fin (d+1))}
    (hs : M.physicalFace i s ⊆ U) {x : E d}
    (hx : x ∈ M.referenceFace i s) : shift M U e i x = 0 := by
  have hm : s ⊆ marked M U i := by
    intro a ha
    apply (mem_marked M U i a).mpr
    exact hs ⟨M.vertices i a,subset_convexHull ℝ _ (mem_image_of_mem _ ha),rfl⟩
  have hx' : x ∈ M.referenceFace i (marked M U i) :=
    (convexHull_mono (𝕜 := ℝ) (Set.image_mono (f := M.vertices i)
      (show (s : Set (Fin (d+1))) ⊆ ↑(marked M U i) from hm))) hx
  have he : EqOn (nodal (referenceBasis M i) (datum M U e i x))
      (AffineMap.const ℝ (E d) (e i x)) (M.referenceFace i s) := by
    apply (AffineMap.eqOn_affineSpan ?_).mono (convexHull_subset_affineSpan _)
    rintro _ ⟨a,ha,rfl⟩
    have h : project M U i a x = x := project_fixed M U i a hx'
    exact (nodal_vertex (referenceBasis M i) (datum M U e i x) a).trans (by
      rw [datum,if_pos (hm ha),h,AffineMap.const_apply])
  exact sub_eq_zero.mpr (he hx).symm

theorem preserve (i : Fin M.n) (s : Finset (Fin (d+1)))
    (hzero : ∀ x ∈ M.referenceFace i s, e i x = 0) {x : E d}
    (hx : x ∈ M.referenceFace i s) : shift M U e i x = 0 := by
  have he : EqOn (nodal (referenceBasis M i) (datum M U e i x))
      (AffineMap.const ℝ (E d) (0 : E d)) (M.referenceFace i s) := by
    apply (AffineMap.eqOn_affineSpan ?_).mono (convexHull_subset_affineSpan _)
    rintro _ ⟨a,ha,rfl⟩
    refine (nodal_vertex (referenceBasis M i) (datum M U e i x) a).trans ?_
    rw [AffineMap.const_apply,datum]
    split
    · exact hzero _ (into_face M U i (s := s) ha hx)
    · rfl
  exact sub_eq_zero.mpr ((hzero x hx).trans (he hx).symm)

theorem preserve_vertex (i : Fin M.n) (a : Fin (d+1)) (hz : e i (M.vertices i a) = 0) :
    shift M U e i (M.vertices i a) = 0 := by
  have he : correction M U e i (M.vertices i a) = datum M U e i (M.vertices i a) a :=
    nodal_vertex (referenceBasis M i) _ a
  rw [shift,he]
  by_cases ha : a ∈ marked M U i <;> simp [datum,project_vertex,ha,hz]

def Coherent : Prop :=
  ∀ {i j : Fin M.n} {s t : Finset (Fin (d+1))} {A : E d →ᵃ[ℝ] E d},
    BijOn A (M.referenceFace i s) (M.referenceFace j t) →
    EqOn ((M.T j).forward ∘ A) (M.T i).forward (M.referenceFace i s) →
      ∀ {x}, x ∈ M.referenceFace i s → e i x = e j (A x)

variable {i j : Fin M.n} {s t : Finset (Fin (d+1))} {A : E d →ᵃ[ℝ] E d}

theorem project_natural (hA : BijOn A (M.referenceFace i s) (M.referenceFace j t))
    (he : EqOn ((M.T j).forward ∘ A) (M.T i).forward (M.referenceFace i s))
    {a b : Fin (d+1)} (hab : A (M.vertices i a) = M.vertices j b) :
    EqOn (A.comp (project M U i a)) ((project M U j b).comp A) (M.referenceFace i s) := by
  apply (AffineMap.eqOn_affineSpan ?_).mono (convexHull_subset_affineSpan _)
  rintro _ ⟨c,hc,rfl⟩
  obtain ⟨b₁,_,hce,hv⟩ := Prism.shared_vertex M hA he c hc
  have hm : c ∈ marked M U i ↔ b₁ ∈ marked M U j := by
    rw [mem_marked,mem_marked,hv]
  rw [AffineMap.comp_apply,AffineMap.comp_apply,hce,project_vertex,project_vertex]
  by_cases h : c ∈ marked M U i
  · rw [if_pos h,if_pos (hm.mp h),hce]
  · rw [if_neg h,if_neg (mt hm.mpr h),hab]

theorem error_agree (hA : BijOn A (M.referenceFace i s) (M.referenceFace j t))
    (he : EqOn ((M.T j).forward ∘ A) (M.T i).forward (M.referenceFace i s))
    {x : E d} (hx : x ∈ M.referenceFace i s) : error M i x = error M j (A x) :=
  congrArg₂ (fun u v : E d => u-v) (Prism.referenceSecant_agree M hA he hx) (he hx).symm

theorem shift_agree (hco : Coherent M e) (hA : BijOn A (M.referenceFace i s) (M.referenceFace j t))
    (he : EqOn ((M.T j).forward ∘ A) (M.T i).forward (M.referenceFace i s))
    {x : E d} (hx : x ∈ M.referenceFace i s) : shift M U e i x = shift M U e j (A x) := by
  have hu : EqOn (nodal (referenceBasis M i) (datum M U e i x))
      ((nodal (referenceBasis M j) (datum M U e j (A x))).comp A) (M.referenceFace i s) := by
    apply (AffineMap.eqOn_affineSpan ?_).mono (convexHull_subset_affineSpan _)
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨b,_,hab,hv⟩ := Prism.shared_vertex M hA he a ha
    rw [AffineMap.comp_apply,hab]
    refine (nodal_vertex (referenceBasis M i) (datum M U e i x) a).trans
      (Eq.trans ?_ (nodal_vertex (referenceBasis M j) (datum M U e j (A x)) b).symm)
    have hm : a ∈ marked M U i ↔ b ∈ marked M U j := by
      rw [mem_marked,mem_marked,hv]
    unfold datum
    by_cases h : a ∈ marked M U i
    · have hh : A (project M U i a x) = project M U j b (A x) :=
        project_natural M U hA he hab hx
      rw [if_pos h,if_pos (hm.mp h),← hh]
      exact hco hA he (into_face M U i (s := s) ha hx)
    · rw [if_neg h,if_neg (mt hm.mpr h)]
  exact congrArg₂ (fun u v : E d => u-v) (hco hA he hx) (hu hx)

def displacement (x : E d) : E d :=
  if h : ∃ i, x ∈ (M.T i).cell then e h.choose ((M.T h.choose).inverse x) else 0

theorem displacement_cell (hco : Coherent M e) (hf : M.FaceToFace) (hc : M.CompatibleMaps)
    (i : Fin M.n) {x : E d} (hi : x ∈ (M.T i).cell) :
    displacement M e x = e i ((M.T i).inverse x) := by
  let h : ∃ j, x ∈ (M.T j).cell := ⟨i,hi⟩
  rw [displacement,dif_pos h]
  let j := h.choose
  have hx : x ∈ (M.T j).cell := h.choose_spec
  change e j ((M.T j).inverse x) = _
  by_cases hij : j = i
  · rw [hij]
  obtain ⟨s,t,hs,ht⟩ := hf j i hij
  obtain ⟨A,hA,he⟩ := hc j i hij s t hs.symm ht.symm
  have hface : x ∈ M.physicalFace j s := by rw [← hs]; exact ⟨hx,hi⟩
  obtain ⟨u,hu,hux⟩ := hface
  have hl : (M.T j).inverse x = u := by
    rw [← hux,(M.T j).leftInverse (referenceFace_subset M j s hu)]
  have hr : (M.T i).inverse x = A u := by
    have hh : (M.T i).forward (A u) = x := (he hu).trans hux
    rw [← hh,(M.T i).leftInverse (referenceFace_subset M i t (hA.mapsTo hu))]
  rw [hl,hr]
  exact hco hA he hu

theorem displacement_chart (hco : Coherent M e) (hf : M.FaceToFace) (hc : M.CompatibleMaps)
    (i : Fin M.n) {x : E d} (hx : x ∈ (M.T i).refCell) :
    displacement M e ((M.T i).forward x) = e i x := by
  rw [displacement_cell M e hco hf hc i ((M.T i).mapsForward hx),(M.T i).leftInverse hx]

theorem outside (hco : Coherent M e) (hf : M.FaceToFace) (hc : M.CompatibleMaps) (hb : M.BoundaryFitted)
    (hz : ∀ i, ∀ x ∈ (M.T i).refCell, (M.T i).forward x ∈ frontier (Ω : Set (E d)) → e i x = 0)
    (x : E d) (hx : x ∉ (Ω : Set (E d))) : displacement M e x = 0 := by
  by_cases h : x ∈ closure (Ω : Set (E d))
  · have hfront : x ∈ frontier (Ω : Set (E d)) := by
      rw [frontier,Ω.isOpen.interior_eq]
      exact ⟨h,hx⟩
    obtain ⟨i,s,⟨u,hu,rfl⟩,hs⟩ := hb x hfront
    rw [displacement_chart M e hco hf hc i (referenceFace_subset M i s hu)]
    exact hz i u (referenceFace_subset M i s hu) (hs ⟨u,hu,rfl⟩)
  · rw [M.cover,mem_iUnion] at h
    simp only [displacement,dif_neg h]

/-- A single closed cover of the ambient space includes the exterior.
This avoids a path bound on the open domain. -/
theorem global_bound (L : ℝ≥0) (R : FixedRealization Ω) (w : Fin R.mesh.n → E d → E d)
    (hco : Coherent R.mesh w)
    (hz : ∀ x ∉ (Ω : Set (E d)), displacement R.mesh w x = 0)
    (h : ∀ i, ∀ x ∈ (R.mesh.T i).cell, ∀ y ∈ (R.mesh.T i).cell,
      dist (w i ((R.mesh.T i).inverse x)) (w i ((R.mesh.T i).inverse y))
        ≤ (L : ℝ) * dist x y) :
    LipschitzWith L (displacement R.mesh w) := by
  let S : Option (Fin R.mesh.n) → Set (E d)
    | none => (Ω : Set (E d))ᶜ
    | some i => (R.mesh.T i).cell
  have hp (i : Option (Fin R.mesh.n)) : IsClosed (S i) := by
    cases i with
    | none => exact Ω.isOpen.isClosed_compl
    | some i => exact (R.mesh.T i).compactCell.isClosed
  have hu : (Set.univ : Set (E d)) ⊆ ⋃ i, S i := by
    intro x _
    by_cases hx : x ∈ (Ω : Set (E d))
    · have hx' := subset_closure hx
      rw [R.mesh.cover] at hx'
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
      exact mem_iUnion.mpr ⟨some i,hi⟩
    · exact mem_iUnion.mpr ⟨none,hx⟩
  have hl (i : Option (Fin R.mesh.n)) : LipschitzOnWith L (displacement R.mesh w) (S i) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    cases i with
    | none =>
      rw [hz x hx,
        hz y hy,dist_self]
      exact mul_nonneg L.coe_nonneg dist_nonneg
    | some i =>
      rw [displacement_cell R.mesh w hco R.faceToFace R.compatible i hx,
        displacement_cell R.mesh w hco R.faceToFace R.compatible i hy]
      simpa using h i x hx y hy
  exact lipschitzOnWith_univ.mp (Prism.lipschitzOnWith_of_convex_closed_cover
    S (displacement R.mesh w) (convex_univ : Convex ℝ (Set.univ : Set (E d))) hp hu hl)

/-- A single closed cover of the ambient space includes the exterior.
This avoids a path bound on the open domain. -/
theorem small (R : FixedRealization Ω) (w : Fin R.mesh.n → E d → E d)
    (hco : Coherent R.mesh w)
    (hz : ∀ x ∉ (Ω : Set (E d)), displacement R.mesh w x = 0)
    (h : ∀ i, ∀ x ∈ (R.mesh.T i).cell, ∀ y ∈ (R.mesh.T i).cell,
      dist (w i ((R.mesh.T i).inverse x)) (w i ((R.mesh.T i).inverse y))
        ≤ (1/2 : ℝ) * dist x y) :
    LipschitzWith (1/2 : ℝ≥0) (displacement R.mesh w) := by
  exact global_bound (1/2) R w hco hz (by simpa using h)

end RitzPk.Completion.Geometry.BoundaryProjection
