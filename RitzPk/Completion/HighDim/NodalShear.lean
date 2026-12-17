import RitzPk.Completion.HighDim.LocalizedShear
import RitzMain.Realization.PhysicalNodalGluing
import RitzMain.Geometry.FiniteDomainComplexPurity

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim.NodalShear
open Set RitzMain.Analysis.Sobolev RitzMain.Geometry.Collar
open scoped Classical NNReal

variable {d : ℕ}

def nodalValues (ℓ : E d →ₗ[ℝ] ℝ) (marked : Set (E d)) (x : E d) : ℝ :=
  if x ∈ marked then ℓ x else 0

def coefficient (K : _root_.Geometry.SimplicialComplex ℝ (E d))
    (ℓ : E d →ₗ[ℝ] ℝ) (marked : Set (E d)) : E d → ℝ :=
  physicalNodalInterpolant K (nodalValues ℓ marked)

/-- The correct active-star condition ignores marked normal-zero
vertices, whose prescribed displacement is already zero. -/
def ActiveStarsInside (K : _root_.Geometry.SimplicialComplex ℝ (E d))
    (ℓ : E d →ₗ[ℝ] ℝ) (marked C : Set (E d)) : Prop :=
  ∀ (s : simplicialTopCells K) (z : E d), z ∈ s.val →
    z ∈ marked → ℓ z ≠ 0 → simplicialTopCellHull K s ⊆ C

theorem activeStars_nodal_nonzero (K : _root_.Geometry.SimplicialComplex ℝ (E d))
    (ℓ : E d →ₗ[ℝ] ℝ) (marked C : Set (E d))
    (hstars : ActiveStarsInside K ℓ marked C) :
    ∀ (s : simplicialTopCells K) (z : E d), z ∈ s.val →
      nodalValues ℓ marked z ≠ 0 → simplicialTopCellHull K s ⊆ C := by
  intro s z hz hnonzero
  by_cases hm : z ∈ marked
  · apply hstars s z hz hm
    simpa only [nodalValues,if_pos hm] using hnonzero
  · exact False.elim (hnonzero (by simp only [nodalValues,if_neg hm]))

theorem coefficient_zero_outside (K : _root_.Geometry.SimplicialComplex ℝ (E d))
    (ℓ : E d →ₗ[ℝ] ℝ) (marked C : Set (E d))
    (hstars : ActiveStarsInside K ℓ marked C) :
    EqOn (coefficient K ℓ marked) 0 Cᶜ :=
  physicalNodalInterpolant_zero_outside K (nodalValues ℓ marked) C
    (activeStars_nodal_nonzero K ℓ marked C hstars)

/-- The global Lipschitz coefficient is constructed from the original
finite mesh and star containment using the verified P1 interpolation. -/
theorem coefficient_lipschitz (K : _root_.Geometry.SimplicialComplex ℝ (E d))
    (Ω : TopologicalSpace.Opens (E d)) (hfinite : K.faces.Finite)
    (hspace : K.space=closure (Ω : Set (E d)))
    (ℓ : E d →ₗ[ℝ] ℝ) (marked C : Set (E d))
    (hCΩ : C ⊆ (Ω : Set (E d))) (hstars : ActiveStarsInside K ℓ marked C) :
    ∃ L : ℝ≥0, LipschitzWith L (coefficient K ℓ marked) :=
  physicalNodalInterpolant_lipschitz K Ω hfinite hspace (nodalValues ℓ marked)
    hCΩ (activeStars_nodal_nonzero K ℓ marked C hstars)

/-- A complete thin simplex carries the literal normal coordinate if
all its vertices are marked. This is a whole-cell identity. -/
theorem coefficient_eq_normal_on_cell
    (K : _root_.Geometry.SimplicialComplex ℝ (E d))
    (ℓ : E d →ₗ[ℝ] ℝ) (marked : Set (E d)) (s : simplicialTopCells K)
    (hmarked : ∀ z ∈ s.val, z ∈ marked) :
    EqOn (coefficient K ℓ marked) ℓ (simplicialTopCellHull K s) := by
  have hvertices : EqOn (physicalCellNodalAffine K (nodalValues ℓ marked) s)
      ℓ.toAffineMap (s.val : Set (E d)) := by
    intro z hz
    rw [physicalCellNodalAffine_at_vertex K (nodalValues ℓ marked) s hz]
    simp only [nodalValues,if_pos (hmarked z hz)]
    rfl
  intro x hx
  exact (physicalNodalInterpolant_on_cell K (nodalValues ℓ marked) s hx).trans
    (AffineMap.eqOn_affineSpan hvertices (convexHull_subset_affineSpan _ hx))

/-- Zero nodal values on every face of an actual protected subcomplex
force the coefficient to vanish on its entire carrier. In particular,
true boundary faces can be fixed even when an active closed star touches
them; they need not lie strictly outside every active closed star. -/
theorem coefficient_zero_on_subcomplex
    (K B : _root_.Geometry.SimplicialComplex ℝ (E d))
    (Ω : TopologicalSpace.Opens (E d)) (hfinite : K.faces.Finite)
    (hspace : K.space=closure (Ω : Set (E d))) (hBK : B ≤ K)
    (ℓ : E d →ₗ[ℝ] ℝ) (marked : Set (E d))
    (hzero : ∀ s ∈ B.faces, ∀ z ∈ s, nodalValues ℓ marked z=0) :
    EqOn (coefficient K ℓ marked) 0 B.space := by
  intro x hx
  obtain ⟨s,hs,hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
  obtain ⟨t,ht,hst,hcard⟩ := finite_complex_face_contained_full_face_of_open_closure
    K hfinite (Ω : Set (E d)) Ω.isOpen hspace (hBK hs)
  let T : simplicialTopCells K := ⟨t,ht,by simpa [E,finrank_euclideanSpace_fin] using hcard⟩
  have hv : EqOn (physicalCellNodalAffine K (nodalValues ℓ marked) T)
      (AffineMap.const ℝ (E d) (0 : ℝ)) (s : Set (E d)) := by
    intro z hz
    exact (physicalCellNodalAffine_at_vertex K (nodalValues ℓ marked) T (hst hz)).trans
      (hzero s hs z hz)
  exact (physicalNodalInterpolant_on_cell K (nodalValues ℓ marked) T
    ((convexHull_mono hst) hxs)).trans
      (AffineMap.eqOn_affineSpan hv (convexHull_subset_affineSpan _ hxs))

/-- The actual zero extension vanishes on the full complement once its
boundary values vanish. Closed active stars may touch the boundary. -/
theorem coefficient_zero_on_complement
    (K : _root_.Geometry.SimplicialComplex ℝ (E d))
    (Ω : TopologicalSpace.Opens (E d)) (hspace : K.space=closure (Ω : Set (E d)))
    (ℓ : E d →ₗ[ℝ] ℝ) (marked : Set (E d))
    (hboundary : ∀ x ∈ frontier (Ω : Set (E d)), coefficient K ℓ marked x=0) :
    EqOn (coefficient K ℓ marked) 0 (Ω : Set (E d))ᶜ := by
  intro x hx
  by_cases hcl : x ∈ closure (Ω : Set (E d))
  · apply hboundary x
    rw [Ω.isOpen.frontier_eq]
    exact ⟨hcl,hx⟩
  · change physicalNodalInterpolant K (nodalValues ℓ marked) x=0
    unfold physicalNodalInterpolant
    split_ifs with h
    · apply False.elim
      apply hcl
      rw [← hspace]
      exact K.convexHull_subset_space h.choose.property.1 h.choose_spec
    · rfl

/-- Boundary-zero data suffices for a global Lipschitz nodal coefficient.
The proof glues the finitely many whole-cell affine functions to zero on
the closed exterior and uses the protected finite affine selection theorem.
This is strictly more appropriate than requiring active closed stars to
be compactly contained in the frame at a true port boundary. -/
theorem coefficient_lipschitz_of_boundary_zero
    (K : _root_.Geometry.SimplicialComplex ℝ (E d))
    (Ω : TopologicalSpace.Opens (E d)) (hfinite : K.faces.Finite)
    (hspace : K.space=closure (Ω : Set (E d)))
    (ℓ : E d →ₗ[ℝ] ℝ) (marked : Set (E d))
    (hboundary : ∀ x ∈ frontier (Ω : Set (E d)), coefficient K ℓ marked x=0) :
    ∃ L : ℝ≥0, LipschitzWith L (coefficient K ℓ marked) := by
  letI : Fintype (simplicialTopCells K) := (simplicialTopCells_finite K hfinite).fintype
  let U := ⋃ s : simplicialTopCells K, simplicialTopCellHull K s
  have hloc := locallyFinite_of_finite (simplicialTopCellHull K)
  have hclosed : IsClosed U :=
    hloc.isClosed_iUnion (fun s => (simplicialTopCellHull_isCompact K s).isClosed)
  have hcont : ContinuousOn (coefficient K ℓ marked) U :=
    hloc.continuousOn_iUnion (fun s => (simplicialTopCellHull_isCompact K s).isClosed)
      (fun s => (physicalCellNodalAffine K (nodalValues ℓ marked) s).continuous_of_finiteDimensional.continuousOn.congr
          (physicalNodalInterpolant_on_cell K (nodalValues ℓ marked) s))
  have hext : ContinuousOn (coefficient K ℓ marked) (Ω : Set (E d))ᶜ :=
    continuousOn_const.congr
      (coefficient_zero_on_complement K Ω hspace ℓ marked hboundary)
  have hcover : U ∪ (Ω : Set (E d))ᶜ=univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ (Ω : Set (E d))
    · exact Or.inl (simplicialTopCellHull_cover Ω K hfinite hspace hx)
    · exact Or.inr hx
  have hc : Continuous (coefficient K ℓ marked) := by
    rw [← continuousOn_univ,← hcover,
      continuousOn_union_iff_of_isClosed hclosed Ω.isOpen.isClosed_compl]
    exact ⟨hcont,hext⟩
  let a : Option (simplicialTopCells K) → E d →ᴬ[ℝ] ℝ
    | none => ⟨AffineMap.const ℝ _ 0,continuous_const⟩
    | some s => ⟨physicalCellNodalAffine K (nodalValues ℓ marked) s,
        (physicalCellNodalAffine K (nodalValues ℓ marked) s).continuous_of_finiteDimensional⟩
  obtain ⟨L,hL⟩ := RitzMain.Geometry.Suspension.finiteAffineSelection_lipschitzOn_convex
    a (convex_univ : Convex ℝ (univ : Set (E d))) hc.continuousOn (by
      intro x _
      change ∃ i, physicalNodalInterpolant K (nodalValues ℓ marked) x=a i x
      unfold physicalNodalInterpolant
      split_ifs with h
      · exact ⟨some h.choose,rfl⟩
      · exact ⟨none,rfl⟩)
  exact ⟨L,lipschitzOnWith_univ.mp hL⟩

/-- The whole-cell affine formulas yield honest straight nondegenerate
simplices after the deformation. Ambient injectivity of each affine
representative is derived from the actual global homeomorphism and the
nonempty interior of a full containing simplex. -/
theorem deformation_isFaceAffine [NeZero d]
    (K : _root_.Geometry.SimplicialComplex ℝ (E d))
    (Ω : TopologicalSpace.Opens (E d)) (hfinite : K.faces.Finite)
    (hspace : K.space=closure (Ω : Set (E d)))
    (ℓ : E d →ₗ[ℝ] ℝ) (marked : Set (E d))
    {L : ℝ≥0} (hLip : LipschitzWith L (coefficient K ℓ marked))
    (v : E d) (hsmall : L*‖v‖₊ < 1) :
    IsFaceAffine K (LocalizedShear.homeomorph (coefficient K ℓ marked) v hLip hsmall) := by
  intro s hs
  obtain ⟨t,ht,hst,hcard⟩ := finite_complex_face_contained_full_face_of_open_closure
    K hfinite (Ω : Set (E d)) Ω.isOpen hspace hs
  let T : simplicialTopCells K := ⟨t,ht,by simpa [E,finrank_euclideanSpace_fin] using hcard⟩
  let a := LocalizedShear.affineRepresentative v (physicalCellNodalAffine K (nodalValues ℓ marked) T)
  have ha : EqOn (LocalizedShear.homeomorph (coefficient K ℓ marked) v hLip hsmall)
      a (simplicialTopCellHull K T) :=
    LocalizedShear.eqOn_affineRepresentative (coefficient K ℓ marked) v hLip hsmall
      (physicalCellNodalAffine K (nodalValues ℓ marked) T) _
      (physicalNodalInterpolant_on_cell K (nodalValues ℓ marked) T)
  have hint : (interior (simplicialTopCellHull K T)).Nonempty := by
    change (interior (convexHull ℝ (T.val : Set (E d)))).Nonempty
    rw [← range_physicalTopCellBasis K T]
    exact affineBasisHull_interior_nonempty (physicalTopCellBasis K T)
  refine ⟨a,affineMap_injective_of_eqOn_of_interior_nonempty
    (LocalizedShear.homeomorph (coefficient K ℓ marked) v hLip hsmall).injective a hint ha,?_⟩
  exact ha.mono (convexHull_mono hst)

/-- The same chosen nodal function supplies every sufficiently small
vector. Its global map fixes the complete complement of the allowed
star neighborhood and has the exact source shear formula on every
fully marked thin cell. No new function is selected for different cells. -/
theorem exists_nodal_shear_family [NeZero d]
    (K : _root_.Geometry.SimplicialComplex ℝ (E d))
    (Ω : TopologicalSpace.Opens (E d)) (hfinite : K.faces.Finite)
    (hspace : K.space=closure (Ω : Set (E d)))
    (ℓ : E d →ₗ[ℝ] ℝ) (marked C : Set (E d))
    (hCΩ : C ⊆ (Ω : Set (E d))) (hstars : ActiveStarsInside K ℓ marked C) :
    ∃ L : ℝ≥0, ∃ hLip : LipschitzWith L (coefficient K ℓ marked),
      ∀ v : E d, ∀ hsmall : L*‖v‖₊ < 1,
        let F := LocalizedShear.homeomorph (coefficient K ℓ marked) v hLip hsmall
        IsFaceAffine K F ∧
        (∀ x, x ∉ C → F x=x) ∧
        (ℓ v=0 → ∀ x, ℓ (F x)=ℓ x) ∧
        (∀ s : simplicialTopCells K, (∀ z ∈ s.val, z ∈ marked) →
          ∀ x ∈ simplicialTopCellHull K s, F x=x+ℓ x • v) := by
  obtain ⟨L,hLip⟩ := coefficient_lipschitz K Ω hfinite hspace ℓ marked C hCΩ hstars
  refine ⟨L,hLip,?_⟩
  intro v hsmall
  refine ⟨deformation_isFaceAffine K Ω hfinite hspace ℓ marked hLip v hsmall,?_,?_,?_⟩
  · intro x hx
    exact LocalizedShear.fixed_of_coefficient_zero _ _ hLip hsmall
      (coefficient_zero_outside K ℓ marked C hstars hx)
  · intro hv x
    exact LocalizedShear.linear_coordinate_fixed _ _ hLip hsmall ℓ hv x
  · intro s hs x hx
    rw [LocalizedShear.homeomorph_apply,coefficient_eq_normal_on_cell K ℓ marked s hs hx]

/-- A boundary-compatible shear family on the actual frame closure.
The coefficient is produced from its nodal values, the complete boundary
subcomplex proves zero trace, and the full isotopy proves frame preservation.
Unlike the ambient-buffer alternative above, this constructor has no
strict active-star clearance premise. -/
theorem exists_boundary_fixed_nodal_shear_family [NeZero d]
    (K B : _root_.Geometry.SimplicialComplex ℝ (E d))
    (Ω : TopologicalSpace.Opens (E d)) (hfinite : K.faces.Finite)
    (hspace : K.space=closure (Ω : Set (E d))) (hBK : B ≤ K)
    (hboundary : frontier (Ω : Set (E d)) ⊆ B.space)
    (ℓ : E d →ₗ[ℝ] ℝ) (marked : Set (E d))
    (hzero : ∀ s ∈ B.faces, ∀ z ∈ s, nodalValues ℓ marked z=0) :
    ∃ L : ℝ≥0, ∃ hLip : LipschitzWith L (coefficient K ℓ marked),
      ∀ v : E d, ∀ hsmall : L*‖v‖₊ < 1,
        let F := LocalizedShear.homeomorph (coefficient K ℓ marked) v hLip hsmall
        IsFaceAffine K F ∧ EqOn F id B.space ∧
        F '' (Ω : Set (E d))=(Ω : Set (E d)) ∧
        (ℓ v=0 → ∀ x, ℓ (F x)=ℓ x) ∧
        (∀ s : simplicialTopCells K, (∀ z ∈ s.val, z ∈ marked) →
          ∀ x ∈ simplicialTopCellHull K s, F x=x+ℓ x • v) := by
  have hBzero := coefficient_zero_on_subcomplex K B Ω hfinite hspace hBK ℓ marked hzero
  have hfront : ∀ x ∈ frontier (Ω : Set (E d)), coefficient K ℓ marked x=0 :=
    fun x hx => hBzero (hboundary hx)
  obtain ⟨L,hLip⟩ := coefficient_lipschitz_of_boundary_zero K Ω hfinite hspace ℓ marked hfront
  refine ⟨L,hLip,?_⟩
  intro v hsmall
  refine ⟨deformation_isFaceAffine K Ω hfinite hspace ℓ marked hLip v hsmall,?_,?_,?_,?_⟩
  · exact LocalizedShear.fixed_on_zero_set _ _ hLip hsmall B.space (fun x hx => hBzero hx)
  · exact LocalizedShear.image_open_eq_of_boundary_zero _ _ hLip hsmall
      (Ω : Set (E d)) Ω.isOpen hfront
  · intro hv x
    exact LocalizedShear.linear_coordinate_fixed _ _ hLip hsmall ℓ hv x
  · intro s hs x hx
    rw [LocalizedShear.homeomorph_apply,coefficient_eq_normal_on_cell K ℓ marked s hs hx]

end RitzPk.Completion.HighDim.NodalShear
