import RitzPk.Completion.HighDim.ShearDirection
import RitzPk.Completion.HighDim.PacketPolyhedralMesh
import RitzMain.Realization.OrthogonalFacetChart

noncomputable section
set_option autoImplicit false
open scoped NNReal

namespace RitzPk.PacketPacking
open Set RitzMain.Analysis.Sobolev
open scoped Classical

/-- The graph of an actual affine carrier whose normal coefficient is
nonzero. Nonvanishing is needed by the reconstruction lemma, not by the
definition of this affine map. -/
def sourceFacetGraph {n : ℕ} (l : Z n →ₗ[ℝ] ℝ) (b c : ℝ) :
    Z n →ᵃ[ℝ] Ambient n :=
  (AffineMap.id ℝ (Z n)).prod
    (c⁻¹ • (AffineMap.const ℝ (Z n) b-l.toAffineMap))

theorem sourceFacetGraph_apply {n : ℕ} (l : Z n →ₗ[ℝ] ℝ) (b c : ℝ) (z : Z n) :
    sourceFacetGraph l b c z=(z,(b-l z)/c) := by
  apply Prod.ext
  · rfl
  · change c⁻¹*(b-l z)=(b-l z)/c
    rw [div_eq_mul_inv,mul_comm]

/-- Reconstruction by an affine graph proves independence of the
projected vertices; matching values alone would not do so. -/
theorem sourceThinShear_projected_independent {n : ℕ} {ι : Type*}
    (q : ι → Ambient n) (hq : AffineIndependent ℝ q)
    (v : Z n) (l : Z n →ₗ[ℝ] ℝ) (b c : ℝ)
    (hcarrier : ∀ i, l (q i).1+c*(q i).2=b) (hnonvertical : c-l v ≠ 0) :
    AffineIndependent ℝ (fun i => (sourceThinShear v (q i)).1) := by
  have hshear : AffineIndependent ℝ (sourceThinShear v ∘ q) :=
    hq.map' (sourceThinShearLinearEquiv v).toAffineMap
      (sourceThinShearLinearEquiv v).injective
  have hreconstruct :
      (sourceFacetGraph l b (c-l v) : Z n → Ambient n) ∘
        (fun i => (sourceThinShear v (q i)).1)=sourceThinShear v ∘ q := by
    funext i
    rw [Function.comp_apply,sourceFacetGraph_apply,Function.comp_apply]
    apply Prod.ext
    · rfl
    · have h := sourceThinShear_hyperplane_equation v l c (q i)
      have hs : (sourceThinShear v (q i)).2=(b-l (sourceThinShear v (q i)).1)/(c-l v) := by
        apply (eq_div_iff hnonvertical).mpr
        rw [hcarrier i] at h
        nlinarith
      exact hs.symm
  exact AffineIndependent.of_comp (sourceFacetGraph l b (c-l v))
    (hreconstruct.symm ▸ hshear)

/-- Exactly `n+2` independent projected vertices in `Z n`, of dimension
`n+1`, span a full-dimensional simplex. The set here is the projection
of the entire sheared bounded convex hull. -/
theorem sourceThinShear_projected_facet_interior {n : ℕ}
    (q : Fin (n+2) → Ambient n) (hq : AffineIndependent ℝ q)
    (v : Z n) (l : Z n →ₗ[ℝ] ℝ) (b c : ℝ)
    (hcarrier : ∀ i, l (q i).1+c*(q i).2=b) (hnonvertical : c-l v ≠ 0) :
    (interior (Prod.fst '' (sourceThinShear v '' convexHull ℝ (range q)))).Nonempty := by
  let r : Fin (n+2) → Z n := fun i => (sourceThinShear v (q i)).1
  have hr : AffineIndependent ℝ r :=
    sourceThinShear_projected_independent q hq v l b c hcarrier hnonvertical
  let B : AffineBasis (Fin (n+2)) ℝ (Z n) :=
    ⟨r,hr,hr.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Z])⟩
  let A : Ambient n →ᵃ[ℝ] Z n :=
    ((LinearMap.fst ℝ (Z n) ℝ).comp (sourceThinShearLinearEquiv v).toLinearMap).toAffineMap
  have himage : Prod.fst '' (sourceThinShear v '' convexHull ℝ (range q))=
      convexHull ℝ (range r) := by
    rw [Set.image_image]
    change (A : Ambient n → Z n) '' convexHull ℝ (range q)=convexHull ℝ (range r)
    rw [A.image_convexHull,← range_comp]
    rfl
  rw [himage]
  exact ⟨Finset.univ.centroid ℝ B,B.centroid_mem_interior_convexHull⟩

/-- Normal data are derived from the actual facet. The protected
orthogonal chart supplies a unit normal coordinate; linear splitting
then writes it in the source's fixed `(z,s)` coordinates. -/
theorem sourceFacet_normal_exists {n : ℕ}
    (q : Fin (n+2) → Ambient n) (hq : AffineIndependent ℝ q) :
    ∃ (l : Z n →ₗ[ℝ] ℝ) (c b : ℝ), (l ≠ 0 ∨ c ≠ 0) ∧
      ∀ i, l (q i).1+c*(q i).2=b := by
  let p : Fin (n+2) → E (n+2) := fun i => (coordLinearEquiv n).symm (q i)
  have hp : AffineIndependent ℝ p :=
    hq.map' (coordLinearEquiv n).symm.toAffineMap (coordLinearEquiv n).symm.injective
  let Q := orthogonalFacetChart p hp
  let N : E (n+2) →ₗ[ℝ] ℝ :=
    (LinearMap.snd ℝ (FacetBase (n+1)) ℝ).comp
      ((WithLp.linearEquiv 2 ℝ (FacetBase (n+1) × ℝ)).toLinearMap.comp
        Q.orthogonal.symm.toLinearEquiv.toLinearMap)
  have hunit : N (Q.orthogonal (WithLp.toLp 2 (0,(1 : ℝ))))=1 := by
    change ((WithLp.linearEquiv 2 ℝ (FacetBase (n+1) × ℝ))
      (Q.orthogonal.symm (Q.orthogonal (WithLp.toLp 2 (0,(1 : ℝ)))))).2=1
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl
  have hN : N ≠ 0 := by
    intro hz
    have h := congrArg
      (fun a : E (n+2) →ₗ[ℝ] ℝ => a (Q.orthogonal (WithLp.toLp 2 (0,(1 : ℝ))))) hz
    rw [hunit] at h
    norm_num at h
  have hoffset (i : Fin (n+2)) : N (p i-p 0)=0 := by
    rw [← Q.vertex_offset i]
    change ((WithLp.linearEquiv 2 ℝ (FacetBase (n+1) × ℝ))
      (Q.orthogonal.symm (Q.orthogonal (WithLp.toLp 2 (Q.tangential i,(0 : ℝ)))))).2=0
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl
  let M : Ambient n →ₗ[ℝ] ℝ := N.comp (coordLinearEquiv n).symm.toLinearMap
  have hM : M ≠ 0 := by
    intro hz
    apply hN
    apply LinearMap.ext
    intro x
    have h := congrArg (fun a : Ambient n →ₗ[ℝ] ℝ => a ((coordLinearEquiv n) x)) hz
    simpa only [M,LinearMap.comp_apply,LinearEquiv.coe_coe,(coordLinearEquiv n).symm_apply_apply,
      LinearMap.zero_apply] using h
  let l : Z n →ₗ[ℝ] ℝ := M.comp (LinearMap.inl ℝ (Z n) ℝ)
  let c : ℝ := M (0,1)
  have hsplit (x : Ambient n) : M x=l x.1+c*x.2 := by
    have hx : x=(x.1,0)+x.2 • (0,(1 : ℝ)) := by
      apply Prod.ext <;> simp
    calc
      M x = M ((x.1,0)+x.2 • (0,(1 : ℝ))) := congrArg M hx
      _ = l x.1+c*x.2 := by
        simp only [map_add,map_smul,smul_eq_mul,l,c,LinearMap.comp_apply,
          LinearMap.inl_apply]
        ring
  have hnormal : l ≠ 0 ∨ c ≠ 0 := by
    by_cases hl : l=0
    · right
      intro hc
      apply hM
      apply LinearMap.ext
      intro x
      rw [hsplit,hl,hc]
      simp
    · exact Or.inl hl
  refine ⟨l,c,M (q 0),hnormal,?_⟩
  intro i
  rw [← hsplit]
  apply sub_eq_zero.mp
  simpa only [map_sub,p,M,LinearMap.comp_apply,LinearEquiv.coe_coe] using hoffset i

/-- One common small vector repairs every actual facet in a finite
family. Normal data and all projected-interior conclusions are outputs.
The finite family itself must still come from the actual common mesh. -/
theorem exists_small_sourceFacet_shear {n : ℕ} {ι : Type*} [Fintype ι]
    (q : ι → Fin (n+2) → Ambient n) (hq : ∀ a, AffineIndependent ℝ (q a))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ v : Z n, ‖v‖ < epsilon ∧ ∀ a,
      AffineIndependent ℝ (fun i => (sourceThinShear v (q a i)).1) ∧
      (interior (Prod.fst '' (sourceThinShear v '' convexHull ℝ (range (q a))))).Nonempty := by
  choose l c b hnormal hcarrier using fun a => sourceFacet_normal_exists (q a) (hq a)
  obtain ⟨v,hv,havoid⟩ :=
    RitzPk.Completion.HighDim.ShearDirection.exists_small_nonvertical_direction
      l c hnormal hepsilon
  refine ⟨v,hv,fun a => ⟨?_,?_⟩⟩
  · exact sourceThinShear_projected_independent (q a) (hq a) v (l a) (b a) (c a)
      (hcarrier a) (havoid a)
  · exact sourceThinShear_projected_facet_interior (q a) (hq a) v (l a) (b a) (c a)
      (hcarrier a) (havoid a)

/-- The source shear in the original physical Euclidean coordinates.
This is an affine equivalence, not an isometry. -/
def physicalThinShearLinearEquiv {n : ℕ} (v : Z n) : E (n+2) ≃ₗ[ℝ] E (n+2) :=
  (coordLinearEquiv n).trans
    ((sourceThinShearLinearEquiv v).trans (coordLinearEquiv n).symm)

@[simp] theorem physicalThinShearLinearEquiv_apply {n : ℕ} (v : Z n) (x : E (n+2)) :
    physicalThinShearLinearEquiv v x=
      (coordLinearEquiv n).symm (sourceThinShear v ((coordLinearEquiv n) x)) := rfl

/-- The physical displacement vector corresponding to the source
tangential vector. Its Euclidean norm need not equal the source norm. -/
def physicalShearVector {n : ℕ} (v : Z n) : E (n+2) :=
  (coordLinearEquiv n).symm (v,0)

end RitzPk.PacketPacking

namespace RitzPk.Completion.HighDim
open Set RitzMain.Analysis.Sobolev RitzPk.PacketPacking
open scoped Classical

@[simp] theorem physicalThinShear_projection {n k : ℕ} (p : PacketParameters (n+2) k)
    (v : Z n) (x : E (n+2)) :
    p.tangentialProjection (physicalThinShearLinearEquiv v x)=
      WithLp.toLp 2 (sourceThinShear v ((coordLinearEquiv n) x)).1 :=
  p.projection_join _

@[simp] theorem physicalShearVector_normal {n k : ℕ} (p : PacketParameters (n+2) k)
    (v : Z n) : p.normalCoordinate (physicalShearVector v)=0 :=
  p.normal_join (v,0)

/-- The exact normal-coordinate formula connects the global affine
facet calculation to the localized nodal shear on every thin hull. -/
theorem physicalThinShear_formula {n k : ℕ} (p : PacketParameters (n+2) k)
    (v : Z n) (x : E (n+2)) :
    physicalThinShearLinearEquiv v x=x+p.normalCoordinate x • physicalShearVector v := by
  have hn : p.normalCoordinate x=((coordLinearEquiv n) x).2 := by
    have h := p.normal_join ((coordLinearEquiv n) x)
    change p.normalCoordinate ((coordLinearEquiv n).symm ((coordLinearEquiv n) x))=
      ((coordLinearEquiv n) x).2 at h
    simpa only [(coordLinearEquiv n).symm_apply_apply] using h
  have hs : sourceThinShear v ((coordLinearEquiv n) x)=
      (coordLinearEquiv n) x+((coordLinearEquiv n) x).2 • (v,0) := by
    apply Prod.ext
    · rfl
    · simp [sourceThinShear]
  rw [physicalThinShearLinearEquiv_apply,hs,map_add,map_smul,
    (coordLinearEquiv n).symm_apply_apply,← hn]
  rfl

theorem localizedShear_eq_physicalThinShear_on {n k : ℕ}
    (p : PacketParameters (n+2) k) {L : ℝ≥0} (η : E (n+2) → ℝ)
    (hη : LipschitzWith L η) (v : Z n) (hsmall : L*‖physicalShearVector v‖₊ < 1)
    (A : Set (E (n+2))) (hthin : EqOn η p.normalCoordinate A) :
    EqOn (LocalizedShear.homeomorph η (physicalShearVector v) hη hsmall)
      (physicalThinShearLinearEquiv v) A := by
  intro x hx
  rw [LocalizedShear.homeomorph_apply,hthin hx,physicalThinShear_formula p]

/-- The actual packet projection of each complete sheared physical
facet has ordinary interior in `E ((n+2)-1)`. The exact vertex count is
`n+2`; it is not a claim about a lower-dimensional face or its affine
carrier. -/
theorem exists_small_physicalFacet_shear {n k : ℕ} (p : PacketParameters (n+2) k)
    {ι : Type*} [Fintype ι] (q : ι → Fin (n+2) → E (n+2))
    (hq : ∀ a, AffineIndependent ℝ (q a)) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ v : Z n, ‖v‖ < epsilon ∧ ∀ a,
      AffineIndependent ℝ (fun i => p.tangentialProjection (physicalThinShearLinearEquiv v (q a i))) ∧
      (interior (p.tangentialProjection ''
        ((physicalThinShearLinearEquiv v : E (n+2) → E (n+2)) ''
          convexHull ℝ (range (q a))))).Nonempty := by
  let r : ι → Fin (n+2) → Ambient n := fun a i => coordLinearEquiv n (q a i)
  have hr (a : ι) : AffineIndependent ℝ (r a) :=
    (hq a).map' (coordLinearEquiv n).toAffineMap (coordLinearEquiv n).injective
  obtain ⟨v,hv,hfacets⟩ := exists_small_sourceFacet_shear r hr hepsilon
  refine ⟨v,hv,?_⟩
  intro a
  let e : Z n ≃ₗ[ℝ] E (n+1) := (WithLp.linearEquiv 2 ℝ (Z n)).symm
  have hi : AffineIndependent ℝ
      (fun i => p.tangentialProjection (physicalThinShearLinearEquiv v (q a i))) := by
    have h := (hfacets a).1.map' e.toAffineMap e.injective
    have he : (e.toAffineMap : Z n → E (n+1)) ∘
        (fun i => (sourceThinShear v (r a i)).1)=
        (fun i => p.tangentialProjection (physicalThinShearLinearEquiv v (q a i))) := by
      funext i
      exact (physicalThinShear_projection p v (q a i)).symm
    rwa [he] at h
  refine ⟨hi,?_⟩
  let B : AffineBasis (Fin (n+2)) ℝ (E (n+1)) :=
    ⟨_,hi,hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by
      simp [E]
      exact (show Module.finrank ℝ (E (n+1)) = n+1 from finrank_euclideanSpace_fin).symm)⟩
  let projection : E (n+2) →ₗ[ℝ] E (n+1) := {
    toFun := p.tangentialProjection
    map_add' x y := by ext i; rfl
    map_smul' c x := by ext i; rfl }
  let A : E (n+2) →ᵃ[ℝ] E (n+1) :=
    (projection.comp (physicalThinShearLinearEquiv v).toLinearMap).toAffineMap
  have himage : p.tangentialProjection ''
      ((physicalThinShearLinearEquiv v : E (n+2) → E (n+2)) '' convexHull ℝ (range (q a)))=
        convexHull ℝ (range B) := by
    rw [Set.image_image]
    change (A : E (n+2) → E (n+1)) '' convexHull ℝ (range (q a))=convexHull ℝ (range B)
    rw [A.image_convexHull,← range_comp]
    rfl
  rw [himage]
  exact ⟨Finset.univ.centroid ℝ B,B.centroid_mem_interior_convexHull⟩

/-- The finite family can be obtained directly from an actual finite
complex. This selects all its codimension-one simplices; no list of
normals or nonverticality witnesses is a hypothesis. -/
theorem exists_small_complexFacet_shear {n k : ℕ} (p : PacketParameters (n+2) k)
    (K : _root_.Geometry.SimplicialComplex ℝ (E (n+2))) (hfinite : K.faces.Finite)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ v : Z n, ‖v‖ < epsilon ∧ ∀ f ∈ K.faces, f.card=n+2 →
      (interior (p.tangentialProjection ''
        ((physicalThinShearLinearEquiv v : E (n+2) → E (n+2)) ''
          convexHull ℝ (f : Set (E (n+2)))))).Nonempty := by
  classical
  let I := {f : Finset (E (n+2)) // f ∈ K.faces ∧ f.card=n+2}
  have hI : {f : Finset (E (n+2)) | f ∈ K.faces ∧ f.card=n+2}.Finite :=
    hfinite.subset (fun _ h => h.1)
  letI : Fintype I := hI.fintype
  let e (a : I) : Fin (n+2) ≃ ↥a.val :=
    (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using a.property.2)).symm
  let q : I → Fin (n+2) → E (n+2) := fun a i => e a i
  have hq (a : I) : AffineIndependent ℝ (q a) :=
    (K.indep a.property.1).comp_embedding (e a).toEmbedding
  have hrange (a : I) : range (q a)=(a.val : Set (E (n+2))) := by
    change range (fun i => (e a i : E (n+2)))=(a.val : Set (E (n+2)))
    rw [← show ((↑) : ↥a.val → E (n+2)) ∘ e a=
      (fun i => (e a i : E (n+2))) from rfl,
      range_comp,(e a).surjective.range_eq,image_univ,Subtype.range_coe]
  obtain ⟨v,hv,hfacets⟩ := exists_small_physicalFacet_shear p q hq hepsilon
  refine ⟨v,hv,?_⟩
  intro f hf hc
  let a : I := ⟨f,hf,hc⟩
  have h := (hfacets a).2
  rw [hrange a] at h
  exact h

end RitzPk.Completion.HighDim
