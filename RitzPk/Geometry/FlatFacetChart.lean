import RitzMain.Interface.Facet.UnitFacetSlab
import RitzMain.Realization.LocalFacetSimilarity
import RitzMain.Realization.OrthogonalFacetChart

/-! Geometric primitives of a common physical facet, independent of flux integrals. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev MeasureTheory Set
open scoped BigOperators Distributions ContDiff

variable {m : ℕ}

structure FlatFacetChart (m : ℕ) where
  orthogonal : FacetAmbient m ≃ₗᵢ[ℝ] E (m+1)
  origin : E (m+1)

namespace FlatFacetChart
variable (C : FlatFacetChart m)

def tangentLinear : FacetBase m →ₗ[ℝ] E (m+1) := C.orthogonal.toLinearEquiv.toLinearMap.comp
  ((WithLp.linearEquiv 2 ℝ (FacetBase m × ℝ)).symm.toLinearMap.comp
    (LinearMap.inl ℝ (FacetBase m) ℝ))
def tangent : FacetBase m →L[ℝ] E (m+1) := C.tangentLinear.toContinuousLinearMap

def normal : E (m+1) := C.orthogonal (WithLp.toLp 2 (0, (1:ℝ)))
def point (y : FacetBase m) (t : ℝ) : E (m+1) := C.origin + C.orthogonal (WithLp.toLp 2 (y,t))

@[simp] theorem tangent_apply (y : FacetBase m) :
    C.tangent y = C.orthogonal (WithLp.toLp 2 (y,(0:ℝ))) := rfl

theorem point_split (y : FacetBase m) (t : ℝ) :
    C.point y t = C.origin+C.tangent y+t • C.normal := by
  have h : WithLp.toLp 2 (y,t) = WithLp.toLp 2 (y,(0:ℝ)) +
      t • WithLp.toLp 2 ((0:FacetBase m),(1:ℝ)) := by
    change WithLp.toLp 2 (y,t) = WithLp.toLp 2 (y+t • (0:FacetBase m), (0:ℝ)+t • (1:ℝ))
    simp [smul_eq_mul]
  simp only [point,tangent_apply,normal,h,map_add,map_smul,add_assoc]

theorem point_hasFDerivAt (t : ℝ) (y : FacetBase m) :
    HasFDerivAt (fun u => C.point u t) C.tangent y := by
  simp_rw [point_split]
  exact (C.tangent.hasFDerivAt.const_add C.origin).add_const _

theorem point_hasDerivAt (y : FacetBase m) (t : ℝ) :
    HasDerivAt (C.point y) C.normal t := by
  change HasDerivAt (fun s => C.point y s) C.normal t
  simp_rw [point_split]
  simpa using ((hasDerivAt_id' t).smul_const C.normal).const_add (C.origin+C.tangent y)

theorem point_continuous : Continuous (fun z : FacetBase m × ℝ => C.point z.1 z.2) := by
  simp_rw [point_split]
  fun_prop

theorem point_slice_smooth (t : ℝ) : ContDiff ℝ ∞ (fun y => C.point y t) := by
  simp_rw [point_split]
  exact (contDiff_const.add C.tangent.contDiff).add contDiff_const

/-- Closed actual cylinder, including the flat middle facet. -/
def cylinder (K : Set (FacetBase m)) (a b : ℝ) : Set (E (m+1)) :=
  (fun z : FacetBase m × ℝ => C.point z.1 z.2) '' (K ×ˢ Icc a b)

theorem cylinder_compact {K : Set (FacetBase m)} (hK : IsCompact K) (a b : ℝ) :
    IsCompact (C.cylinder K a b) := (hK.prod isCompact_Icc).image C.point_continuous

def inversePair (x : E (m+1)) : FacetBase m × ℝ :=
  WithLp.ofLp (C.orthogonal.symm (x-C.origin))

@[simp] theorem inversePair_point (y : FacetBase m) (t : ℝ) : C.inversePair (C.point y t) = (y,t) := by
  simp [inversePair,point]

theorem point_inversePair (x : E (m+1)) : C.point (C.inversePair x).1 (C.inversePair x).2 = x := by
  change C.origin + C.orthogonal (C.orthogonal.symm (x - C.origin)) = x
  rw [C.orthogonal.apply_symm_apply]
  abel

theorem inversePair_smooth : ContDiff ℝ ∞ C.inversePair := by
  change ContDiff ℝ ∞ (fun x => (WithLp.prodContinuousLinearEquiv 2 ℝ (FacetBase m) ℝ)
    (C.orthogonal.symm (x-C.origin)))
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (FacetBase m) ℝ).contDiff.comp
    ((C.orthogonal.symm : E (m+1) →L[ℝ] FacetAmbient m).contDiff.comp
      (contDiff_id.sub contDiff_const))

theorem cylinder_split {K : Set (FacetBase m)} {δ : ℝ} (hδ : 0 ≤ δ) :
    C.cylinder K (-δ) δ = C.cylinder K (-δ) 0 ∪ C.cylinder K 0 δ := by
  ext x
  constructor
  · rintro ⟨z,⟨hy,ht⟩,rfl⟩
    by_cases hh : z.2 ≤ 0
    · exact Or.inl ⟨z,⟨hy,ht.1,hh⟩,rfl⟩
    · exact Or.inr ⟨z,⟨hy,le_of_not_ge hh,ht.2⟩,rfl⟩
  · rintro (⟨z,⟨hy,ht⟩,rfl⟩ | ⟨z,⟨hy,ht⟩,rfl⟩)
    · exact ⟨z,⟨hy,ht.1,ht.2.trans hδ⟩,rfl⟩
    · exact ⟨z,⟨hy,(neg_nonpos.mpr hδ).trans ht.1,ht.2⟩,rfl⟩

end FlatFacetChart

/-- Actual geometric relation between two cells: an interior full-facet
patch, with positive slabs on the two sides and no removed cut through
it. The graph producer must establish this relation, not assume flux. -/
def InteriorFacetLink {ι : Type*} (Ω : TopologicalSpace.Opens (E (m+1)))
    (cells : ι → Set (E (m+1))) (i j : ι) : Prop := i ≠ j ∧
    ∃ (C : FlatFacetChart m) (U : TopologicalSpace.Opens (FacetBase m)) (δ : ℝ),
      (U : Set (FacetBase m)).Nonempty ∧ 0 < δ ∧
      C.cylinder (U : Set (FacetBase m)) (-δ) 0 ⊆ cells i ∧
      C.cylinder (U : Set (FacetBase m)) 0 δ ⊆ cells j ∧
      C.cylinder (U : Set (FacetBase m)) (-δ) δ ⊆ (Ω : Set (E (m+1)))

end RitzPk
