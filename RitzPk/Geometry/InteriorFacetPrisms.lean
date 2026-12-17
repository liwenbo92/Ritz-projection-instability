import RitzPk.Geometry.FlatFacetChart
import RitzMain.Realization.SimplexFacetPrism

noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set
variable {m : ℕ}
namespace FlatFacetChart
variable (C : FlatFacetChart m)
variable (A : AffineBasis (Fin (m+1)) ℝ (FacetBase m))
variable (B : AffineBasis (Option (Fin (m+1))) ℝ (E (m+1)))

/-- Restrict the barycentric coordinates to the common affine facet. -/
theorem barycentric_on_plane (hv : ∀ j, B (some j) = C.point (A j) 0)
    (y : FacetBase m) (i : Fin (m+1)) : B.coord (some i) (C.point y 0) = A.coord i y := by
  let L := facetParamAffine C.orthogonal C.origin 1
  have hL (z : FacetBase m) : L z = C.point z 0 := by
    rw [facetParamAffine_apply,facetParam]
    simp [point]
  have h : (B.coord (some i)).comp L = A.coord i := by
    apply AffineMap.ext_on A.tot
    rintro _ ⟨j,rfl⟩
    simp only [AffineMap.comp_apply,hL,← hv,AffineBasis.coord_apply,Option.some.injEq]
  simpa [AffineMap.comp_apply,hL] using congrArg (fun a : FacetBase m →ᵃ[ℝ] ℝ => a y) h

theorem apex_on_plane (hv : ∀ j, B (some j) = C.point (A j) 0)
    (y : FacetBase m) : B.coord none (C.point y 0) = 0 := by
  let L := facetParamAffine C.orthogonal C.origin 1
  have hL (z : FacetBase m) : L z = C.point z 0 := by
    rw [facetParamAffine_apply,facetParam]
    simp [point]
  have h : (B.coord none).comp L = AffineMap.const ℝ _ 0 := by
    apply AffineMap.ext_on A.tot
    rintro _ ⟨j,rfl⟩
    simp only [AffineMap.comp_apply,hL,← hv,AffineMap.const_apply,
      AffineBasis.coord_apply_ne B (by simp : (none : Option (Fin (m+1))) ≠ some j)]
  simpa [AffineMap.comp_apply,hL] using congrArg (fun a : FacetBase m →ᵃ[ℝ] ℝ => a y) h

def apexSlope : ℝ := (B.coord none).linear C.normal

theorem apex_on_cylinder (hv : ∀ j, B (some j) = C.point (A j) 0)
    (y : FacetBase m) (t : ℝ) : B.coord none (C.point y t) = t*C.apexSlope B := by
  have h : C.point y t = (t • C.normal) +ᵥ C.point y 0 := by
    simp only [point_split,vadd_eq_add,zero_smul,add_zero]
    abel
  rw [h,AffineMap.map_vadd,map_smul, C.apex_on_plane A B hv,vadd_eq_add,add_zero]
  rfl

theorem apexSlope_ne_zero (hv : ∀ j, B (some j) = C.point (A j) 0) : C.apexSlope B ≠ 0 := by
  intro hz
  let z := C.inversePair (B none)
  have h := C.apex_on_cylinder A B hv z.1 z.2
  rw [C.point_inversePair,hz,mul_zero,AffineBasis.coord_apply_eq] at h
  exact one_ne_zero h

/-- A uniform actual local cylinder. All shared non-apex coordinates are
positive at one relative-interior point; openness gives an entire
product neighborhood. The apex slopes, unlike the other coordinates,
are exact linear functions of the common signed normal. -/
theorem exists_signed_two_sided_cylinder
    (B' : AffineBasis (Option (Fin (m+1))) ℝ (E (m+1)))
    (hv : ∀ j, B (some j) = C.point (A j) 0)
    (hv' : ∀ j, B' (some j) = C.point (A j) 0)
    (hs : C.apexSlope B < 0) (hs' : 0 < C.apexSlope B')
    (Ω : TopologicalSpace.Opens (E (m+1))) (y₀ : FacetBase m)
    (hy : ∀ i, 0 < A.coord i y₀) (hΩ : C.point y₀ 0 ∈ Ω) :
    ∃ (U : TopologicalSpace.Opens (FacetBase m)) (δ : ℝ), y₀ ∈ U ∧ 0 < δ ∧
      C.cylinder (U : Set (FacetBase m)) (-δ) 0 ⊆ convexHull ℝ (range B) ∧
      C.cylinder (U : Set (FacetBase m)) 0 δ ⊆ convexHull ℝ (range B') ∧
      C.cylinder (U : Set (FacetBase m)) (-δ) δ ⊆ (Ω : Set (E (m+1))) := by
  let T : FacetBase m × ℝ → E (m+1) := fun z => C.point z.1 z.2
  let V : Set (FacetBase m × ℝ) := T ⁻¹' (Ω : Set (E (m+1))) ∩
    ((⋂ i : Fin (m+1), {z | 0 < B.coord (some i) (T z)}) ∩
      (⋂ i : Fin (m+1), {z | 0 < B'.coord (some i) (T z)}))
  have hV : IsOpen V := by
    apply (Ω.isOpen.preimage C.point_continuous).inter
    apply IsOpen.inter
    · apply isOpen_iInter_of_finite; intro i
      exact isOpen_lt continuous_const ((continuous_barycentric_coord B (some i)).comp C.point_continuous)
    · apply isOpen_iInter_of_finite; intro i
      exact isOpen_lt continuous_const ((continuous_barycentric_coord B' (some i)).comp C.point_continuous)
  have hz : (y₀,(0:ℝ)) ∈ V := by
    refine ⟨hΩ,mem_iInter.mpr ?_,mem_iInter.mpr ?_⟩
    · intro i; change 0 < B.coord (some i) (C.point y₀ 0)
      rw [C.barycentric_on_plane A B hv]; exact hy i
    · intro i; change 0 < B'.coord (some i) (C.point y₀ 0)
      rw [C.barycentric_on_plane A B' hv']; exact hy i
  have hsub : ({y₀} : Set (FacetBase m)) ×ˢ ({0} : Set ℝ) ⊆ V := by
    rintro ⟨y,t⟩ ⟨hy',ht⟩
    have hy0 : y = y₀ := hy'
    have ht0 : t = 0 := ht
    subst y t
    exact hz
  obtain ⟨P,Q,hP,hQ,hP₀,hQ₀,hPQ⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_singleton hV hsub
  obtain ⟨r,hr,hrQ⟩ := Metric.mem_nhds_iff.mp (hQ.mem_nhds (hQ₀ (mem_singleton 0)))
  let δ := r/2
  let U : TopologicalSpace.Opens (FacetBase m) := ⟨P,hP⟩
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hrect (y : FacetBase m) (t : ℝ) (hy' : y ∈ P) (ht : t ∈ Icc (-δ) δ) : (y,t) ∈ V := by
    apply hPQ
    refine ⟨hy',hrQ ?_⟩
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact (abs_le.mpr ht).trans_lt (by dsimp [δ]; linarith)
  refine ⟨U,δ,hP₀ (mem_singleton y₀),hδ,?_,?_,?_⟩
  · rintro x ⟨⟨y,t⟩,⟨hy',ht⟩,rfl⟩
    have h := hrect y t hy' ⟨ht.1,ht.2.trans hδ.le⟩
    rw [B.convexHull_eq_nonneg_coord]
    intro i
    cases i with
    | none => rw [C.apex_on_cylinder A B hv]; exact mul_nonneg_of_nonpos_of_nonpos ht.2 hs.le
    | some i => exact (mem_iInter.mp h.2.1 i).le
  · rintro x ⟨⟨y,t⟩,⟨hy',ht⟩,rfl⟩
    have h := hrect y t hy' ⟨(neg_nonpos.mpr hδ.le).trans ht.1,ht.2⟩
    rw [B'.convexHull_eq_nonneg_coord]
    intro i
    cases i with
    | none => rw [C.apex_on_cylinder A B' hv']; exact mul_nonneg ht.1 hs'.le
    | some i => exact (mem_iInter.mp h.2.2 i).le
  · rintro x ⟨⟨y,t⟩,⟨hy',ht⟩,rfl⟩
    exact (hrect y t hy' ht).1

/-- Two disjoint actual simplex interiors on a common facet cannot have
both apices on the same signed normal side. The argument uses strict
barycentric coordinates at a nearby point, not an orientation heuristic. -/
theorem apexSlopes_opposite
    (B' : AffineBasis (Option (Fin (m+1))) ℝ (E (m+1)))
    (hv : ∀ j, B (some j) = C.point (A j) 0)
    (hv' : ∀ j, B' (some j) = C.point (A j) 0)
    (hdisj : Disjoint (interior (convexHull ℝ (range B)))
      (interior (convexHull ℝ (range B'))))
    (y₀ : FacetBase m) (hy : ∀ i, 0 < A.coord i y₀) :
    (C.apexSlope B < 0 ∧ 0 < C.apexSlope B') ∨
      (0 < C.apexSlope B ∧ C.apexSlope B' < 0) := by
  have hn := C.apexSlope_ne_zero A B hv
  have hn' := C.apexSlope_ne_zero A B' hv'
  let V : Set ℝ := (⋂ i : Fin (m+1), {t | 0 < B.coord (some i) (C.point y₀ t)}) ∩
    (⋂ i : Fin (m+1), {t | 0 < B'.coord (some i) (C.point y₀ t)})
  have hc : Continuous (C.point y₀) := continuous_iff_continuousAt.mpr fun t =>
    (C.point_hasDerivAt y₀ t).continuousAt
  have hV : IsOpen V := by
    apply IsOpen.inter
    · apply isOpen_iInter_of_finite; intro i
      exact isOpen_lt continuous_const ((continuous_barycentric_coord B (some i)).comp hc)
    · apply isOpen_iInter_of_finite; intro i
      exact isOpen_lt continuous_const ((continuous_barycentric_coord B' (some i)).comp hc)
  have hz : (0:ℝ) ∈ V := by
    constructor
    · apply mem_iInter.mpr; intro i
      change 0 < B.coord (some i) (C.point y₀ 0)
      rw [C.barycentric_on_plane A B hv]; exact hy i
    · apply mem_iInter.mpr; intro i
      change 0 < B'.coord (some i) (C.point y₀ 0)
      rw [C.barycentric_on_plane A B' hv']; exact hy i
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hz)
  have hcontr (t : ℝ) (ht : t ∈ V) (h1 : 0 < t*C.apexSlope B)
      (h2 : 0 < t*C.apexSlope B') : False := by
    have hleft : C.point y₀ t ∈ interior (convexHull ℝ (range B)) := by
      rw [B.interior_convexHull]
      intro i
      cases i with
      | none => rw [C.apex_on_cylinder A B hv]; exact h1
      | some i => exact mem_iInter.mp ht.1 i
    have hright : C.point y₀ t ∈ interior (convexHull ℝ (range B')) := by
      rw [B'.interior_convexHull]
      intro i
      cases i with
      | none => rw [C.apex_on_cylinder A B' hv']; exact h2
      | some i => exact mem_iInter.mp ht.2 i
    exact Set.disjoint_left.mp hdisj hleft hright
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · rcases lt_or_gt_of_ne hn' with hneg' | hpos'
    · exfalso
      have ht : -r/2 ∈ V := by
        apply hrV
        rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_neg (by linarith : -r/2 < 0)]
        linarith
      exact hcontr _ ht (mul_pos_of_neg_of_neg (by linarith) hneg)
        (mul_pos_of_neg_of_neg (by linarith) hneg')
    · exact Or.inl ⟨hneg,hpos'⟩
  · rcases lt_or_gt_of_ne hn' with hneg' | hpos'
    · exact Or.inr ⟨hpos,hneg'⟩
    · exfalso
      have ht : r/2 ∈ V := by
        apply hrV
        rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by linarith : 0 < r/2)]
        linarith
      exact hcontr _ ht (mul_pos (by linarith) hpos) (mul_pos (by linarith) hpos')

/-- Either orientation of the shared chart provides the required slab
with the first cell on the negative side. -/
def reverseNormal : FlatFacetChart m := ⟨flipFacetNormal C.orthogonal,C.origin⟩

@[simp] theorem reverseNormal_point (y : FacetBase m) (t : ℝ) :
    C.reverseNormal.point y t = C.point y (-t) := rfl

theorem reverseNormal_normal : C.reverseNormal.normal = -C.normal := by
  change C.orthogonal (WithLp.toLp 2 ((0:FacetBase m),-(1:ℝ))) =
    -C.orthogonal (WithLp.toLp 2 ((0:FacetBase m),(1:ℝ)))
  rw [← map_neg, ← WithLp.toLp_neg]
  simp

theorem reverseNormal_apexSlope : C.reverseNormal.apexSlope B = -C.apexSlope B := by
  unfold apexSlope
  rw [reverseNormal_normal,map_neg]

theorem exists_two_sided_cylinder_of_matching_bases
    (B' : AffineBasis (Option (Fin (m+1))) ℝ (E (m+1)))
    (hv : ∀ j, B (some j) = C.point (A j) 0)
    (hv' : ∀ j, B' (some j) = C.point (A j) 0)
    (hdisj : Disjoint (interior (convexHull ℝ (range B)))
      (interior (convexHull ℝ (range B'))))
    (Ω : TopologicalSpace.Opens (E (m+1))) (y₀ : FacetBase m)
    (hy : ∀ i, 0 < A.coord i y₀) (hΩ : C.point y₀ 0 ∈ Ω) :
    ∃ (D : FlatFacetChart m) (U : TopologicalSpace.Opens (FacetBase m)) (δ : ℝ),
      y₀ ∈ U ∧ 0 < δ ∧
      D.cylinder (U : Set (FacetBase m)) (-δ) 0 ⊆ convexHull ℝ (range B) ∧
      D.cylinder (U : Set (FacetBase m)) 0 δ ⊆ convexHull ℝ (range B') ∧
      D.cylinder (U : Set (FacetBase m)) (-δ) δ ⊆ (Ω : Set (E (m+1))) := by
  rcases C.apexSlopes_opposite A B B' hv hv' hdisj y₀ hy with ⟨hm,hp⟩ | ⟨hp,hm⟩
  · exact ⟨C,C.exists_signed_two_sided_cylinder A B B' hv hv' hm hp Ω y₀ hy hΩ⟩
  · let D := C.reverseNormal
    have hD (y : FacetBase m) : D.point y 0 = C.point y 0 := by
      simp [D]
    refine ⟨D,D.exists_signed_two_sided_cylinder A B B'
      (fun j => (hv j).trans (hD (A j)).symm)
      (fun j => (hv' j).trans (hD (A j)).symm) ?_ ?_ Ω y₀ hy (by rwa [hD])⟩
    · rw [reverseNormal_apexSlope]; exact neg_neg_of_pos hp
    · rw [reverseNormal_apexSlope]; exact neg_pos.mpr hm

end FlatFacetChart
end RitzPk
