import RitzMain.Realization.HostNodalDeformation
import RitzMain.Geometry.CenteredSimplexBoundary

/-! A global injection affine on each simplex transports the actual faces. -/

set_option autoImplicit false
open Set Metric
open scoped Classical
noncomputable section

namespace RitzMain.Geometry.Collar
open RitzMain.Analysis.Sobolev

variable {d : ℕ}

/-- Injectivity of an affine representative on an open set forces global
injectivity of its linear part. -/
theorem affineMap_injective_of_eqOn_of_interior_nonempty
    {f : E d → E d} (hf : Function.Injective f) (a : E d →ᵃ[ℝ] E d) {S : Set (E d)}
    (hS : (interior S).Nonempty) (ha : EqOn f a S) : Function.Injective a := by
  obtain ⟨c, hc⟩ := hS
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  rw [← a.linear_injective_iff, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  have hv0 : a.linear v = 0 := LinearMap.mem_ker.mp hv
  let t := r / (‖v‖ + 1)
  have hden : 0 < ‖v‖ + 1 := by positivity
  have ht : 0 < t := div_pos hr hden
  have hc' : t • v + c ∈ S := by
    apply hball
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht]
    change r / (‖v‖ + 1) * ‖v‖ < r
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith
  have hsame : a (t • v + c) = a c := by
    simpa only [vadd_eq_add, map_smul, hv0, smul_zero, zero_add] using a.map_vadd c (t • v)
  have he := hf ((ha hc').trans (hsame.trans (ha (interior_subset hc)).symm))
  have hv' : t • v = 0 := by
    simpa only [add_sub_cancel_right, sub_self] using congrArg (fun u => u - c) he
  exact (smul_eq_zero.mp hv').resolve_left ht.ne'

/-- Every face of the original triangulation admits an injective ambient
affine representative of the actual deformation on its whole hull. -/
def IsFaceAffine (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (f : E d → E d) : Prop :=
  ∀ s ∈ R.faces, ∃ a : E d →ᵃ[ℝ] E d, Function.Injective a ∧
    EqOn f a (convexHull ℝ (s : Set (E d)))

theorem isFaceAffine_of_topCells (R : _root_.Geometry.SimplicialComplex ℝ (E d))
    (hfinite : R.faces.Finite) (b : AffineBasis (Fin (d + 1)) ℝ (E d))
    (hspace : R.space = affineBasisHull b) {f : E d → E d} (hf : Function.Injective f)
    (ha : ∀ s : simplicialTopCells R, ∃ a : E d →ᵃ[ℝ] E d,
      EqOn f a (simplicialTopCellHull R s)) : IsFaceAffine R f := by
  have hdense : R.space ⊆ closure (interior R.space) := by
    rw [hspace]
    exact affineBasisHull_subset_closure_interior b
  intro s hs
  obtain ⟨t, ht, hst, hcard⟩ :=
    finite_complex_face_contained_full_face_of_dense_space_basis b R hfinite hdense hs
  let t' : simplicialTopCells R := ⟨t, ht, hcard⟩
  obtain ⟨a, hta⟩ := ha t'
  have hint : (interior (simplicialTopCellHull R t')).Nonempty := by
    change (interior (convexHull ℝ (t'.val : Set (E d)))).Nonempty
    rw [← range_physicalTopCellBasis R t']
    exact affineBasisHull_interior_nonempty (physicalTopCellBasis R t')
  exact ⟨a, affineMap_injective_of_eqOn_of_interior_nonempty hf a hint hta,
    hta.mono (convexHull_mono hst)⟩

theorem IsFaceAffine.mono {R K : _root_.Geometry.SimplicialComplex ℝ (E d)}
    {f : E d → E d} (hf : IsFaceAffine R f) (hK : K ≤ R) : IsFaceAffine K f :=
  fun s hs => hf s (hK hs)

theorem IsFaceAffine.hull_image {R : _root_.Geometry.SimplicialComplex ℝ (E d)}
    {f : E d → E d} (hf : IsFaceAffine R f) {s : Finset (E d)} (hs : s ∈ R.faces) :
    convexHull ℝ (s.image f : Set (E d)) = f '' convexHull ℝ (s : Set (E d)) := by
  obtain ⟨a, _, hfa⟩ := hf s hs
  have hv : EqOn f a (s : Set (E d)) := hfa.mono (subset_convexHull ℝ _)
  rw [Finset.coe_image, hv.image_eq, ← a.image_convexHull, ← hfa.image_eq]

set_option maxHeartbeats 800000 in
/-- The faces of the new complex are the literal vertex images, including
all their prescribed endpoint faces. -/
def piecewiseAffineComplexImage (R : _root_.Geometry.SimplicialComplex ℝ (E d))
    (f : E d → E d) (hf : Function.Injective f) (ha : IsFaceAffine R f) :
    _root_.Geometry.SimplicialComplex ℝ (E d) := by
  refine {
    faces := (fun s : Finset (E d) => s.image f) '' R.faces
    isRelLowerSet_faces := ?_
    indep := ?_
    inter_subset_convexHull := ?_ }
  · rintro t ⟨s, hs, rfl⟩
    refine ⟨(_root_.Geometry.SimplicialComplex.nonempty_of_mem_faces hs).image f, ?_⟩
    intro u hus hune
    obtain ⟨v, hvs, hvu⟩ := Finset.subset_image_iff.mp hus
    have hvne : v.Nonempty := by
      rw [← hvu, Finset.image_nonempty] at hune
      exact hune
    exact ⟨v, R.down_closed hs hvs hvne, hvu⟩
  · rintro t ⟨s, hs, rfl⟩
    obtain ⟨a, hai, hfa⟩ := ha s hs
    apply ((R.indep hs).map' a hai).range.mono
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨⟨x, hx⟩, (hfa (subset_convexHull ℝ _ hx)).symm⟩
  · rintro s t ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    have h := R.convexHull_inter_convexHull hu hv
    by_cases hne : (u ∩ v).Nonempty
    · have huv : u ∩ v ∈ R.faces := R.down_closed hu Finset.inter_subset_left hne
      have hvertices : (u.image f : Set (E d)) ∩ (v.image f : Set (E d)) =
          ((u ∩ v).image f : Set (E d)) := by
        simp only [Finset.coe_image, Finset.coe_inter, Set.image_inter hf]
      rw [hvertices, ha.hull_image huv, ha.hull_image hu, ha.hull_image hv,
        ← Set.image_inter hf, h, ← Finset.coe_inter]
    · have huv : u ∩ v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hdisj : convexHull ℝ (u : Set (E d)) ∩ convexHull ℝ (v : Set (E d)) = ∅ := by
        rw [h, ← Finset.coe_inter, huv, Finset.coe_empty, convexHull_empty]
      rw [ha.hull_image hu, ha.hull_image hv, ← Set.image_inter hf, hdisj, image_empty]
      exact empty_subset _

@[simp] theorem piecewiseAffineComplexImage_faces
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (f : E d → E d)
    (hf : Function.Injective f) (ha : IsFaceAffine R f) :
    (piecewiseAffineComplexImage R f hf ha).faces =
      (fun s : Finset (E d) => s.image f) '' R.faces := rfl

theorem piecewiseAffineComplexImage_space
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (f : E d → E d)
    (hf : Function.Injective f) (ha : IsFaceAffine R f) :
    (piecewiseAffineComplexImage R f hf ha).space = f '' R.space := by
  ext y
  constructor
  · intro hy
    obtain ⟨t, ht, hyt⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hy
    obtain ⟨s, hs, rfl⟩ := ht
    rw [ha.hull_image hs] at hyt
    obtain ⟨x, hxs, rfl⟩ := hyt
    exact ⟨x, R.convexHull_subset_space hs hxs, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
    refine _root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s.image f, ⟨s, hs, rfl⟩, ?_⟩
    rw [ha.hull_image hs]
    exact ⟨x, hxs, rfl⟩

theorem piecewiseAffineComplexImage_finite_faces
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (f : E d → E d)
    (hf : Function.Injective f) (ha : IsFaceAffine R f) (hfinite : R.faces.Finite) :
    (piecewiseAffineComplexImage R f hf ha).faces.Finite := hfinite.image _

theorem piecewiseAffineComplexImage_mono
    {R K : _root_.Geometry.SimplicialComplex ℝ (E d)} (hK : K ≤ R)
    {f : E d → E d} (hf : Function.Injective f) (ha : IsFaceAffine R f) :
    piecewiseAffineComplexImage K f hf (ha.mono hK) ≤ piecewiseAffineComplexImage R f hf ha :=
  Set.image_mono hK

theorem restrictComplex_piecewiseAffineComplexImage
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (f : E d → E d)
    (hf : Function.Injective f) (ha : IsFaceAffine R f) (S : Set (E d)) :
    restrictComplex (piecewiseAffineComplexImage R f hf ha) (f '' S) =
      piecewiseAffineComplexImage (restrictComplex R S) f hf
        (ha.mono (fun _ h => h.1)) := by
  ext t
  rw [restrictComplex_mem_faces, piecewiseAffineComplexImage_faces,
    piecewiseAffineComplexImage_faces]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, hsubset⟩
    refine ⟨s, ⟨hs, ?_⟩, rfl⟩
    simpa only [Finset.coe_image, Set.image_subset_image_iff hf] using hsubset
  · rintro ⟨s, ⟨hs, hsubset⟩, rfl⟩
    exact ⟨⟨s, hs, rfl⟩, by simpa only [Finset.coe_image] using Set.image_mono hsubset⟩

/-- Agreement on all vertices of a subcomplex forces pointwise agreement
with the identity on its entire carrier. -/
theorem IsFaceAffine.eqOn_id_of_eqOn_vertices {R : _root_.Geometry.SimplicialComplex ℝ (E d)}
    {f : E d → E d} (ha : IsFaceAffine R f)
    (hv : ∀ s ∈ R.faces, ∀ x ∈ s, f x = x) : EqOn f id R.space := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
  obtain ⟨a, _, hfa⟩ := ha s hs
  have h : EqOn a (AffineMap.id ℝ (E d)) (s : Set (E d)) := by
    intro z hz
    exact (hfa (subset_convexHull ℝ _ hz)).symm.trans (hv s hs z hz)
  exact (hfa hxs).trans (AffineMap.eqOn_affineSpan h (convexHull_subset_affineSpan _ hxs))

end RitzMain.Geometry.Collar
