import RitzPk.Completion.Public.LipschitzAnnularSecants
import RitzPk.Completion.Public.FacetAtlas

/-!
# Affine comparison without a smooth chart across adjacent annuli

Use the fixed collection of smooth macro-facet maps. The reference
coordinate change may be singular. Only the oscillation and the
two-point metric bound of its values on the actual tile enter here.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.Annular
open RitzMain.Analysis.Sobolev RitzMain.Geometry.AffineInterpolation Set Metric
open RitzPk.Completion.Geometry CompatibleNodal
open scoped Classical NNReal Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}
  {M : MappedMesh Ω} {i : Fin M.n} {C h : ℝ}

/-- This constant is chosen once from the fixed smooth atlas. -/
def curvature (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy) : ℝ≥0 :=
  Classical.choose (P.atlas_uniform Q)

/-- With affine scalar height use the last two coordinates (1,height).
With normalized time on a base prism use (time,height). In either
case the angular coordinates live in the same old facet. -/
def AtlasTile (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (M : MappedMesh Ω) (i : Fin M.n) (C h : ℝ) : Prop :=
  (∀ x ∈ (M.T i).cell, ∀ y ∈ (M.T i).cell,
    (∑ a, ‖coordDerivative (referenceBasis M i) a‖) * h *
      dist ((M.T i).inverse x) ((M.T i).inverse y) ≤ C * dist x y) ∧
  ∃ z : Q.Flag, ∃ T : E d →ᵃ[ℝ] (E d × ℝ × ℝ),
    MapsTo T (M.T i).refCell (P.atlasBox Q z) ∧
    EqOn (P.atlasMap Q z ∘ T) (M.T i).forward (M.T i).refCell ∧
    ∃ b : ℝ, 0 < b ∧ (curvature P Q : ℝ) * b^2 ≤ C ∧
      ∀ x ∈ (M.T i).refCell, ∀ y ∈ (M.T i).refCell,
        dist (T x) (T y) ≤ b*h ∧
        dist (T x) (T y) ≤ b*dist ((M.T i).forward x) ((M.T i).forward y)

/-- The derivative is taken in a smooth macro box, never on an
interface of the unflattened realization. -/
theorem AtlasTile.model (W : AtlasTile P Q M i C h) (hh : 0 < h) : Model M i C h := by
  obtain ⟨hi,z,T,ht,hf,b,hb,hc,hw⟩ := W
  let G := P.atlasMap Q z
  let K := curvature P Q
  let V := T '' (M.T i).refCell
  have hV : Convex ℝ V := by
    have h : Convex ℝ (M.T i).refCell := by
      rw [M.refSimplex]; exact convex_convexHull ℝ _
    exact h.affine_image _
  have hm : V ⊆ P.atlasBox Q z := by
    rintro _ ⟨x,hx,rfl⟩
    exact ht hx
  let x₀ := M.vertices i 0
  have hx₀ := reference_vertex_mem M i 0
  let o := T x₀
  let L := fderiv ℝ G o
  let p := firstOrderAffine o (G o) L
  let r := fun w => p w - G w
  have ho : o ∈ V := mem_image_of_mem T hx₀
  have hder := Classical.choose_spec (P.atlas_uniform Q) z
  have hd (w) (hw' : w ∈ V) :
      HasFDerivWithinAt r (L - fderiv ℝ G w) V w := by
    have hp : HasFDerivAt (fun t => p t) L w := by
      simpa only [p,firstOrderAffine_apply,map_sub] using
        ((L.hasFDerivAt (x := w)).sub_const (L o)).const_add (G o)
    exact (hp.sub ((hder.1 w (hm hw')).differentiableAt
      (by norm_num)).hasFDerivAt).hasFDerivWithinAt
  have hl (w) (hw' : w ∈ V) : ‖L - fderiv ℝ G w‖ ≤ (K : ℝ)*(b*h) := by
    rw [← dist_eq_norm]
    apply (hder.2.dist_le_mul o (hm ho) w (hm hw')).trans
    apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
    obtain ⟨x,hx,rfl⟩ := hw'
    exact (hw x₀ hx₀ x hx).1
  have hr (x) (hx : x ∈ (M.T i).refCell) (y) (hy : y ∈ (M.T i).refCell) :
      dist (p (T x) - (M.T i).forward x) (p (T y) - (M.T i).forward y) ≤
        (K : ℝ)*(b*h)*dist (T x) (T y) := by
    rw [← hf hx,← hf hy,dist_eq_norm,dist_eq_norm]
    exact hV.norm_image_sub_le_of_norm_hasFDerivWithin_le hd hl
      (mem_image_of_mem T hy) (mem_image_of_mem T hx)
  have he : p (T x₀) - (M.T i).forward x₀ = 0 := by
    have he' : (M.T i).forward x₀ = G o := (hf hx₀).symm
    rw [he']
    change p o - G o = 0
    simp [p]
  have step (u : ℝ) (hu : 0 ≤ u) : (K : ℝ)*(b*h)*(b*u) ≤ C*h*u := by
    calc
      _ = (K : ℝ)*b^2*h*u := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hh.le) hu
  refine ⟨hi,p.comp T,?_,?_⟩
  · intro x hx
    have h' := hr x hx x₀ hx₀
    rw [he,dist_zero_right] at h'
    rw [dist_comm,AffineMap.comp_apply,dist_eq_norm]
    exact h'.trans ((mul_le_mul_of_nonneg_left (hw x hx x₀ hx₀).1 (by positivity)).trans
      ((step h hh.le).trans_eq (by ring)))
  intro x hx y hy
  have h' := (hr _ ((M.T i).mapsInverse hx) _ ((M.T i).mapsInverse hy)).trans
    (mul_le_mul_of_nonneg_left (hw _ ((M.T i).mapsInverse hx) _ ((M.T i).mapsInverse hy)).2
      (by positivity))
  rw [(M.T i).rightInverse hx,(M.T i).rightInverse hy] at h'
  exact h'.trans (step _ dist_nonneg)

end RitzPk.Completion.Public.Annular
