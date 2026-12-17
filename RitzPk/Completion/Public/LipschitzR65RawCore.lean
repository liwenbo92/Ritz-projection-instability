import RitzPk.Completion.Public.LipschitzR64Metric
import RitzPk.Completion.Public.QualitativeR64Cells

/-!
# A model on a restriction of a smooth original core cell

Use the affine Taylor polynomial of the parent. The child chart need
only agree on its own reference simplex. The shape estimate applies
directly to that reference simplex, without normalizing its vertices.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.Annular
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.AffineInterpolation
open RitzPk.Completion.Geometry CompatibleNodal Set Metric
open scoped NNReal Topology Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem core_model (P : FixedFlowHeight Ω) (hd : 0 < d)
    {D r B κ A : ℝ} (hD : 0 < D) (hr : 0 < r) (hB : 0 < B)
    (hκ : 0 < κ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {h : ℝ}, 0 < h →
      ∀ (T : MappedCell d), QualitativeFlow.Core P D T → Scaled T.forward T.refCell 1 A →
      ∀ (M : MappedMesh Ω) (i : Fin M.n),
        (M.T i).refCell ⊆ T.refCell →
        EqOn (M.T i).forward T.forward (M.T i).refCell →
        r*h ≤ diam (M.T i).refCell → diam (M.T i).refCell ≤ B*h →
        0 < physicalInradius (M.T i).refCell →
        diam (M.T i).refCell / physicalInradius (M.T i).refCell ≤ κ →
        Model M i C h := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  letI : Nontrivial (E d) := inferInstance
  let J := ((Fintype.card (Fin (d+1)) : ℝ)*κ)/r
  let C := max (D*B*B) (max (J*A) (D*B*A))
  have hJ : 0 ≤ J := by unfold J; positivity
  have hC : 0 < C := (mul_pos (mul_pos hD hB) hB).trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro h hh T hc hs M i hsub he hlo hup hpos hshape
  let R := M.T i
  let S := R.refCell
  have hi (x) (hx : x ∈ R.cell) (y) (hy : y ∈ R.cell) :
      dist (R.inverse x) (R.inverse y) ≤ A * dist x y := by
    have h' := (hs _ (hsub (R.mapsInverse hx)) _ (hsub (R.mapsInverse hy))).1
    rw [one_mul,← he (R.mapsInverse hx),← he (R.mapsInverse hy)] at h'
    change dist (R.inverse x) (R.inverse y) ≤
      A * dist (R.forward (R.inverse x)) (R.forward (R.inverse y)) at h'
    rwa [R.rightInverse hx,R.rightInverse hy] at h'
  have hdia (x) (hx : x ∈ S) (y) (hy : y ∈ S) : dist x y ≤ B*h :=
    (dist_le_diam_of_mem R.boundedRef hx hy).trans hup
  have hv : Convex ℝ S := by
    change Convex ℝ (M.T i).refCell
    rw [M.refSimplex i]
    exact convex_convexHull _ _
  let o := M.vertices i 0
  have ho : o ∈ S := reference_vertex_mem M i 0
  let L := fderiv ℝ T.forward o
  let p := firstOrderAffine o (T.forward o) L
  let g (x) := p x - T.forward x
  have hder (w) (hw : w ∈ S) :
      HasFDerivWithinAt g (L - fderiv ℝ T.forward w) S w := by
    have hp : HasFDerivAt (fun t => p t) L w := by
      simpa only [p,firstOrderAffine_apply,map_sub] using
        ((L.hasFDerivAt (x := w)).sub_const (L o)).const_add (T.forward o)
    exact (hp.sub (hc.diff w (hsub hw)).hasFDerivAt).hasFDerivWithinAt
  have hvar (w) (hw : w ∈ S) : ‖L - fderiv ℝ T.forward w‖ ≤ D*(B*h) :=
    (hc.variation o (hsub ho) w (hsub hw)).trans
      (mul_le_mul_of_nonneg_left (hdia o ho w hw) hD.le)
  have hres (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      dist (p x - (M.T i).forward x) (p y - (M.T i).forward y) ≤ D*(B*h)*dist x y := by
    rw [he hx,he hy,dist_eq_norm,dist_eq_norm]
    exact hv.norm_image_sub_le_of_norm_hasFDerivWithin_le hder hvar hy hx
  refine ⟨?_,p,?_,?_⟩
  · let G := ∑ v, ‖coordDerivative (referenceBasis M i) v‖
    have hg : G*h ≤ J := by
      rw [← referenceBasis_hull M i] at hpos hshape
      have hj := sum_coordDerivative_mul_diam_le_of_shape (referenceBasis M i) hpos hshape
      rw [referenceBasis_hull] at hj
      have hG : 0 ≤ G := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      refine (le_div_iff₀ hr).mpr ?_
      rw [mul_assoc,mul_comm h]
      exact (mul_le_mul_of_nonneg_left hlo hG).trans hj
    intro x hx y hy
    refine (mul_le_mul hg (hi _ hx _ hy) dist_nonneg hJ).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) dist_nonneg
  · intro x hx
    have ho' : p o - (M.T i).forward o = 0 := by rw [he ho]; simp [p]
    have h' := hres x hx o ho
    rw [ho',dist_zero_right] at h'
    rw [dist_comm,dist_eq_norm]
    refine (h'.trans (mul_le_mul_of_nonneg_left (hdia x hx o ho) (by positivity))).trans ?_
    calc
      _ = D*B*B*h^2 := by ring
      _ ≤ C*h^2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · intro x hx y hy
    have h' := (hres _ ((M.T i).mapsInverse hx) _ ((M.T i).mapsInverse hy)).trans
      (mul_le_mul_of_nonneg_left (hi x hx y hy) (by positivity))
    rw [(M.T i).rightInverse hx,(M.T i).rightInverse hy] at h'
    refine h'.trans ?_
    calc
      _ = D*B*A*h*dist x y := by ring
      _ ≤ C*h*dist x y := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) hh.le) dist_nonneg

end RitzPk.Completion.Public.Annular
