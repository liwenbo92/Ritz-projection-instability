import RitzPk.Completion.Public.RegularFilteredComposition
import RitzPk.Completion.Public.RegularFilteredForward
import RitzPk.Completion.Public.RegularFilteredWeight
import RitzMain.Realization.CutSimilarityCovariance

/-!
# Diameter scaling of the forward derivative and inverse chart

A bound for the derivative of the forward chart divided by the cell
diameter uses only positive orders of that chart. The inverse conversion
uses an affine equivalence of the whole ambient space, so it also applies
at points on the cell boundary.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FilteredLift
open RitzMain.Analysis.Sobolev RitzMain.Geometry.SmoothCut
open RitzPk.Completion.Geometry RegularPhysical Set Metric
open scoped Classical BigOperators

variable {d m n r : ℕ} {h K : ℝ}

/-- A bound at a single point suffices for every requested order below m. -/
theorem normalized_derivative_ball (G : RegularGeometryConstants) (hn : n < m)
    (f : E d → E d) (x : E d) (hf : ContDiffAt ℝ m f x)
    (hh : 0 < h) (hu : h ≤ 1)
    (hb : ∀ j : ℕ, 1 ≤ j → j ≤ m → ‖iteratedFDeriv ℝ j f x‖ ≤ G.forward j * h^j)
    (hK : ∀ i : ℕ, i ≤ n → G.forward (i+1) ≤ K) :
    JetBall n K (fun z => h⁻¹ • fderiv ℝ f z) x := by
  have hf' : ContDiffAt ℝ (↑(n+1 : ℕ)) f x :=
    hf.of_le (by exact_mod_cast (show n+1 ≤ m from hn))
  have hd := HigherHolder.derivative hf'
  have hc : ContDiffAt ℝ n (fun _ : E d => h⁻¹) x := contDiffAt_const
  refine ⟨hc.smul hd,?_⟩
  intro i hi
  have hdi : ContDiffAt ℝ i (fderiv ℝ f) x := hd.of_le (by exact_mod_cast hi)
  let T := h⁻¹ • ContinuousLinearMap.id ℝ (E d →L[ℝ] E d)
  have hT (v : E d →L[ℝ] E d) : ‖T v‖ ≤ h⁻¹ * ‖v‖ := by
    change ‖h⁻¹ • v‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh)] <;> exact le_rfl
  have hI : ‖(AffineMap.id ℝ (E d)).linear.toContinuousLinearMap‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul] <;> exact le_rfl
  have hscale := jet_linear (x := x) (f := fderiv ℝ f) (n := i)
    (AffineMap.id ℝ (E d)) T (inv_pos.mpr hh).le zero_le_one hT hI hdi
  simp only [AffineMap.id_apply,one_pow,mul_one] at hscale
  have htop := hb (i+1) (Nat.succ_pos i) (by omega)
  rw [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,LinearIsometryEquiv.norm_map] at htop
  apply hscale.trans
  calc
    _ ≤ h⁻¹ * (G.forward (i+1) * h^(i+1)) :=
      mul_le_mul_of_nonneg_left htop (inv_pos.mpr hh).le
    _ = G.forward (i+1) * h^i := by
      rw [pow_succ]
      field_simp [hh.ne'] <;> ring
    _ ≤ G.forward (i+1) := mul_le_of_le_one_right (G.forward_pos _).le (pow_le_one₀ hh.le hu)
    _ ≤ K := hK i hi

/-- Select the constant before the mesh, stage, cell and evaluation point. -/
theorem forward_ball (G : RegularGeometryConstants) (hn : n < m) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : TopologicalSpace.Opens (E d)} (M : ℕ → MappedMesh Ω)
      (X : ForwardMaps M m G), (∀ j, (M j).maxDiameter ≤ 1) →
      ∀ j i, 0 < diam ((M j).T i).cell → ∀ x ∈ ((M j).T i).refCell,
        JetBall n K (fun z => (diam ((M j).T i).cell)⁻¹ • fderiv ℝ ((M j).T i).forward z) x := by
  let s := Finset.range (n+1)
  have hs : 0 ≤ ∑ r ∈ s, G.forward (r+1) :=
    Finset.sum_nonneg (fun r _ => (G.forward_pos _).le)
  refine ⟨1 + ∑ r ∈ s, G.forward (r+1),add_pos_of_pos_of_nonneg zero_lt_one hs,?_⟩
  intro Ω M X hmax j i hh x hx
  let P := X.forwardRegular j i
  have hu : diam ((M j).T i).cell ≤ (M j).maxDiameter :=
    le_csSup (M j).diameterValues_finite.bddAbove (Set.mem_range_self i)
  apply normalized_derivative_ball G hn ((M j).T i).forward x
    (P.regular.contDiffAt (P.neighborhood_open.mem_nhds (P.contains hx))) hh
    (hu.trans (hmax j)) (fun r hr hrm => X.forwardBound r hr hrm j i x hx)
  intro r hr
  have hm : r ∈ s := Finset.mem_range.mpr (Nat.lt_succ_of_le hr)
  exact (Finset.single_le_sum (fun a _ => (G.forward_pos (a+1)).le) hm).trans
    (le_add_of_nonneg_left zero_le_one)

/-- Transfer a single order back to physical coordinates, without an
open inverse identity or an additional derivative of either chart. -/
theorem undilate (g : E d → E d) (y : E d) (hh : 0 < h)
    (hb : ‖iteratedFDeriv ℝ r (fun z : E d => g (y + h • z)) 0‖ ≤ K) :
    ‖iteratedFDeriv ℝ r g y‖ ≤ K * h ^ (-(r : ℝ)) := by
  let A := cutPhysicalSimilarity y h hh
  let v := fun z : E d => g (y + h • z)
  have hA (z : E d) : A z = y + h • z := cutPhysicalSimilarity_apply y h hh z
  have he : v ∘ A.symm = g := by
    funext z
    change g (y + h • A.symm z) = g z
    rw [← hA,A.apply_symm_apply]
  have hz : A.symm y = 0 := by
    apply A.injective
    rw [A.apply_symm_apply,hA,smul_zero,add_zero]
  have hL : ‖A.symm.linear.toContinuousLinearMap‖ ≤ h⁻¹ := by
    apply ChildAffine.linear_norm_of_dist A.symm (inv_pos.mpr hh).le
    intro a b
    have hs (u w : E d) : dist (A u) (A w) = h * dist u w := by
      rw [hA, hA, dist_add_left,dist_eq_norm,← smul_sub,norm_smul,
        dist_eq_norm,
        Real.norm_eq_abs,abs_of_pos hh]
    have ht := hs (A.symm a) (A.symm b)
    rw [A.apply_symm_apply,A.apply_symm_apply] at ht
    rw [ht,← mul_assoc,inv_mul_cancel₀ hh.ne',one_mul] <;> exact le_rfl
  have hd := ChildAffine.iteratedFDeriv_comp_affine_norm v A.symm r y
  rw [he,hz] at hd
  rw [Real.rpow_neg hh.le,Real.rpow_natCast,← inv_pow]
  exact hd.trans (mul_le_mul hb (pow_le_pow_left₀ (norm_nonneg _) hL r)
    (pow_nonneg (norm_nonneg _) _) ((norm_nonneg _).trans hb))

end RitzPk.Completion.Public.FilteredLift
