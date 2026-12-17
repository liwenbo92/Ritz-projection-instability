import RitzPk.Completion.Public.ReturnHull
import RitzPk.Completion.Geometry.ReturnIndices
import RitzPk.Completion.Public.TwinActive
import RitzMain.Realization.CutSimilarityCovariance

/-!
In the active simplex the old cumulative chart is a translate of one
fixed linear frame at scale 2^(-m). Thus the finite model estimate loses
the frame constant only once. The change of coordinates is in reference
space, before applying any of the original physical forward maps.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Twin
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.SmoothCut
open RitzPk.Completion.Geometry PersistentReference Set Metric
open scoped Classical

variable {d m a b : ℕ} {Ω : TopologicalSpace.Opens (E d)} {R : FixedRealization Ω}
  {I : Grid.InitialReservoir R} (X : Active I m)

namespace Active

abbrev current := orderedReferenceBasis X.subdivision.mesh X.order X.active

def origin := X.offset + dyadic m • I.basis 0

theorem macro_eq :
    macroReferenceMap X.current = (cutPhysicalSimilarity X.offset (dyadic m)
      (dyadic_pos m)).toAffineMap.comp (macroReferenceMap I.basis) := by
  apply AffineMap.ext_on (chainBasis (Equiv.refl (Fin d))).tot
  rintro _ ⟨i,rfl⟩
  simp only [chainBasis_apply,AffineMap.comp_apply,macroReferenceMap_chainVertex]
  exact (X.basis_eq i).trans (cutPhysicalSimilarity_apply _ _ _ _).symm

theorem macro_formula (x : Transition.Point d) :
    macroReferenceMap X.current x = X.origin + dyadic m • macroLinearEquiv I.basis x := by
  rw [X.macro_eq,AffineMap.comp_apply,macroReferenceMap_eq_affineLinear I.basis,
    affineLinear_apply]
  change cutPhysicalSimilarity X.offset (dyadic m) (dyadic_pos m)
    (I.basis 0 + macroLinearEquiv I.basis x) = _
  rw [cutPhysicalSimilarity_apply,smul_add,origin,add_assoc]

theorem macro_image (s : Finset (Transition.Point d)) :
    macroReferenceMap X.current '' convexHull ℝ (s : Set (Transition.Point d)) =
      (fun y => X.origin + dyadic m • y) '' Transition.carrier (macroLinearEquiv I.basis) s := by
  unfold Transition.carrier
  rw [Set.image_image]
  exact Set.image_congr (fun x _ => X.macro_formula x)

/-- The ordered bases are literal copies at the absolute level. Both
the previous level and the boundary jump disappear from their location. -/
theorem position_step (ha : d+5 ≤ a) (t : Bool) (j : Fin (d+1)) :
    macroGridCellBasis X.current (2^a) (Transition.count_pos a)
      (Chamber.Digits.address d m ha t) (Equiv.refl (Fin d)) j =
      shiftAt I (m+a) t + dyadic (m+a) • I.basis j := by
  let v := Chamber.Digits.address d m ha t
  let L := macroLinearEquiv I.basis
  have hL (j : Fin (d+1)) :
      L (chainBasis (Equiv.refl (Fin d)) j) = I.basis j - I.basis 0 := by
    have h := macroReferenceMap_chainVertex I.basis j
    rw [macroReferenceMap_eq_affineLinear,affineLinear_apply] at h
    rw [chainBasis_apply]
    exact eq_sub_of_add_eq (by rw [add_comm]; exact h)
  have hm : dyadic (m+a) = dyadic m * dyadic a := by unfold dyadic; rw [pow_add]
  have horigin : X.origin + dyadic m • L (gridOrigin v) =
      macroReferenceMap I.basis (Chamber.Digits.position d (m+a) t) := by
    rw [← Chamber.Digits.compose d m ha t,origin,X.aligned,shiftAt,sub_add_cancel,
      macroReferenceMap_eq_affineLinear,affineLinear_apply,affineLinear_apply,
      map_add,map_smul,add_assoc]
  have hv : Transition.basis v (Equiv.refl (Fin d)) j =
      gridOrigin v + dyadic a • chainBasis (Equiv.refl (Fin d)) j := by
    rw [← Transition.inv_scale]
    exact gridCellBasis_apply (2^a) (Transition.count_pos a) v (Equiv.refl (Fin d)) j
  change macroReferenceMap X.current (Transition.basis v (Equiv.refl (Fin d)) j) = _
  rw [hv,X.macro_formula,shiftAt,← horigin]
  change X.origin + dyadic m • L (gridOrigin v +
    dyadic a • chainBasis (Equiv.refl (Fin d)) j) = _
  rw [map_add,map_smul,hL,smul_add,smul_smul,← hm,smul_sub]
  abel

end Active

def Measured (I : Grid.InitialReservoir R) (M : ℝ) : Prop :=
  ∀ a b (K : Transition.Mesh d), Transition.UsesCenters a b K →
    ∀ s ∈ K.faces, s.card = d+1 →
      dyadic b * M⁻¹ ≤ physicalInradius (Transition.carrier (macroLinearEquiv I.basis) s) ∧
      dyadic b * M⁻¹ ≤ diam (Transition.carrier (macroLinearEquiv I.basis) s) ∧
      diam (Transition.carrier (macroLinearEquiv I.basis) s) ≤ dyadic a * M ∧
      diam (Transition.carrier (macroLinearEquiv I.basis) s) /
        physicalInradius (Transition.carrier (macroLinearEquiv I.basis) s) ≤ M^2

theorem measured_exists (hd : 0 < d) (I : Grid.InitialReservoir R) :
    ∃ M : ℝ, 0 < M ∧ Measured I M := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  letI : Nontrivial (E d) := inferInstance
  exact Transition.uniform_transition_bounds (macroLinearEquiv I.basis)

theorem measured_cell (hd : 0 < d) {M : ℝ} (hM : 0 < M) (h : Measured I M)
    {K : Transition.Mesh d} (hc : Transition.UsesCenters a b K)
    {s : Finset (Transition.Point d)} (hs : s ∈ K.faces) (hcard : s.card = d+1)
    {Q : Set (E d)} (hQ : Q = macroReferenceMap X.current '' convexHull ℝ (s : Set _)) :
    M⁻¹ * (dyadic m * dyadic b) ≤ diam Q ∧
    diam Q ≤ M * dyadic (m+a) ∧ 0 < physicalInradius Q ∧
    diam Q / physicalInradius Q ≤ M^2 := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  letI : Nontrivial (E d) := inferInstance
  let L := macroLinearEquiv I.basis
  obtain ⟨hr,hl,hu,hq⟩ := h a b K hc s hs hcard
  have hn := Transition.carrier_nonempty L (K.nonempty_of_mem_faces hs)
  have hb := Transition.carrier_bounded L s
  have hp := dyadic_pos m
  have hm : dyadic (m+a) = dyadic m * dyadic a := by unfold dyadic; rw [pow_add]
  rw [hQ,X.macro_image,physicalInradius_similarity hn hb _ _ hp,diam_similarity _ _ _ hp]
  refine ⟨?_,?_,?_,?_⟩
  · exact (show M⁻¹ * (dyadic m * dyadic b) = dyadic m * (dyadic b * M⁻¹) by ring).le.trans
      (mul_le_mul_of_nonneg_left hl hp.le)
  · exact (mul_le_mul_of_nonneg_left hu hp.le).trans
      (by rw [hm]; exact le_of_eq (by ring))
  · exact mul_pos hp ((mul_pos (dyadic_pos b) (inv_pos.mpr hM)).trans_le hr)
  · rw [mul_div_mul_left _ _ hp.ne']
    exact hq

end RitzPk.Completion.Public.PolynomialHistory.Twin
