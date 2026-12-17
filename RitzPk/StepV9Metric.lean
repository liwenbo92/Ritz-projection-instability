import RitzPk.Completion.Public.ReturnHull
import RitzPk.Completion.Geometry.ReturnIndices
import RitzPk.StepV9Active
import RitzMain.Realization.CutSimilarityCovariance

/-!
In the active simplex the old cumulative chart is a translate of one
fixed linear frame at scale 2^(-m). Thus the finite model estimate loses
the frame constant only once. The change of coordinates is in reference
space, before applying any of the original physical forward maps.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Centered
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.SmoothCut
open RitzPk.Completion.Geometry PersistentReference Set Metric
open scoped Classical
open RitzPk.FitV8.Step (site hull full)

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

theorem compose (t : Bool) (u : Transition.Point d) :
    macroReferenceMap X.current (site a (if t then 2 else 0) u) =
      shiftAt I (m+a) t + dyadic (m+a) • macroReferenceMap I.basis u := by
  have he : site a (if t then 2 else 0) u = position d a t + dyadic a • u := by
    ext i
    simp [position,FitV8.Step.site]; ring
  have hp : position d (m+a) t = position d m false + dyadic m • position d a t := by
    ext i
    simp [position,FitV8.Step.site,dyadic,pow_add]; ring
  rw [X.macro_formula,he,origin,X.aligned,shiftAt,shiftAt,hp,sub_add_cancel,
    macroReferenceMap_eq_affineLinear,affineLinear_apply,affineLinear_apply,affineLinear_apply,
    map_add,map_add,map_smul,map_smul,smul_add,smul_add,smul_smul,
    show dyadic (m+a) = dyadic m * dyadic a by unfold dyadic; rw [pow_add]]
  abel

end Active

theorem measured_cell (hd : 0 < d) {M : ℝ} (hM : 0 < M)
    {K : Transition.Mesh d} (hc : ∀ s ∈ full K, let S := macroLinearEquiv I.basis '' hull s
        dyadic b / M ≤ physicalInradius S ∧ dyadic b / M ≤ diam S ∧
        diam S ≤ dyadic a * M ∧ diam S / physicalInradius S ≤ M^2)
    {s : Finset (Transition.Point d)} (hs : s ∈ K.faces) (hcard : s.card = d+1)
    {Q : Set (E d)} (hQ : Q = macroReferenceMap X.current '' convexHull ℝ (s : Set _)) :
    M⁻¹ * (dyadic m * dyadic b) ≤ diam Q ∧
    diam Q ≤ M * dyadic (m+a) ∧ 0 < physicalInradius Q ∧
    diam Q / physicalInradius Q ≤ M^2 := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  letI : Nontrivial (E d) := inferInstance
  let L := macroLinearEquiv I.basis
  obtain ⟨hr,hl,hu,hq⟩ := hc s ⟨hs,hcard⟩
  simp only [div_eq_mul_inv] at hr hl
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

end RitzPk.Completion.Public.PolynomialHistory.Centered
