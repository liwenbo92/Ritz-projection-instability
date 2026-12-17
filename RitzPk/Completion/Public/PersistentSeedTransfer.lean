import RitzPk.Completion.Public.PersistentSeedParameters
import RitzPk.Completion.Public.AvailableHostCertificates
import RitzPk.Completion.Geometry.PersistentFrozenHosts
import RitzPk.Completion.Geometry.SuppliedFamilyPlacedBoundary

/-! The physical reservoir is a single fixed affine simplex. Return
its physical filling to the *original* coordinates of the current
sibling by the fixed inverse followed by the actual dyadic homothety.
This avoids any ordering assumption on the boundary vertices. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.SeedGrid
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzMain.Geometry.Collar
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open RitzPk.Completion.Geometry.PersistentReference
open Set Metric MeasureTheory
open scoped Classical

variable {n k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {S : EnclosedSeed (n+1) k} {hk : 0 < k} {K : S.CanonicalInputs hk}

open AvailableHost PersistentFrozen RitzMain.Geometry.SmoothCut

/-- Use the original chart, so its equality on every sibling follows
from the raw subdivision law, even when the current sibling is not an
immediate child of the initial reservoir. -/
structure Chart (I : Grid.InitialReservoir R) where
  f : E (n+1) ≃ᵃ[ℝ] E (n+1)
  parent : EqOn (R.mesh.T (I.subdivision.parent I.cell)).forward f
    (R.mesh.T (I.subdivision.parent I.cell)).refCell
  C : ℝ
  positive : 0 < C
  distBounds : ∀ x y, dist x y / C ≤ dist (f.symm x) (f.symm y) ∧
    dist (f.symm x) (f.symm y) ≤ C * dist x y

theorem chart_exists (I : Grid.InitialReservoir R)
    (ha : R.mesh.WholeMapAffine (I.subdivision.parent I.cell)) : Nonempty (Chart I) := by
  let f := chartEquiv R.mesh _ ha
  obtain ⟨L,hL⟩ := f.toAffineMap.lipschitzWith_of_finiteDimensional
  obtain ⟨J,hJ⟩ := f.symm.toAffineMap.lipschitzWith_of_finiteDimensional
  let C : ℝ := max (max (L : ℝ) J) 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨⟨f,chartEquiv_forward R.mesh _ ha,C,hC,?_⟩⟩
  intro x y
  have hl : (L : ℝ) ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hj : (J : ℝ) ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  constructor
  · rw [div_le_iff₀ hC, mul_comm _ C]
    have h : dist (f (f.symm x)) (f (f.symm y)) ≤ (L : ℝ) * dist (f.symm x) (f.symm y) :=
      hL.dist_le_mul _ _
    rw [f.apply_symm_apply, f.apply_symm_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_right hl dist_nonneg)
  · exact (hJ.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right hj dist_nonneg)

namespace Chart
variable (T : Chart I) {q : ℕ}

include T in
theorem affine : I.subdivision.mesh.WholeMapAffine I.cell := by
  refine ⟨T.f.toAffineMap,?_⟩
  intro x hx
  rw [I.subdivision.forward_eq]
  exact T.parent (I.subdivision.referenceInto _ hx)

theorem support : T.f '' affineBasisHull I.basis = I.support := by
  rw [Grid.InitialReservoir.basis, orderedReferenceBasis_hull,
    Grid.InitialReservoir.support, ← FixedChart.forward_image, I.subdivision.forward_eq]
  exact ((T.parent.mono (I.subdivision.referenceInto I.cell)).image_eq).symm

def back (m : ℕ) : E (n+1) ≃ᵃ[ℝ] E (n+1) :=
  T.f.symm.trans (siblingSimilarity I m)

def shift (m : ℕ) : E (n+1) := T.f (siblingCenter I m) - dyadic m • T.f 0

theorem conjugate (m : ℕ) (x : E (n+1)) :
    T.f (T.back m x) = physicalSectionScale (T.shift m) (dyadic m) x := by
  have e : T.f.linear (T.f.symm x) + T.f 0 = x := by
    have a : T.f (T.f.symm x) = T.f.linear (T.f.symm x) + T.f 0 := by
      simpa only [vadd_eq_add,add_zero] using! T.f.toAffineMap.map_vadd 0 (T.f.symm x)
    exact a.symm.trans (T.f.apply_symm_apply x)
  have g : T.f (dyadic m • T.f.symm x + siblingCenter I m) =
      dyadic m • T.f.linear (T.f.symm x) + T.f (siblingCenter I m) := by
    simpa only [vadd_eq_add,map_smul] using!
      T.f.toAffineMap.map_vadd (siblingCenter I m) (dyadic m • T.f.symm x)
  change T.f (siblingSimilarity I m (T.f.symm x)) =
    T.f (siblingCenter I m) - dyadic m • T.f 0 + dyadic m • x
  rw [siblingSimilarity,cutPhysicalSimilarity_apply,add_comm (siblingCenter I m),g,
    eq_sub_iff_add_eq.mpr e,smul_sub]
  abel

theorem scaled (m : ℕ) (x y : E (n+1)) :
    (dyadic m / T.C) * dist x y ≤ dist (T.back m x) (T.back m y) ∧
    dist (T.back m x) (T.back m y) ≤ (dyadic m * T.C) * dist x y := by
  simp only [back,AffineEquiv.trans_apply,siblingSimilarity_dist]
  constructor
  · calc
      _ = dyadic m * (dist x y / T.C) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (T.distBounds x y).1 (dyadic_pos m).le
  · rw [mul_assoc (dyadic m) T.C]
    exact mul_le_mul_of_nonneg_left (T.distBounds x y).2 (dyadic_pos m).le

variable (X : ReservoirState I q) (g : ℕ) (hg : 0 < g)

theorem back_image : T.back (q+g) '' I.support =
    ((X.fine g).mesh.T (X.host g hg)).refCell := by
  rw [← T.support, ← Set.image_comp]
  have he : T.back (q+g) ∘ T.f = siblingSimilarity I (q+g) := by
    funext x
    simp only [Function.comp_apply,back,AffineEquiv.trans_apply,AffineEquiv.symm_apply_apply]
  rw [he,siblingSimilarity_image X g hg]

theorem back_open : T.back (q+g) '' (hostOpen I.subdivision.mesh I.cell : Set (E (n+1))) =
    (FixedHost.referenceOpen (X.fine g).mesh (X.host g hg) : Set (E (n+1))) := by
  change T.back (q+g) '' interior I.support = interior _
  exact ((T.back (q+g)).toHomeomorphOfFiniteDimensional.image_interior _).trans
    (congrArg interior (T.back_image X g hg))

theorem sibling_chart : EqOn ((X.fine g).mesh.T (X.host g hg)).forward T.f
    ((X.fine g).mesh.T (X.host g hg)).refCell := by
  intro x hx
  change ((fineRaw X g).mesh.T (X.host g hg)).forward x = _
  rw [(fineRaw X g).forward_eq, fineRaw_host_parent X g hg]
  apply T.parent
  have h := (fineRaw X g).referenceInto (X.host g hg) hx
  rw [fineRaw_host_parent X g hg] at h
  exact h

theorem physical (U : Set (E (n+1))) (hu : U ⊆ I.support) :
    ((X.fine g).mesh.T (X.host g hg)).forward '' (T.back (q+g) '' U) =
      physicalSectionScale (T.shift (q+g)) (dyadic (q+g)) '' U := by
  have hs : T.back (q+g) '' U ⊆ ((X.fine g).mesh.T (X.host g hg)).refCell :=
    (Set.image_mono hu).trans_eq (T.back_image X g hg)
  rw [((T.sibling_chart X g hg).mono hs).image_eq, ← Set.image_comp]
  exact congrArg (fun f : E (n+1) → E (n+1) => f '' U) (funext (T.conjugate (q+g)))

include X hg in
theorem physical_open :
    physicalSectionScale (T.shift (q+g)) (dyadic (q+g)) '' interior I.support =
      (anchorOpen I (q+g) (by omega) : Set (E (n+1))) := by
  have h := T.physical X g hg I.support Subset.rfl
  rw [T.back_image X g hg, FixedChart.forward_image, host_cell_eq_anchor X g hg] at h
  let a := birthPlacement (T.shift (q+g)) (dyadic_pos (q+g))
  change a '' interior I.support = interior (anchorCell I (q+g) (by omega)).cell
  refine (a.toHomeomorphOfFiniteDimensional.image_interior _).trans ?_
  exact congrArg interior h.symm

end Chart

end RitzPk.Completion.Public.PolynomialHistory.SeedGrid
