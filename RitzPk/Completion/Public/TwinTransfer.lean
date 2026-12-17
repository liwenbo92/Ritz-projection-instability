import RitzPk.Completion.Public.TwinActive
import RitzPk.Completion.Public.PersistentSeedInsertion

/-! Place the fixed physical bank into a translated level-m host in
the chosen hybrid subdivision. The host is determined by the absolute
coarse depth and the original affine chart, before the schedule. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Twin
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzMain.Geometry.Collar
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open RitzPk.Completion.Geometry.PersistentReference
open Set Metric MeasureTheory SeedGrid
open scoped Classical

variable {n k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {S : EnclosedSeed (n+1) k} {hk : 0 < k} {K : S.CanonicalInputs hk}

open AvailableHost RitzMain.Geometry.SmoothCut
variable {m a b : ℕ} {lo up κ : ℝ} {X : Active I m}
private theorem affine_interior (A : E (n+1) ≃ᵃ[ℝ] E (n+1)) (s : Set (E (n+1))) :
    A '' interior s = interior (A '' s) := by
  let e : E (n+1) ≃ₜ E (n+1) := {
    toEquiv := A.toEquiv
    continuous_toFun := A.toAffineMap.continuous_of_finiteDimensional
    continuous_invFun := A.symm.toAffineMap.continuous_of_finiteDimensional }
  exact e.image_interior s

/-- Physical translation of the host at absolute depth m. -/
def centerShift (T : Chart I) (m : ℕ) : E (n+1) :=
  T.f (shiftAt I m true) - dyadic m • T.f 0

def hostAt (T : Chart I) (m : ℕ) : Set (E (n+1)) :=
  physicalSectionScale (centerShift T m) (dyadic m) '' I.support

theorem hostAt_interior (T : Chart I) (m : ℕ) :
    physicalSectionScale (centerShift T m) (dyadic m) '' interior I.support =
      interior (hostAt T m) :=
  affine_interior (birthPlacement (centerShift T m) (dyadic_pos m)) I.support

theorem conjugate_point (T : Chart I) (s : E (n+1)) (m : ℕ) (x : E (n+1)) :
    T.f (s + dyadic m • x) =
      physicalSectionScale (T.f s - dyadic m • T.f 0) (dyadic m) (T.f x) := by
  have e : T.f.linear x + T.f 0 = T.f x := by
    simpa only [vadd_eq_add,add_zero] using! (T.f.toAffineMap.map_vadd 0 x).symm
  have g : T.f (dyadic m • x + s) = dyadic m • T.f.linear x + T.f s := by
    simpa only [vadd_eq_add,map_smul] using! T.f.toAffineMap.map_vadd s (dyadic m • x)
  rw [physicalSectionScale,add_comm s,g,eq_sub_iff_add_eq.mpr e,smul_sub]
  abel

theorem hostAt_eq (T : Chart I) (m : ℕ) :
    hostAt T m = T.f '' ((fun x => shiftAt I m true + dyadic m • x) '' affineBasisHull I.basis) := by
  rw [hostAt,← T.support,← Set.image_comp,← Set.image_comp]
  apply congrArg (fun f : E (n+1) → E (n+1) => f '' affineBasisHull I.basis)
  funext x
  exact (conjugate_point T (shiftAt I m true) m x).symm

namespace Jump
variable (J : Jump X a b lo up κ)

def sim : E (n+1) ≃ᵃ[ℝ] E (n+1) :=
  cutPhysicalSimilarity J.shift (dyadic (m+a)) (dyadic_pos _)

theorem sim_dist (x y : E (n+1)) :
    dist (J.sim x) (J.sim y) = dyadic (m+a)*dist x y := by
  simp only [sim,cutPhysicalSimilarity_apply]
  rw [dist_add_left,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (dyadic_pos _),dist_eq_norm]

theorem sub {t : Fin J.grid.mesh.n} (ht : J.grid.parent t = X.active) :
    (J.grid.mesh.T t).cell ⊆ (X.subdivision.mesh.T X.active).cell := by
  simpa only [ht] using! J.grid.physical_subset t

variable (T : Chart I)

def back : E (n+1) ≃ᵃ[ℝ] E (n+1) := T.f.symm.trans J.sim

def physicalShift : E (n+1) := T.f J.shift - dyadic (m+a) • T.f 0

theorem shift_eq : J.physicalShift T = centerShift T (m+a) := by
  rw [physicalShift,J.host_aligned,centerShift]

theorem conjugate (x : E (n+1)) :
    T.f (J.back T x) = physicalSectionScale (J.physicalShift T) (dyadic (m+a)) x := by
  change T.f (J.sim (T.f.symm x)) = _
  rw [sim,cutPhysicalSimilarity_apply,conjugate_point,T.f.apply_symm_apply,physicalShift]

theorem scaled (x y : E (n+1)) :
    (dyadic (m+a) / T.C) * dist x y ≤ dist (J.back T x) (J.back T y) ∧
    dist (J.back T x) (J.back T y) ≤ (dyadic (m+a) * T.C) * dist x y := by
  simp only [back,AffineEquiv.trans_apply,sim_dist]
  constructor
  · calc
      _ = dyadic (m+a) * (dist x y / T.C) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (T.distBounds x y).1 (dyadic_pos (m+a)).le
  · rw [mul_assoc (dyadic (m+a)) T.C]
    exact mul_le_mul_of_nonneg_left (T.distBounds x y).2 (dyadic_pos (m+a)).le

theorem back_image : J.back T '' I.support = (J.grid.mesh.T J.host).refCell := by
  rw [← T.support, ← Set.image_comp, J.host_eq]
  have h : J.back T ∘ T.f = fun x => J.shift + dyadic (m+a) • x := by
    funext x
    simp only [Function.comp_apply,back,sim,cutPhysicalSimilarity_apply,
      AffineEquiv.trans_apply,AffineEquiv.symm_apply_apply]
  rw [h]

theorem back_open : J.back T '' (hostOpen I.subdivision.mesh I.cell : Set (E (n+1))) =
    (FixedHost.referenceOpen J.grid.mesh J.host : Set (E (n+1))) := by
  change J.back T '' interior I.support = interior _
  rw [affine_interior,J.back_image T]

theorem host_chart : EqOn (J.grid.mesh.T J.host).forward T.f (J.grid.mesh.T J.host).refCell := by
  let U := X.subdivision.trans J.grid
  have hp : U.parent J.host = I.subdivision.parent I.cell := by
    change X.subdivision.parent (J.grid.parent J.host) = _
    rw [J.host_parent, X.parent_eq]
  intro x hx
  change (U.mesh.T J.host).forward x = _
  rw [U.forward_eq,hp]
  apply T.parent
  simpa only [hp] using U.referenceInto J.host hx

theorem physical (U : Set (E (n+1))) (hu : U ⊆ I.support) :
    (J.grid.mesh.T J.host).forward '' (J.back T '' U) =
      physicalSectionScale (J.physicalShift T) (dyadic (m+a)) '' U := by
  have hs : J.back T '' U ⊆ (J.grid.mesh.T J.host).refCell :=
    (Set.image_mono hu).trans_eq (J.back_image T)
  rw [((J.host_chart T).mono hs).image_eq, ← Set.image_comp]
  exact congrArg (fun f : E (n+1) → E (n+1) => f '' U) (funext (J.conjugate T))

theorem host_eq_hostAt : (J.grid.mesh.T J.host).cell = hostAt T (m+a) := by
  have h := J.physical T I.support Subset.rfl
  rw [J.back_image T,FixedChart.forward_image,J.shift_eq T] at h
  exact h

theorem physical_open :
    physicalSectionScale (J.physicalShift T) (dyadic (m+a)) '' interior I.support =
      interior (J.grid.mesh.T J.host).cell := by
  have h := J.physical T I.support Subset.rfl
  rw [J.back_image T, FixedChart.forward_image] at h
  let A := birthPlacement (J.physicalShift T) (dyadic_pos (m+a))
  change A '' interior I.support = _
  rw [affine_interior A]
  exact congrArg interior h.symm

open SuppliedFamily RitzMain.Geometry.OrderedRefinement
local instance (priority := high) decEqTwinTransfer : DecidableEq (E (n+1)) :=
  fun a b => Classical.propDecidable (a=b)
variable (D : Bank I K)

/-- The source generation is always J = j+1, including j = 0. -/
def filling (j : ℕ) :
    BoundaryFittedMesh (FixedHost.referenceOpen J.grid.mesh J.host) :=
  Host.referenceAffineMeshOn (J.back D.chart) (D.mesh (j+1)) (J.back_open D.chart)

theorem vertices :
    (basisCellVertices D.basis).image (J.back D.chart).toAffineMap =
      basisCellVertices (FixedChart.referenceBasis J.grid.mesh J.host) := by
  let e := J.back D.chart
  have hQ : (hostOpen I.subdivision.mesh I.cell : Set (E (n+1))) =
      interior (affineBasisHull D.basis) := by rw [D.hull] <;> rfl
  let M := Host.referenceAffineMeshOn e (unsplitReferenceTemplate D.basis hQ)
    (J.back_open D.chart)
  let N := referenceTemplate J.grid.mesh J.host
  apply meshFace_eq_of_hull_eq M N
  · exact simplicialComplexAffineImage_image_face (unsplitReferenceTemplate D.basis hQ).complex
      e.toAffineMap e.injective (fullSimplexComplex_cell_mem D.basis)
  · exact fullSimplexComplex_cell_mem (FixedChart.referenceBasis J.grid.mesh J.host)
  · rw [convexHull_finset_affineImage,coe_basisCellVertices,coe_basisCellVertices]
    change J.back D.chart '' affineBasisHull D.basis =
      affineBasisHull (FixedChart.referenceBasis J.grid.mesh J.host)
    rw [D.hull,J.back_image D.chart,FixedChart.referenceBasis_hull]

theorem outer (j : ℕ) :
    simplexBoundaryComplex (FixedChart.referenceBasis J.grid.mesh J.host) ≤
      (J.filling D j).complex := by
  let e := J.back D.chart
  have hv : (basisCellVertices D.basis).image e.toAffineMap = _ := J.vertices D
  intro t ht
  let s := t.image e.symm.toAffineMap
  have hback : s.image e.toAffineMap = t := by
    dsimp only [s]
    rw [Finset.image_image]
    have heq : (e.toAffineMap : E (n+1) → E (n+1)) ∘ e.symm.toAffineMap = id := by
      funext x
      exact e.apply_symm_apply x
    rw [heq,Finset.image_id]
  have hsV : s ⊆ basisCellVertices D.basis := by
    apply (Finset.image_subset_image_iff (show Function.Injective e.toAffineMap from e.injective)).mp
    rw [hback,hv]
    exact ht.2.1
  have hsneq : s ≠ basisCellVertices D.basis := by
    intro hs
    apply ht.2.2
    rw [← hback,hs,hv]
  have hs : s ∈ (simplexBoundaryComplex D.basis).faces := ⟨ht.1.image e.symm,hsV,hsneq⟩
  rw [← hback]
  exact simplicialComplexAffineImage_image_face (D.mesh (j+1)).complex e.toAffineMap e.injective
    (D.boundary (j+1) hs)

/-- For this ledger we only need the transferred shape estimate.
The actual inserted packet and wrapper supply their physical floors. -/
theorem filling_shape (j : ℕ) :
    (J.filling D j).ShapeBound (D.chart.C^2 * D.κ) :=
  (scaled_affineMesh_bounds (D.mesh (j+1)) (I.subdivision.mesh.interiorsNonempty I.cell)
    (J.back D.chart) (dyadic_pos (m+a)) D.chart.positive
    (J.scaled D.chart) (D.shape (j+1))).2

end Jump

end RitzPk.Completion.Public.PolynomialHistory.Twin
