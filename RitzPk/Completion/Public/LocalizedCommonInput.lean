import RitzPk.Completion.Public.CommonInputAdmission
import RitzPk.Completion.Public.AffineCommonInput
import RitzPk.Completion.Public.PrescribedProxy

/-! Exact common inputs in a specified affine parent. The preliminary
ordered refinement fixes a closed support before the tolerance and
degree. All selected row constants use this same support. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzPk.Completion.Inputs Set
open Geometry.PersistentReference
open scoped Topology Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def realizationWithCore (R : FixedRealization Ω) (I : Grid.InitialReservoir R)
    (ha : R.mesh.WholeMapAffine (I.subdivision.parent I.cell)) : AffineCoreRealization Ω where
  toFixedRealization := R
  core := I.support
  coreCompact := I.support_compact
  coreInterior := I.subdivision.mesh.interiorsNonempty I.cell
  coreInside := I.physical_inside
  affineAtCore := by
    rintro j ⟨x,hj,hx⟩
    by_cases he : I.subdivision.parent I.cell = j
    · exact he ▸ ha
    · have hx' : x ∈ (I.subdivision.mesh.T I.cell).cell := hx
      have hz := I.reference_inside ((I.subdivision.mesh.T I.cell).mapsInverse hx')
      have h := Geometry.FixedChart.referenceInterior_misses_other R.mesh R.faceToFace
        (I.subdivision.parent I.cell) j he hz
      rw [← I.subdivision.forward_eq I.cell,(I.subdivision.mesh.T I.cell).rightInverse hx'] at h
      exact (h hj).elim

/-- This is the exact part of the combined request, with the core and
all structural constants retained in the required order. -/
def CommonCoreExact (R : AffineCoreRealization Ω) (hd : 2 ≤ d) (ell ε : ℝ) : Prop :=
  ∃ U : CommonInput Ω ε, tsupport U.value ⊆ R.core ∧
    ‖H01_gradient Ω U.u‖ < ε ∧ ‖H01_gradient Ω U.u‖^2 ≤ (min 1 ε)^2/9 ∧
    ∀ k : ℕ, 1 ≤ k → ∃ c γ : ℝ, 0 < c ∧ 1 < γ ∧ CommonExactAtRate R U k hd ell c γ

theorem commonCoreExact_at (hd3 : 3 ≤ d) (R : FixedRealization Ω)
    (I : Grid.InitialReservoir R) (ha : R.mesh.WholeMapAffine (I.subdivision.parent I.cell))
    (ell ε : ℝ) (hell : 0 < ell) (hε : 0 < ε) :
    CommonCoreExact (realizationWithCore R I ha) (by omega) ell ε := by
  have hsmall : 0 < min 1 ε := lt_min zero_lt_one hε
  obtain ⟨V,hV⟩ := fixedRealizationCommonInput_at hd3 R I ell (min 1 ε / 3)
    hell (by positivity)
  have hv : ‖H01_gradient Ω V.u‖ < ε := by
    linarith [V.energy,min_le_right (1:ℝ) ε]
  -- Change only the tolerance index. All representative data and
  -- the actual H01 input remain definitionally the same.
  let U : CommonInput Ω ε :=
    ⟨V.u,V.value,V.representation,V.nonnegative,V.continuous,V.unit,
      V.compact,V.inside,V.accumulation,V.accumulationInside,V.smoothOff,hv.le⟩
  obtain ⟨D,hD,hinside,_⟩ := hV 1 le_rfl
  rw [hD] at hinside
  refine ⟨U,hinside,hv,?_,?_⟩
  · change ‖H01_gradient Ω V.u‖^2 ≤ _
    have hs := pow_le_pow_left₀ (norm_nonneg (H01_gradient Ω V.u)) V.energy 2
    linarith
  · intro k hk
    obtain ⟨C,hC,hs,hfam⟩ := hV k hk
    exact ⟨C.signal,C.growth,C.signal_pos,C.growth_gt_one,C,rfl,rfl,hs,hC.le,hfam⟩

theorem commonCoreExact_parent (hd3 : 3 ≤ d) (R : FixedRealization Ω)
    (p : Fin R.mesh.n) (ha : R.mesh.WholeMapAffine p) :
    ∃ X : AffineCoreRealization Ω, X.toFixedRealization = R ∧
      X.core ⊆ interior (R.mesh.T p).cell ∧
      ∀ ell ε : ℝ, 0 < ell → 0 < ε → CommonCoreExact X (by omega) ell ε := by
  obtain ⟨I,hI⟩ := Grid.initialReservoir_at (by omega : 0 < d) R p
  subst p
  refine ⟨realizationWithCore R I ha,rfl,?_,commonCoreExact_at hd3 R I ha⟩
  intro x hx
  have hx' : x ∈ (I.subdivision.mesh.T I.cell).cell := hx
  have hz := I.reference_inside ((I.subdivision.mesh.T I.cell).mapsInverse hx')
  have h := Geometry.FixedChart.maps_referenceInterior R.mesh R.faceToFace R.boundaryFitted
    (I.subdivision.parent I.cell) hz
  rw [← I.subdivision.forward_eq I.cell,(I.subdivision.mesh.T I.cell).rightInverse hx'] at h
  exact h

theorem I04_affine_core_exact (hd3 : 3 ≤ d) (M : BoundaryFittedMesh Ω)
    (hne : (Ω : Set (E d)).Nonempty) :
    ∃ X : SmoothAffineCoreRealization Ω, (∀ i, (X.mesh.T i).forward = id) ∧
      ∀ ell ε : ℝ, 0 < ell → 0 < ε →
        CommonCoreExact X.toAffineCoreRealization (by omega) ell ε := by
  obtain ⟨R,hid⟩ := identity_fixed_realization M hne
  let i : Fin R.mesh.n := ⟨0,R.mesh.nPos⟩
  have ha : R.mesh.WholeMapAffine i := by
    refine ⟨AffineMap.id ℝ (E d),?_⟩
    intro x _
    exact congrFun (hid i) x
  obtain ⟨X,hX,_,hfamily⟩ := commonCoreExact_parent hd3 R i ha
  have hXid : ∀ j, (X.mesh.T j).forward = id := by
    change ∀ j : Fin X.toFixedRealization.mesh.n, (X.toFixedRealization.mesh.T j).forward = id
    rw [hX]
    exact hid
  have hreg : ∀ m : ℕ, ∀ j, RegularCellExtension (X.mesh.T j) m := by
    intro m j
    refine ⟨univ,isOpen_univ,Set.subset_univ _,?_,?_⟩
    · rw [hXid j]
      exact contDiff_id.contDiffOn
    · intro x _
      refine ⟨ContinuousLinearEquiv.refl ℝ (E d),?_⟩
      rw [hXid j]
      exact fderiv_id
  exact ⟨⟨X,hreg⟩,hXid,hfamily⟩

/-- Realization and actual inner core precede every grading, degree and
energy choice. Only the exact-domain conclusion is asserted here. -/
theorem I04_C2_core_exact (hd3 : 3 ≤ d) (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hne : (Ω : Set (E d)).Nonempty)
    (hreg : HasOneSidedRegularBoundary (Ω : Set (E d)) 2) :
    ∃ X : RegularAffineCoreRealization Ω 2, ∀ ell ε : ℝ, 0 < ell → 0 < ε →
      CommonCoreExact X.toAffineCoreRealization (by omega) ell ε := by
  obtain ⟨R,hvol,p,hp⟩ := intrinsic_C2_identity_host (by omega) hΩ hne hreg
  obtain ⟨X,hX,_,hfamily⟩ := commonCoreExact_parent hd3
    R.toRegularRealization.toFixedRealization p ⟨AffineMap.id ℝ (E d),hp⟩
  have hreg' : ∀ i, RegularCellExtension (X.mesh.T i) 2 := by
    change ∀ i : Fin X.toFixedRealization.mesh.n, RegularCellExtension (X.toFixedRealization.mesh.T i) 2
    rw [hX]
    exact fun i => Classical.choice (hvol i)
  exact ⟨⟨X,hreg'⟩,hfamily⟩

end RitzPk.Completion.Public
