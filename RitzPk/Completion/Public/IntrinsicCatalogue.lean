import RitzPk.Completion.Public.IntrinsicFixed
import RitzPk.Completion.Public.LocalizedCommonInput

/-!
# Common exact inputs on the same intrinsic realization

The protected compact set is the actual closed refined cell used to
build the catalogue. It is selected after the whole affine parent,
before the energy request and either degree. In the smooth case every
geometry order can use the same finite realization and a one-piece
trace refinement. No moving polynomial stage is assumed or returned.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set
open scoped Topology Classical

variable {d m : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- One copy of each whole original face, with no new parameters. -/
def traceIdentity (P : BoundaryPresentation Ω m) :
    BoundaryTraceRefinement P P.realization.toRegularRealization.toFixedRealization where
  count := fun _ => 1
  positive := fun _ => zero_lt_one
  cell := fun i _ => P.cell i
  face := fun i _ => P.face i
  facet := fun i _ => P.facet i
  affine := fun _ _ => AffineMap.id ℝ (E d)
  referenceInside := by
    rintro i j _ ⟨x,hx,rfl⟩
    exact hx
  wholeTrace := fun i _ _ hx => ((P.extension i).agrees hx).symm
  boundaryCover := by
    intro i
    ext x
    exact ⟨fun hx => by obtain ⟨_,h⟩ := mem_iUnion.mp hx; exact h,
      fun hx => mem_iUnion.mpr ⟨(0 : Fin 1),hx⟩⟩

/-- The whole affine parent is supplied by the chart construction.
The smaller actual reservoir is chosen by the exact catalogue producer. -/
theorem common_source_reservoir (hd3 : 3 ≤ d) (R : FixedRealization Ω)
    (K : AffineRealizationReservoir R) :
    ∃ Y : AffineCoreRealization Ω, Y.toFixedRealization = R ∧
      (∃ D : AffineRealizationReservoir R, D.host = K.host ∧ D.reservoir = Y.core) ∧
      ∀ ell ε : ℝ, 0 < ell → 0 < ε → CommonCoreExact Y (by omega) ell ε := by
  obtain ⟨Y,hY,hinside,hdata⟩ := commonCoreExact_parent hd3 R K.host K.affine
  let D : AffineRealizationReservoir R :=
    ⟨Y.core,Y.coreCompact,Y.coreInterior,Y.coreInside,K.host,K.affine,hinside⟩
  exact ⟨Y,hY,⟨D,rfl,rfl⟩,hdata⟩

/-- Exact regular part, in particular at the C¹ endpoint. The common
input and all k-dependent supports are inside the returned reservoir. -/
theorem intrinsic_regular_core_exact (hd3 : 3 ≤ d) (hm : 1 ≤ m)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (hr : HasOneSidedRegularBoundary (Ω : Set (E d)) m) :
    ∃ R : BoundaryRegularRealization Ω m,
    ∃ K : AffineRealizationReservoir R.toRegularRealization.toFixedRealization,
    ∃ X : RegularAffineCoreRealization Ω m,
      X.toAffineCoreRealization.toFixedRealization = R.toRegularRealization.toFixedRealization ∧
      K.reservoir = X.core ∧
      (∀ i, Nonempty (InverseRegularCellExtension (R.mesh.T i) m)) ∧
      (∀ α : ℝ, 0 < α → α ≤ 1 → HasIntrinsicHolderBoundary Ω m α →
        ∀ i, TopDerivativeHolder m α (R.mesh.T i).forward (R.mesh.T i).refCell ∧
          TopDerivativeHolder m α (R.mesh.T i).inverse (R.mesh.T i).cell) ∧
      ∀ ell ε : ℝ, 0 < ell → 0 < ε →
        CommonCoreExact X.toAffineCoreRealization (by omega) ell ε := by
  obtain ⟨R,⟨K⟩,hreg,hα⟩ := intrinsic_regular_initialization (by omega) hm hΩ hne hr
  obtain ⟨Y,hY,⟨D,_,hD⟩,hdata⟩ := common_source_reservoir hd3 _ K
  have hf : ∀ i, RegularCellExtension (Y.mesh.T i) m := by
    change ∀ i : Fin Y.toFixedRealization.mesh.n,
      RegularCellExtension (Y.toFixedRealization.mesh.T i) m
    rw [hY]
    exact fun i => Classical.choice (hreg i).1
  exact ⟨R,D,⟨Y,hf⟩,hY,hD,fun i => (hreg i).2,hα,hdata⟩

/-- Smooth positive part of I04, including the initial trace match at
every q. The only new choice in the smooth presentation is its core.
The all-degree exact rates are chosen without any q parameter. -/
theorem I04_smooth_core_exact (hd3 : 3 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (hreg : OneSidedSmoothBoundary Ω) :
    ∃ P : SmoothBoundaryPresentation Ω, ∃ X : SmoothAffineCoreRealization Ω,
      X.toAffineCoreRealization.toFixedRealization =
        P.realization.toRegularRealization.toFixedRealization ∧
      P.core.reservoir = X.core ∧
      (∀ q : ℕ, ∃ Q : BoundaryPresentation Ω q,
        Q.realization = P.realization ∧ Q.RateClassR ∧ Q.Holder 1 ∧
        Nonempty (BoundaryTraceRefinement Q X.toAffineCoreRealization.toFixedRealization)) ∧
      ∀ ell ε : ℝ, 0 < ell → 0 < ε →
        CommonCoreExact X.toAffineCoreRealization (by omega) ell ε := by
  obtain ⟨P,hP⟩ := intrinsic_smooth_initialization (by omega) hΩ hne hreg
  obtain ⟨Y,hY,⟨D,_,hD⟩,hdata⟩ := common_source_reservoir hd3 _ P.core
  have hf : ∀ r : ℕ, ∀ i, RegularCellExtension (Y.mesh.T i) r := by
    intro r
    change ∀ i : Fin Y.toFixedRealization.mesh.n,
      RegularCellExtension (Y.toFixedRealization.mesh.T i) r
    rw [hY]
    exact fun i => (P.smooth i).forwardAtOrder r
  refine ⟨{ P with core := D },⟨Y,hf⟩,hY,hD,?_,hdata⟩
  intro q
  obtain ⟨Q,hQ,hr,hl⟩ := hP q
  refine ⟨Q,hQ,hr,hl,?_⟩
  change Nonempty (BoundaryTraceRefinement Q Y.toFixedRealization)
  rw [hY,← hQ]
  exact ⟨traceIdentity Q⟩

end RitzPk.Completion.Public
